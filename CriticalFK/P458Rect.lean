import CriticalFK.S42Statements

/-! P458, part 8: two laws on `Y × (R → Z)` which agree on rectangles are equal. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458

variable {Y R Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The rectangles. -/
def Rects (Y R Z : Type) [MeasurableSpace Y] [MeasurableSpace Z] : Set (Set (Y × (R → Z))) :=
  {A | ∃ (D : Set Y) (S : Finset R) (C : R → Set Z), MeasurableSet D ∧ (∀ r, MeasurableSet (C r)) ∧
    A = {x | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r}}

theorem rects_pi : IsPiSystem (Rects Y R Z) := by
  rintro _ ⟨D, S, C, hD, hC, rfl⟩ _ ⟨D', S', C', hD', hC', rfl⟩ -
  refine ⟨D ∩ D', S ∪ S', fun r => (if r ∈ S then C r else univ) ∩ (if r ∈ S' then C' r else univ), hD.inter hD', fun r => ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_ <;> split_ifs <;> first | exact hC r | exact hC' r | exact MeasurableSet.univ
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h3⟩, fun r _ => ⟨?_, ?_⟩⟩
      · by_cases h : r ∈ S
        · rw [ite_eq_left h]; exact h2 r h
        · rw [ite_eq_right h]; trivial
      · by_cases h : r ∈ S'
        · rw [ite_eq_left h]; exact h4 r h
        · rw [ite_eq_right h]; trivial
    · rintro ⟨⟨h1, h3⟩, h⟩
      refine ⟨⟨h1, fun r hr => ?_⟩, h3, fun r hr => ?_⟩
      · have := (h r (Or.inl hr)).1; rwa [ite_eq_left hr] at this
      · have := (h r (Or.inr hr)).2; rwa [ite_eq_left hr] at this

theorem meas_rect {D : Set Y} {S : Finset R} {C : R → Set Z} (hD : MeasurableSet D) (hC : ∀ r, MeasurableSet (C r)) :
    MeasurableSet {x : Y × (R → Z) | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r} := by
  have : {x : Y × (R → Z) | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r} = Prod.fst ⁻¹' D ∩ ⋂ r ∈ S, (fun x : Y × (R → Z) => x.2 r) ⁻¹' C r := by
    ext x; simp
  rw [this]
  exact (measurable_fst hD).inter (S.measurableSet_biInter fun r _ => ((measurable_pi_apply r).comp measurable_snd) (hC r))

theorem rects_gen : (inferInstance : MeasurableSpace (Y × (R → Z))) = MeasurableSpace.generateFrom (Rects Y R Z) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine sup_le ?_ ?_
    · rintro _ ⟨D, hD, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨D, ∅, fun _ => univ, hD, fun _ => MeasurableSet.univ, ?_⟩
      ext x; simp
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun r => ?_
      rw [MeasurableSpace.comap_comp]
      rintro _ ⟨C, hC, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨univ, {r}, fun _ => C, MeasurableSet.univ, fun _ => hC, ?_⟩
      ext x; simp
  · rintro _ ⟨D, S, C, hD, hC, rfl⟩
    exact meas_rect hD hC

/-- **Uniqueness**: agreement on the rectangles, sigma-finite in the first coordinate. -/
theorem rect_ext {m m' : Measure (Y × (R → Z))} [SigmaFinite (m.map Prod.fst)]
    (h : ∀ (D : Set Y) (S : Finset R) (C : R → Set Z), MeasurableSet D → (∀ r, MeasurableSet (C r)) →
      m {x | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r} = m' {x | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r}) : m = m' := by
  let E : ℕ → Set (Y × (R → Z)) := fun n => Prod.fst ⁻¹' spanningSets (m.map Prod.fst) n
  refine Measure.ext_of_generateFrom_of_iUnion (Rects Y R Z) E rects_gen rects_pi ?_ (fun n => ?_) (fun n => ?_) ?_
  · show ⋃ n, Prod.fst ⁻¹' spanningSets (m.map Prod.fst) n = univ
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  · refine ⟨spanningSets (m.map Prod.fst) n, ∅, fun _ => univ, measurableSet_spanningSets _ n, fun _ => MeasurableSet.univ, ?_⟩
    ext x; simp [E]
  · have h1 := measure_spanningSets_lt_top (m.map Prod.fst) n
    rw [Measure.map_apply measurable_fst (measurableSet_spanningSets _ n)] at h1
    exact h1.ne
  · rintro _ ⟨D, S, C, hD, hC, rfl⟩
    exact h D S C hD hC

/-- The same for two pairs of variables, with tests. -/
theorem law_ext {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {J : Measure Ω} {J' : Measure Ω'} {y : Ω → Y} {z : Ω → R → Z}
    {y' : Ω' → Y} {z' : Ω' → R → Z} (hm : AEMeasurable (fun ω => (y ω, z ω)) J) (hm' : AEMeasurable (fun ω => (y' ω, z' ω)) J') {k : ℝ≥0∞}
    (hs : SigmaFinite (J'.map y'))
    (h : ∀ (D : Set Y) (S : Finset R) (C : R → Set Z), MeasurableSet D → (∀ r, MeasurableSet (C r)) →
      ∫⁻ ω, D.indicator 1 (y' ω) * ∏ r ∈ S, (C r).indicator 1 (z' ω r) ∂J' = k * ∫⁻ ω, D.indicator 1 (y ω) * ∏ r ∈ S, (C r).indicator 1 (z ω r) ∂J) :
    J'.map (fun ω => (y' ω, z' ω)) = k • J.map (fun ω => (y ω, z ω)) := by
  have : SigmaFinite ((J'.map fun ω => (y' ω, z' ω)).map Prod.fst) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm']; exact hs
  refine rect_ext fun D S C hD hC => ?_
  have mA : MeasurableSet {x : Y × (R → Z) | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r} := meas_rect hD hC
  have e : ∀ x : Y × (R → Z), {x : Y × (R → Z) | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r}.indicator (1 : Y × (R → Z) → ℝ≥0∞) x =
      D.indicator 1 x.1 * ∏ r ∈ S, (C r).indicator 1 (x.2 r) := fun x => by
    by_cases h1 : x.1 ∈ D
    · by_cases h2 : ∀ r ∈ S, x.2 r ∈ C r
      · rw [indicator_of_mem (show x ∈ {x : Y × (R → Z) | x.1 ∈ D ∧ ∀ r ∈ S, x.2 r ∈ C r} from ⟨h1, h2⟩), indicator_of_mem h1,
          Finset.prod_congr rfl fun r hr => indicator_of_mem (h2 r hr) _]
        simp
      · rw [indicator_of_notMem fun h => h2 h.2]
        push Not at h2
        obtain ⟨r, hr, h3⟩ := h2
        rw [Finset.prod_eq_zero hr (indicator_of_notMem h3 _), mul_zero]
    · rw [indicator_of_notMem fun h => h1 h.1, indicator_of_notMem h1, zero_mul]
  rw [Measure.smul_apply, ← lintegral_indicator_one mA, ← lintegral_indicator_one mA, lintegral_map' (measurable_one.indicator mA).aemeasurable hm,
    lintegral_map' (measurable_one.indicator mA).aemeasurable hm']
  simp only [e]
  exact h D S C hD hC

end CriticalFK.P458
