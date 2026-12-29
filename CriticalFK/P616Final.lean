import CriticalFK.P616Probes


/-! P616: the identity `InsideFree` follows from the one for continuous tests with weights (`Limited`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P616
open S49
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish

/-- Indicators of rectangles which are seen by finitely many values. -/
def box (C : Set LoopCollection) (s : Finset Idx) (A : Idx → Set ℝ) : Set (LoopCollection × (Idx → ℝ)) :=
  {x | x.1 ∈ C ∧ ∀ i ∈ s, x.2 i ∈ A i}

def boxes : Set (Set (LoopCollection × (Idx → ℝ))) := {B | ∃ C s A, IsClosed C ∧ (∀ i, IsClosed (A i)) ∧ B = box C s A}

theorem boxes_pi : IsPiSystem boxes := by
  rintro _ ⟨C, s, A, hC, hA, rfl⟩ _ ⟨C', s', A', hC', hA', rfl⟩ _
  refine ⟨C ∩ C', s ∪ s', fun i => (if i ∈ s then A i else univ) ∩ (if i ∈ s' then A' i else univ), hC.inter hC', fun i => ?_, ?_⟩
  · refine IsClosed.inter ?_ ?_ <;> split_ifs <;> first | exact hA i | exact hA' i | exact isClosed_univ
  · ext x
    simp only [box, mem_inter_iff, mem_setOf_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h3⟩, fun i _ => ⟨?_, ?_⟩⟩ <;> split_ifs with h <;> first | exact h2 i h | exact h4 i h | trivial
    · rintro ⟨⟨h1, h3⟩, h⟩
      refine ⟨⟨h1, fun i hi => ?_⟩, h3, fun i hi => ?_⟩
      · have := (h i (Or.inl hi)).1; rwa [if_pos hi] at this
      · have := (h i (Or.inr hi)).2; rwa [if_pos hi] at this

theorem boxes_gen : (inferInstance : MeasurableSpace (LoopCollection × (Idx → ℝ))) = MeasurableSpace.generateFrom boxes := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have h1 : Measurable[MeasurableSpace.generateFrom boxes] (Prod.fst : LoopCollection × (Idx → ℝ) → _) := by
      refine @measurable_of_isClosed _ _ _ _ _ (MeasurableSpace.generateFrom boxes) _ fun C hC => ?_
      refine MeasurableSpace.measurableSet_generateFrom ⟨C, ∅, fun _ => univ, hC, fun _ => isClosed_univ, ?_⟩
      ext x; simp [box]
    have h2 : Measurable[MeasurableSpace.generateFrom boxes] (Prod.snd : LoopCollection × (Idx → ℝ) → _) := by
      refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom boxes) _ _ fun i => ?_
      refine @measurable_of_isClosed _ _ _ _ _ (MeasurableSpace.generateFrom boxes) _ fun C hC => ?_
      refine MeasurableSpace.measurableSet_generateFrom ⟨univ, {i}, fun _ => C, isClosed_univ, fun _ => hC, ?_⟩
      ext x; simp [box]
    exact sup_le h1.comap_le h2.comap_le
  · rintro _ ⟨C, s, A, hC, hA, rfl⟩
    have : box C s A = Prod.fst ⁻¹' C ∩ ⋂ i ∈ s, (fun x : LoopCollection × (Idx → ℝ) => x.2 i) ⁻¹' A i := by ext x; simp [box]
    rw [this]
    exact (measurable_fst hC.measurableSet).inter (Finset.measurableSet_biInter s fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd) (hA i).measurableSet)

/-- Continuous functions which decrease to the indicator of a closed set. -/
theorem approx {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] {C : Set X} (hC : IsClosed C) :
    ∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (C.indicator (fun _ => 1) x)) := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have hp : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  refine ⟨fun n x => thickenedIndicator (hp n) C x, fun n => NNReal.continuous_coe.comp (thickenedIndicator (hp n) C).continuous,
    fun n x => ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one (hp n) C x⟩, fun x => ?_⟩
  have h := (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hp tendsto_one_div_add_atTop_nhds_zero_nat C)) x
  have h' := (NNReal.continuous_coe.tendsto _).comp h
  rw [hC.closure_eq] at h'
  have e : C.indicator (fun _ => (1 : ℝ)) x = ((C.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by by_cases hx : x ∈ C <;> simp [hx]
  rw [e]; exact h'

theorem val_meas (Φ : Probe) : Measurable Φ.val := by
  refine ENNReal.measurable_ofReal.comp ((Φ.gcont.measurable.comp (measurable_snd.comp measurable_snd)).mul
    (Finset.measurable_prod _ fun i _ => (Φ.cont i).measurable.comp ?_))
  exact ((measurable_pi_apply (Φ.φ i)).comp (comap_measurable _)).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))

/-- **Probes determine a finite law on good outsides.** -/
theorem probes_determine {ρ ρ' : Measure Rim} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (h : ∀ᵐ O ∂ρ, Whole O) (h' : ∀ᵐ O ∂ρ', Whole O)
    (H : ∀ Φ : Probe, ∫⁻ O, Φ.val O ∂ρ = ∫⁻ O, Φ.val O ∂ρ') : ρ = ρ' := by
  have hb : ∀ B ∈ boxes, ρ.map look B = ρ'.map look B := by
    rintro _ ⟨C, s, A, hC, hA, rfl⟩
    obtain ⟨g, g1, g2, g3⟩ := approx hC
    choose f f1 f2 f3 using fun i => approx (hA i)
    let e := s.equivFin.symm
    let Φ : ℕ → Probe := fun n => ⟨s.card, fun i => (e i).1.1.1, fun i => (e i).1.1.2, fun i => (e i).1.2, fun i => f (e i).1 n,
      fun i => f1 _ n, fun i => f2 _ n, g n, g1 n, g2 n⟩
    have hv : ∀ O, Tendsto (fun n => (Φ n).val O) atTop (𝓝 ((look ⁻¹' box C s A).indicator 1 O)) := fun O => by
      have h1 : Tendsto (fun n => g n O.2.2 * ∏ i, f (e i).1 n (O.2.1 (e i).1.1.1 (e i).1.2)) atTop
          (𝓝 (C.indicator (fun _ => 1) O.2.2 * ∏ i, (A (e i).1).indicator (fun _ => 1) (O.2.1 (e i).1.1.1 (e i).1.2))) :=
        (g3 _).mul (tendsto_finset_prod _ fun i _ => f3 _ _)
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
      have hp : (∏ i, (A (e i).1).indicator (fun _ => (1 : ℝ)) (O.2.1 (e i).1.1.1 (e i).1.2)) =
          ∏ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) ((look O).2 i) := by
        rw [← Finset.prod_coe_sort s, ← Equiv.prod_comp e]; rfl
      suffices he : ENNReal.ofReal (C.indicator (fun _ => 1) O.2.2 * ∏ i, (A (e i).1).indicator (fun _ => (1 : ℝ)) (O.2.1 (e i).1.1.1 (e i).1.2)) =
          (look ⁻¹' box C s A).indicator 1 O by rw [he] at h2; exact h2
      rw [hp]
      by_cases hO : look O ∈ box C s A
      · rw [indicator_of_mem (s := look ⁻¹' box C s A) hO, indicator_of_mem (show O.2.2 ∈ C from hO.1),
          Finset.prod_eq_one fun i hi => indicator_of_mem (hO.2 i hi) _]
        simp
      · rw [indicator_of_notMem (s := look ⁻¹' box C s A) hO]
        by_cases hc : O.2.2 ∈ C
        · obtain ⟨i, hi, hn⟩ : ∃ i ∈ s, (look O).2 i ∉ A i := by
            by_contra hne; exact hO ⟨hc, fun i hi => by_contra fun hn => hne ⟨i, hi, hn⟩⟩
          rw [Finset.prod_eq_zero hi (indicator_of_notMem hn _)]; simp
        · rw [indicator_of_notMem hc]; simp
    have hone : ∀ n O, (Φ n).val O ≤ 1 := fun n O => by
      refine ENNReal.ofReal_le_one.2 (mul_le_one₀ ((Φ n).gbd _).2 (Finset.prod_nonneg fun i _ => ((Φ n).bd i _).1)
        (Finset.prod_le_one₀ (fun i _ => ((Φ n).bd i _).1) fun i _ => ((Φ n).bd i _).2))
    have hm : MeasurableSet (box C s A) := by
      exact boxes_gen.symm.le _ (MeasurableSpace.measurableSet_generateFrom ⟨C, s, A, hC, hA, rfl⟩)
    have lim : ∀ (σ : Measure Rim) [IsFiniteMeasure σ], Tendsto (fun n => ∫⁻ O, (Φ n).val O ∂σ) atTop (𝓝 (σ.map look (box C s A))) := by
      intro σ _
      have := tendsto_lintegral_of_dominated_convergence (μ := σ) (fun _ => 1) (fun n => val_meas (Φ n)) (fun n => ae_of_all _ (hone n))
        (by simp) (ae_of_all _ hv)
      rwa [lintegral_indicator_one (measurable_look hm), ← Measure.map_apply measurable_look hm] at this
    exact tendsto_nhds_unique (lim ρ) (by simpa only [H] using lim ρ')
  have hu : ρ.map look univ = ρ'.map look univ := hb _ ⟨univ, ∅, fun _ => univ, isClosed_univ, fun _ => isClosed_univ, by ext; simp [box]⟩
  have hl : ρ.map look = ρ'.map look := ext_of_generate_finite boxes boxes_gen boxes_pi hb hu
  refine Measure.ext fun A hA => ?_
  obtain ⟨B, hB, hAB⟩ := seen_all hA
  have go : ∀ σ : Measure Rim, (∀ᵐ O ∂σ, Whole O) → σ A = σ.map look B := fun σ hσ => by
    rw [Measure.map_apply measurable_look hB]
    exact measure_congr (hσ.mono fun O hO => propext (hAB O hO))
  rw [go ρ h, go ρ' h', hl]

end CriticalFK.P616
