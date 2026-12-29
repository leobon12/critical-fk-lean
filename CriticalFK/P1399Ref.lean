import CriticalFK.P1399Prod
import CriticalFK.P1399Cond
import CriticalFK.P577Plan

/-! P1399: the reference of one level, seen by its main contents. A function whose reference
mass over each primitive reading is at most the mass of that reading has conditional mean at
most one for independent cells with prescribed raw moves. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08

variable (e : PassageCase) (r P : ℝ)

abbrev Offs := Fin 2 → Fin 2 → ℤ
abbrev Seam := Option (S20.SeamChunk × S20.SeamChunk)

/-- Contents from the cells of the two blocks, the offsets and the seam. -/
def asm (b₁ : Fin (outerCut e r false - innerCut e r) → Cell)
    (b₂ : Fin (outerCut e r true - innerCut e r) → Cell) (o : Offs) (σ : Seam) : P577.MainContents :=
  (⟨-(outerCut e r false : ℤ), List.ofFn fun k => plainMove (b₁ k)⟩,
    ⟨innerCut e r, List.ofFn fun k => plainMove (b₂ k)⟩, o, σ, [], e.tags)

/-- The earlier reading: primitive words, tags and offsets. -/
def coarse (s : P577.MainContents) : P577.MainOffsets :=
  ((P577.primitiveBlock s.1, P577.primitiveBlock s.2.1, s.2.2.2.2.2), s.2.2.1)

theorem coarse_contents (R : PassageRecord) : coarse (P577.mainContents R) = P577.mainOffsets R := rfl

instance : MeasurableSpace P577.MainContents := ⊤
instance : DiscreteMeasurableSpace P577.MainContents := ⟨fun _ => trivial⟩

def ref : Measure P577.MainContents := (referenceRecord e r P).map P577.mainContents

def offOf (x : Fin 6 → ℤ) : Offs := fun i j => x ⟨2 * i.val + j.val, by omega⟩

def offLaw : Measure (Fin 6 → ℤ) := Measure.pi (referenceFactors e r P).offset
def seamLaw : Measure Seam := (referenceFactors e r P).seam

theorem factor_probs : (∀ j, IsProbabilityMeasure ((referenceFactors e r P).block j)) ∧
    (∀ j, IsProbabilityMeasure ((referenceFactors e r P).offset j)) ∧
    IsProbabilityMeasure (seamLaw e r P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
      P397.map_probability (measurable_of_countable _).aemeasurable
    have h : ∀ a n, IsProbabilityMeasure (S20.blockLaw (S20.retainedMoveLaw plainMove) a n) :=
      fun a n => P397.map_probability (measurable_of_countable _).aemeasurable
    fin_cases j <;> exact h _ _
  · intro j
    change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · exact P395.uniformOn_prob ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    · infer_instance
  · change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · have := P577.chunkLaw_probability (seamFar e P - seamNear e P + 1) (-(seamFar e P : ℤ))
      have := P577.chunkLaw_probability (seamFar e P - seamNear e P + 1) (seamNear e P)
      exact P397.map_probability (measurable_of_countable _).aemeasurable
    · infer_instance

theorem block_eq (first : ℤ) (n : ℕ) : S20.blockLaw (S20.retainedMoveLaw plainMove) first n =
    (Measure.pi fun _ : Fin n => cellLaw).map
      fun b => ⟨first, List.ofFn fun k => plainMove (b k)⟩ := by
  have : IsProbabilityMeasure (cellLaw.map plainMove) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => cellLaw) (f := fun _ => plainMove)
    fun _ => (measurable_of_countable _).aemeasurable
  change (Measure.pi fun _ : Fin n => cellLaw.map plainMove).map _ = _
  rw [← h, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem ref_integral (G : P577.MainContents → ℝ≥0∞) : ∫⁻ s, G s ∂ref e r P =
    ∫⁻ b₁, ∫⁻ b₂, ∫⁻ x, ∫⁻ σ, G (asm e r b₁ b₂ (offOf x) σ) ∂seamLaw e r P ∂offLaw e r P
      ∂(Measure.pi fun _ => cellLaw) ∂(Measure.pi fun _ => cellLaw) := by
  obtain ⟨h1, h2, h3⟩ := factor_probs e r P
  have h2' : IsProbabilityMeasure (offLaw e r P) := by unfold offLaw; infer_instance
  set f := referenceFactors e r P with hf
  have ht : IsProbabilityMeasure f.tags := by
    change IsProbabilityMeasure (Measure.dirac e.tags); infer_instance
  let Q : S20.RawBlock S20.DiskPayload → S20.RawBlock S20.DiskPayload → ℝ≥0∞ := fun a b =>
    ∫⁻ x, ∫⁻ σ, G (a, b, offOf x, σ, [], e.tags) ∂seamLaw e r P ∂offLaw e r P
  have e1 : ∫⁻ s, G s ∂ref e r P = ∫⁻ w, Q (w 0) (w 1) ∂Measure.pi f.block := by
    rw [ref, lintegral_map (measurable_of_countable _) (measurable_of_countable _), referenceRecord,
      lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      lintegral_prod _ (measurable_of_countable _).aemeasurable,
      lintegral_prod _ (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun w => lintegral_congr fun x => ?_
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun σ => ?_
    change ∫⁻ y, _ ∂Measure.dirac e.tags = _
    rw [lintegral_dirac' _ (measurable_of_countable _)]
    rfl
  let em : Fin 2 → Fin 3 := Fin.castSucc
  have hm := map_comp f.block em (Fin.castSucc_injective 2)
  have e2 : ∫⁻ w, Q (w 0) (w 1) ∂Measure.pi f.block = ∫⁻ a, ∫⁻ b, Q a b ∂f.block 1 ∂f.block 0 := by
    have h4 := lintegral_map (μ := Measure.pi f.block) (f := fun w : Fin 2 → _ => Q (w 0) (w 1))
      (g := fun x k => x (em k)) (measurable_of_countable _) (measurable_of_countable _)
    rw [hm] at h4
    refine h4.symm.trans ?_
    have h5 := (measurePreserving_piFinTwo fun k => f.block (em k)).lintegral_comp
      (f := fun z => Q z.1 z.2) (measurable_of_countable _)
    refine h5.trans ?_
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
    rfl
  rw [e1, e2]
  have b0 : f.block 0 = _ := block_eq (-(outerCut e r false : ℤ)) (cutLength e r false)
  have b1 : f.block 1 = _ := block_eq (innerCut e r : ℤ) (cutLength e r true)
  rw [b0, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine lintegral_congr fun c₁ => ?_
  rw [b1, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem pi_cond' {n : ℕ} (v : Fin n → RawMove) (hv : ∀ j, P509.mv (v j) ≠ 0)
    (Φ : (Fin n → Cell) → ℝ≥0∞) :
    ∫⁻ x, (if ∀ j, rawOf (x j) = v j then Φ x else 0) ∂(Measure.pi fun _ : Fin n => cellLaw) =
      (∏ j, P509.mv (v j)) * ∫⁻ x, Φ x ∂(Measure.pi fun j => condCell (v j)) := by
  rw [pi_cond v hv, lintegral_countable']
  refine tsum_congr fun x => ?_
  rw [Measure.pi_singleton]
  split_ifs <;> simp [mul_comm]

theorem coarse_asm {b₁ b₂ o σ} {v₁ : Fin (outerCut e r false - innerCut e r) → RawMove}
    {v₂ : Fin (outerCut e r true - innerCut e r) → RawMove} {o' : Offs} :
    coarse (asm e r b₁ b₂ o σ) =
      (((-(outerCut e r false : ℤ), List.ofFn v₁), ((innerCut e r : ℤ), List.ofFn v₂), e.tags), o') ↔
    (∀ j, rawOf (b₁ j) = v₁ j) ∧ (∀ j, rawOf (b₂ j) = v₂ j) ∧ o = o' := by
  simp only [coarse, asm, P577.primitiveBlock, List.map_ofFn, Prod.mk.injEq, true_and, and_true,
    List.ofFn_injective.eq_iff, funext_iff, Function.comp_apply, and_assoc]
  rfl

theorem ref_fiber (F : P577.MainContents → ℝ≥0∞)
    (hF : ∀ c, ∫⁻ s in coarse ⁻¹' {c}, F s ∂ref e r P ≤ ref e r P (coarse ⁻¹' {c}))
    (hF0 : ∀ s, ref e r P (coarse ⁻¹' {coarse s}) = 0 → F s = 0)
    (v₁ : Fin (outerCut e r false - innerCut e r) → RawMove)
    (v₂ : Fin (outerCut e r true - innerCut e r) → RawMove)
    (h₁ : ∀ j, P509.mv (v₁ j) ≠ 0) (h₂ : ∀ j, P509.mv (v₂ j) ≠ 0) (o : Offs) :
    ∫⁻ b₁, ∫⁻ b₂, ∫⁻ σ, F (asm e r b₁ b₂ o σ) ∂seamLaw e r P
      ∂(Measure.pi fun j => condCell (v₂ j)) ∂(Measure.pi fun j => condCell (v₁ j)) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := factor_probs e r P
  have h2' : IsProbabilityMeasure (offLaw e r P) := by unfold offLaw; infer_instance
  have hp1 := fun j => cond_prob (h₁ j)
  have hp2 := fun j => cond_prob (h₂ j)
  set c : P577.MainOffsets :=
    (((-(outerCut e r false : ℤ), List.ofFn v₁), ((innerCut e r : ℤ), List.ofFn v₂), e.tags), o)
  set ω := offLaw e r P {x | offOf x = o}
  have key : ∀ G : P577.MainContents → ℝ≥0∞, ∫⁻ s in coarse ⁻¹' {c}, G s ∂ref e r P =
      (∏ j, P509.mv (v₁ j)) * ((∏ j, P509.mv (v₂ j)) * (ω * ∫⁻ b₁, ∫⁻ b₂, ∫⁻ σ, G (asm e r b₁ b₂ o σ)
        ∂seamLaw e r P ∂(Measure.pi fun j => condCell (v₂ j)) ∂(Measure.pi fun j => condCell (v₁ j)))) := by
    intro G
    rw [← lintegral_indicator (.of_discrete), ref_integral]
    have e1 : ∀ b₁ b₂, ∫⁻ x, ∫⁻ σ, (coarse ⁻¹' {c}).indicator G (asm e r b₁ b₂ (offOf x) σ)
        ∂seamLaw e r P ∂offLaw e r P =
        if ∀ j, rawOf (b₁ j) = v₁ j then (if ∀ j, rawOf (b₂ j) = v₂ j then
          ω * ∫⁻ σ, G (asm e r b₁ b₂ o σ) ∂seamLaw e r P else 0) else 0 := by
      intro b₁ b₂
      have e2 : ∀ x σ, (coarse ⁻¹' {c}).indicator G (asm e r b₁ b₂ (offOf x) σ) =
          if (∀ j, rawOf (b₁ j) = v₁ j) ∧ (∀ j, rawOf (b₂ j) = v₂ j) ∧ offOf x = o then
            G (asm e r b₁ b₂ o σ) else 0 := by
        intro x σ
        rw [indicator_apply]
        by_cases h : (∀ j, rawOf (b₁ j) = v₁ j) ∧ (∀ j, rawOf (b₂ j) = v₂ j) ∧ offOf x = o
        · rw [ite_eq_left h, ite_eq_left (show _ ∈ coarse ⁻¹' {c} from (coarse_asm e r).2 h), h.2.2]
        · rw [ite_eq_right h, ite_eq_right fun h' : asm e r b₁ b₂ (offOf x) σ ∈ coarse ⁻¹' {c} =>
            h ((coarse_asm e r).1 h')]
      simp only [e2]
      by_cases ha : ∀ j, rawOf (b₁ j) = v₁ j
      · by_cases hb : ∀ j, rawOf (b₂ j) = v₂ j
        · simp only [ha, hb, implies_true, true_and, ite_true]
          have e3 : ∀ x : Fin 6 → ℤ, ∫⁻ σ, (if offOf x = o then G (asm e r b₁ b₂ o σ) else 0) ∂seamLaw e r P =
              {x | offOf x = o}.indicator (fun _ => ∫⁻ σ, G (asm e r b₁ b₂ o σ) ∂seamLaw e r P) x := by
            intro x
            by_cases h : offOf x = o <;> simp [h]
          simp only [e3]
          rw [lintegral_indicator_const (.of_discrete), mul_comm]
        · simp [ha, hb]
      · simp [ha]
    simp only [e1]
    have e4 : ∀ b₁ : Fin (outerCut e r false - innerCut e r) → Cell,
        ∫⁻ b₂, (if ∀ j, rawOf (b₁ j) = v₁ j then (if ∀ j, rawOf (b₂ j) = v₂ j then
          ω * ∫⁻ σ, G (asm e r b₁ b₂ o σ) ∂seamLaw e r P else 0) else 0) ∂(Measure.pi fun _ => cellLaw) =
        if ∀ j, rawOf (b₁ j) = v₁ j then (∏ j, P509.mv (v₂ j)) * (ω *
          ∫⁻ b₂, ∫⁻ σ, G (asm e r b₁ b₂ o σ) ∂seamLaw e r P ∂(Measure.pi fun j => condCell (v₂ j))) else 0 := by
      intro b₁
      split_ifs
      · rw [pi_cond' v₂ h₂, lintegral_const_mul _ (measurable_of_countable _)]
      · simp
    simp only [e4]
    rw [pi_cond' v₁ h₁, lintegral_const_mul _ (measurable_of_countable _),
      lintegral_const_mul _ (measurable_of_countable _)]
  have hm := key fun _ => 1
  simp only [lintegral_const, measure_univ, mul_one, one_mul, Measure.restrict_apply_univ] at hm
  have hFc := hF c
  rw [key F, hm] at hFc
  by_cases hω : ω = 0
  · have hz : ∀ b₁ b₂ σ, (∀ j, rawOf (b₁ j) = v₁ j) → (∀ j, rawOf (b₂ j) = v₂ j) →
        F (asm e r b₁ b₂ o σ) = 0 := fun b₁ b₂ σ ha hb => by
      apply hF0
      rw [show coarse (asm e r b₁ b₂ o σ) = c from (coarse_asm e r).2 ⟨ha, hb, rfl⟩, hm, hω]
      simp
    have e5 : ∀ {n : ℕ} (v : Fin n → RawMove), (∀ j, P509.mv (v j) ≠ 0) →
        ∀ᵐ b ∂(Measure.pi fun j => condCell (v j)), ∀ j, rawOf (b j) = v j := by
      intro n v hv
      have := fun j => cond_prob (hv j)
      rw [ae_iff_of_countable]
      intro b hb j
      by_contra hj
      apply hb
      rw [Measure.pi_singleton]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have := cond_atom (hv j) (b j)
      rw [ite_eq_right hj] at this
      exact (mul_eq_zero.1 this).resolve_left (hv j)
    refine le_of_eq_of_le ?_ zero_le
    refine (lintegral_congr_ae ((e5 v₁ h₁).mono fun b₁ hb₁ => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae ((e5 v₂ h₂).mono fun b₂ hb₂ => ?_)).trans lintegral_zero
    simp only [hz b₁ b₂ _ hb₁ hb₂, lintegral_zero]
  · set Z := ∫⁻ b₁, ∫⁻ b₂, ∫⁻ σ, F (asm e r b₁ b₂ o σ) ∂seamLaw e r P
      ∂(Measure.pi fun j => condCell (v₂ j)) ∂(Measure.pi fun j => condCell (v₁ j))
    have hA : (∏ j, P509.mv (v₁ j)) * ((∏ j, P509.mv (v₂ j)) * ω) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h₁ j)
        (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h₂ j) hω)
    have hB : (∏ j, P509.mv (v₁ j)) * ((∏ j, P509.mv (v₂ j)) * ω) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.prod_ne_top fun j _ => mv_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun j _ => mv_ne_top _) (measure_ne_top _ _))
    refine (ENNReal.mul_le_mul_iff_right hA hB).1 ?_
    rw [mul_one]
    refine le_trans (le_of_eq (by ring)) hFc

end CriticalFK.P1399
