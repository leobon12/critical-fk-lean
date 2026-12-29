import CriticalFK.P578Reference

/-! The reference mass of one regular record: blocks, chunks, and one factor of the order
`1/P` for each used offset. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

theorem blocks_probability (e : PassageCase) (r P : ℝ) (i : Fin 3) :
    IsProbabilityMeasure ((referenceFactors e r P).block i) := by
  fin_cases i <;> exact block_probability _ _

theorem offsets_probability (e : PassageCase) (r P : ℝ) (i : Fin 6) :
    IsProbabilityMeasure ((referenceFactors e r P).offset i) := by
  simp only [referenceFactors]
  split_ifs
  · exact uniform_probability ⟨0, by simp⟩
  · infer_instance

def offsetValue (R : PassageRecord) : Fin 6 → ℤ :=
  ![R.mainOffsets 0 0, R.mainOffsets 0 1, R.mainOffsets 1 0, R.mainOffsets 1 1,
    R.helperOffsets 0, R.helperOffsets 1]

def offsetSet (e : PassageCase) (R : PassageRecord) (i : Fin 6) : Set ℤ :=
  if i.val < 4 ∨ e.hasHelper = true then {offsetValue R i} else univ
def blockSet (e : PassageCase) (R : PassageRecord) : Fin 3 → Set (S20.RawBlock S20.DiskPayload) :=
  ![{R.before}, {R.after}, if e.hasHelper = true then {B | R.helper = some B} else univ]

theorem offset_le {e : PassageCase} (hb : 0 < e.bound) {r P : ℝ} (hP : 0 < P) (R : PassageRecord)
    (i : Fin 6) : (referenceFactors e r P).offset i (offsetSet e R i) ≤
      if i.val < 4 ∨ e.hasHelper = true then ENNReal.ofReal (1 / (e.bound * P)) else 1 := by
  have := offsets_probability e r P i
  unfold offsetSet
  split_ifs with h
  · simp only [referenceFactors, ite_eq_left h]
    exact offset_atom hb hP _
  · exact prob_le_one

theorem reference_le {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hP : 0 < P)
    {R : PassageRecord} (hR : RegularRecord e r P R) :
    referenceRecord e r P {R} ≤ if PlainRecord R then
      wordMass (blockWord R.before) * wordMass (blockWord R.after) * helperPart R *
        ENNReal.ofReal (1 / (e.bound * P)) ^ (if e.hasHelper = true then 6 else 4) * seamPart R
      else 0 := by
  have hb := he.2.1
  obtain ⟨-,-,-,-,-,-,-,-,-,-,hseam,hhelp⟩ := hR
  set f := referenceFactors e r P with hf
  have hB : ∀ i, IsProbabilityMeasure (f.block i) := blocks_probability e r P
  have hO : ∀ i, IsProbabilityMeasure (f.offset i) := offsets_probability e r P
  have hS : IsProbabilityMeasure f.seam := by
    simp only [hf, referenceFactors]
    split_ifs
    · constructor
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
        measure_univ]
    · infer_instance
  have hT : IsProbabilityMeasure f.tags := by simp only [hf, referenceFactors]; infer_instance
  have hsub : (fun z : ((Fin 3 → S20.RawBlock S20.DiskPayload) × (Fin 6 → ℤ)) ×
      (Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags) =>
        S20.assembleRecord f z.1.1 z.1.2 z.2.1 z.2.2) ⁻¹' {R} ⊆
      (Set.pi univ (blockSet e R) ×ˢ Set.pi univ (offsetSet e R)) ×ˢ ({R.seam} ×ˢ univ) := by
    rintro ⟨⟨w,x⟩,s,t⟩ hz
    rw [mem_preimage, mem_singleton_iff] at hz
    subst hz
    refine ⟨⟨fun i _ => ?_, fun i _ => ?_⟩, rfl, trivial⟩
    · fin_cases i
      · exact rfl
      · exact rfl
      · change w 2 ∈ (if e.hasHelper = true then _ else _ : Set _)
        split_ifs with h
        · change (if f.hasHelper = true then some (w 2) else none) = some (w 2)
          rw [ite_eq_left (show f.hasHelper = true from h)]
        · trivial
    · unfold offsetSet
      split_ifs
      · fin_cases i <;> rfl
      · trivial
  have h1 : referenceRecord e r P {R} ≤ (∏ i, f.block i (blockSet e R i)) *
      (∏ i, f.offset i (offsetSet e R i)) * (f.seam {R.seam}) := by
    unfold referenceRecord
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      measure_univ, mul_one]
  have hseam' : f.seam {R.seam} ≤ seamPart R := by
    by_cases hk : e.kind = .positive
    · rw [ite_eq_left hk] at hseam
      obtain ⟨X,Y,hXY,-⟩ := hseam
      simp only [hf, referenceFactors, ite_eq_left hk, hXY, seamPart]
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
      refine (measure_mono (t := {X} ×ˢ {Y}) ?_).trans ?_
      · rintro ⟨x,y⟩ hxy
        rw [mem_preimage, mem_singleton_iff] at hxy
        exact Prod.ext_iff.1 (Option.some.inj hxy)
      · rw [Measure.prod_prod]
        exact mul_le_mul' (chunk_atom _ _ X) (chunk_atom _ _ Y)
    · rw [ite_eq_right hk] at hseam
      rw [seamPart, hseam]; exact prob_le_one
  have hoff : ∏ i, f.offset i (offsetSet e R i) ≤
      ENNReal.ofReal (1 / (e.bound * P)) ^ (if e.hasHelper = true then 6 else 4) := by
    refine (Finset.prod_le_prod' fun i _ => offset_le hb hP R i).trans (le_of_eq ?_)
    rw [Fin.prod_univ_six]
    by_cases hh : e.hasHelper = true
    · simp only [hh, or_true, ite_true]; ring
    · simp [hh]; ring
  have hblk : ∏ i, f.block i (blockSet e R i) ≤ if PlainRecord R then
      wordMass (blockWord R.before) * wordMass (blockWord R.after) * helperPart R else 0 := by
    rw [Fin.prod_univ_three]
    have a0 := block_atom (-(outerCut e r false : ℤ)) (cutLength e r false) R.before
    have a1 := block_atom (innerCut e r) (cutLength e r true) R.after
    have a2 : f.block 2 (blockSet e R 2) ≤
        if (∀ B, R.helper = some B → PlainBlock B) then helperPart R else 0 := by
      by_cases hh : e.hasHelper = true
      · rw [ite_eq_left hh] at hhelp
        obtain ⟨B,hB,-⟩ := hhelp
        have hs : blockSet e R 2 = {B} := by
          change (if e.hasHelper = true then _ else _ : Set _) = _
          rw [ite_eq_left hh]; ext B'
          rw [mem_ofPred_eq, hB, mem_singleton_iff, Option.some.injEq, eq_comm]
        rw [hs]
        refine (block_atom _ _ B).trans (le_of_eq ?_)
        simp only [hB, Option.some.injEq, forall_eq', helperPart]
      · rw [ite_eq_right hh] at hhelp
        simp only [hhelp.1, helperPart, reduceCtorEq, false_imp_iff, implies_true, ite_true]
        exact prob_le_one
    refine (mul_le_mul' (mul_le_mul' a0 a1) a2).trans ?_
    rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero]
    exact le_of_eq (by unfold PlainRecord; simp only [and_assoc]; congr)
  refine h1.trans ((mul_le_mul' (mul_le_mul' hblk hoff) hseam').trans (le_of_eq ?_))
  split_ifs <;> simp

end CriticalFK.P578
