import CriticalFK.P163RingWeights

/-! Bounds for a face mark conditional on any finite length record. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

abbrev faceTest (I : ℕ → Prop) (B : ℕ → Set (List ℕ)) : Step → Prop
  | .bridge _ _ => False
  | .face _ r => I r.length ∧ r ∈ B r.length

lemma head_ring_bound (h : S08.L5_10d) (b : SideLengths) (u v : List Step)
    (G : List RawMove → ℝ≥0∞) (I : ℕ → Prop) (B : ℕ → Set (List ℕ)) {η : ℝ≥0∞}
    (hI : ∀ k, I k → 0 < k) (hB : ∀ k, I k → ringLaw S03.f k (B k) ≤ η) :
    (∑' s : Step, if faceTest I B s then
      G ((u ++ s :: v).map forgetStep) * peelWordMass b (u ++ s :: v) else 0) ≤
    η * ∑' s : Step, if faceTest I (fun _ => univ) s then
      G ((u ++ s :: v).map forgetStep) * peelWordMass b (u ++ s :: v) else 0 := by
  simp only [P161.tsum_step, faceTest, ite_false, tsum_zero, zero_add,
    mem_univ, and_true, ENNReal.tsum_prod']
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← tsum_by_length, ← tsum_by_length, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hi : I k
  · obtain ⟨A, hA⟩ := word_face_factor b u v a (hI k hi)
    let H : List ℕ → ℝ≥0∞ := fun r => G ((u ++ .face a r :: v).map forgetStep) *
      peelWordMass b (u ++ .face a r :: v)
    let c := G (u.map forgetStep ++ (a, (k : ℤ) - 2) :: v.map forgetStep)
    have hh : ∀ r, r.length = k → H r = (c * A) * ringMass S03.f k r := by
      intro r hr
      dsimp only [H]
      rw [hA r hr]
      simp only [List.map_append, List.map_cons, forgetStep, Step.side, Step.increment, hr]
      exact (mul_assoc _ _ _).symm
    have hb := fixed_ring_bound h (hI k hi) (B k) (hB k hi) H hh
    convert hb using 1
    · apply tsum_congr
      intro r
      by_cases hr : r.length = k <;> simp [hr, hi, H]
    · congr 1
      apply tsum_congr
      intro r
      by_cases hr : r.length = k <;> simp [hr, hi, H]
  · have he : ∀ r : List ℕ, (if r.length = k then
        if I r.length ∧ r ∈ B r.length then
          G ((u ++ .face a r :: v).map forgetStep) * peelWordMass b (u ++ .face a r :: v)
        else 0 else 0) = 0 := by
      intro r
      by_cases hr : r.length = k <;> simp [hr, hi]
    rw [tsum_congr he, tsum_zero]
    exact zero_le

abbrev wordTest (I : ℕ → Prop) (B : ℕ → Set (List ℕ)) (i : ℕ) (w : List Step) : Prop :=
  match w[i]? with | none => False | some s => faceTest I B s

theorem word_ring_bound (h : S08.L5_10d) (b : SideLengths)
    (G : List RawMove → ℝ≥0∞) (I : ℕ → Prop) (B : ℕ → Set (List ℕ)) {η : ℝ≥0∞}
    (hI : ∀ k, I k → 0 < k) (hB : ∀ k, I k → ringLaw S03.f k (B k) ≤ η)
    (i : ℕ) (u : List Step) :
    (∑' w : List Step, if wordTest I B i w then
      G ((u ++ w).map forgetStep) * peelWordMass b (u ++ w) else 0) ≤
    η * ∑' w : List Step, if wordTest I (fun _ => univ) i w then
      G ((u ++ w).map forgetStep) * peelWordMass b (u ++ w) else 0 := by
  induction i generalizing u with
  | zero =>
    rw [P161.tsum_list_cons _ (by simp [wordTest]),
      P161.tsum_list_cons _ (by simp [wordTest])]
    simp only [wordTest, List.getElem?_cons_zero]
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (α := Step), ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun v => head_ring_bound h b u v G I B hI hB
  | succ i ih =>
    rw [P161.tsum_list_cons _ (by simp [wordTest]),
      P161.tsum_list_cons _ (by simp [wordTest]), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun s => ?_
    convert ih (u ++ [s]) using 1 <;>
      simp only [wordTest, List.getElem?_cons_succ, List.append_assoc, List.singleton_append]

#print axioms word_ring_bound
end CriticalFK.P163
