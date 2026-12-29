import CriticalFK.P662Corner
import CriticalFK.S48StatementsFan

/-! Infinitely many jumps of pairwise distinct absolute sizes, for the actual
corner law. The proof uses the Brownian/stable-clock construction of the raw
Cauchy law and local absolute continuity of surviving corner prefixes. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open S07

lemma enumeration_result {v : CornerPath} (hd : JumpDistinct v.2 v.1)
    (hi : {j : ℝ≥0 × Side | IsJump v j}.Infinite) :
    Set.InjOn (jumpSize v) {n | (jumpEnumeration v n).isSome} ∧
      {n | (jumpEnumeration v n).isSome}.Infinite := by
  have he := P142.isJumpEnumeration.2 v
  constructor
  · intro n hn m hm hsize
    cases hj : jumpEnumeration v n with
    | none => simp [hj] at hn
    | some j =>
      cases hk : jumpEnumeration v m with
      | none => simp [hk] at hm
      | some k =>
        have hjump : IsJump v j := (he.1 j).2 ⟨n, hj⟩
        have hkjump : IsJump v k := (he.1 k).2 ⟨m, hk⟩
        have hsizes : |sideJump v j.2 j.1| = |sideJump v k.2 k.1| := by
          simpa [jumpSize, hj, hk] using hsize
        have hsame : j = k := hd hjump hkjump hsizes
        exact he.2 n m j hj (by simpa only [hsame] using hk)
  · intro hf
    apply hi
    apply (hf.image (fun n => (jumpEnumeration v n).getD (0, .left))).subset
    intro j hj
    obtain ⟨n, hn⟩ := (he.1 j).1 hj
    exact ⟨n, by simp [hn], by simp [hn]⟩

/-- **T2′, jump ranks.** No equal absolute sizes and no missing tail of ranks. -/
theorem FanJumpSizes_of : CriticalFK.S48.FanJumpSizes := by
  intro z hz
  have h := P149.L5_1_of
  exact (corner_good h.1 (h.2 z hz).1).mono fun v hv => enumeration_result hv.1 hv.2

#print axioms FanJumpSizes_of

end CriticalFK.P662
