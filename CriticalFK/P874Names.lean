import CriticalFK.P874Route

/-! P874: a chronological selector enters the same child as the address by
perimeter, when the jump is found by one request in units of the blue perimeter. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

variable {x : PalmSample}

theorem descend_append (c) (a b : S12.Address) : descendMosaicCaller x c (a ++ b) =
    (descendMosaicCaller x c a).bind (fun d => descendMosaicCaller x d b) := by
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, descendMosaicCaller]
    cases (Encodable.decode (α := Bool × ℚ × ℕ) i) with
    | none => rfl
    | some t =>
      obtain ⟨f, ε, r⟩ := t
      simp only [bind, Option.bind_some, Option.bind_assoc]
      split_ifs
      · rfl
      · simp only [Option.bind_assoc, ih]

theorem mosaicCaller_append {b : S12.Address} (hb : b ≠ []) (l : S12.Address) :
    mosaicCaller x (b ++ l) = (mosaicCaller x b).bind (fun d => descendMosaicCaller x d l) := by
  unfold mosaicCaller
  cases embeddedCut (markedLoop x) with
  | none => rfl
  | some pair =>
    cases b with
    | nil => exact absurd rfl hb
    | cons i b =>
      cases i with
      | zero => simp [descend_append]
      | succ i =>
        simp only [bind, Option.bind_some, List.cons_append]
        rw [← List.cons_append, descend_append]

/-- The letter which enters the child found by one request. -/
def letter (b : S12.Address) (f : Bool) (ε : ℚ) (r : ℕ) : ℕ :=
  if b = [] then Encodable.encode (f, ε, r) + 1 else Encodable.encode (f, ε, r)

theorem mosaicCaller_letter {b : S12.Address} (l : ℕ) (f : Bool) (ε : ℚ) (r : ℕ)
    (hl : l = letter b f ε r) : mosaicCaller x (b ++ [l]) =
      (mosaicCaller x b).bind (fun d => descendMosaicCaller x d [Encodable.encode (f, ε, r)]) := by
  subst hl
  unfold letter
  split_ifs with hb
  · subst hb
    unfold mosaicCaller
    cases embeddedCut (markedLoop x) <;> rfl
  · exact mosaicCaller_append hb _

theorem descend_one {c d : FanCaller (ST1.representative x.2.1.1.1)} {a : S12.Address}
    (hc : finiteCaller x a = some c) {f : Bool} {ε : ℚ} {r s : ℕ} {e} (hε : 0 < ε)
    (h : requestJump x a (palmBlue x) ε f r = some (s, e)) (hd : d = detachedCaller x.2.1 c e) :
    descendMosaicCaller x c [Encodable.encode (f, ε, r)] = some d := by
  subst hd
  have ht : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  unfold requestJump jumpIndices at h
  rw [ht] at h
  simp only [descendMosaicCaller, Encodable.encodek, bind, Option.bind_some, if_neg hε.not_ge]
  simp only [bind] at h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine Option.bind_eq_some_iff.mpr ⟨_, hi, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, he, rfl⟩

/-- Jumps are read from the caller, not from its name. -/
theorem jump_name {a b : S12.Address} {c} (h1 : finiteCaller x a = some c)
    (h2 : mosaicCaller x b = some c) (P : ℝ) (ε : ℚ) (f : Bool) (r : ℕ) :
    mosaicJump x b P ε f r = requestJump x a P ε f r := by
  have h : mosaicTrace x b = requestTrace x a := by simp [mosaicTrace, requestTrace, h1, h2]
  unfold mosaicJump requestJump mosaicJumpIndices jumpIndices
  rw [h]

theorem root_names : mosaicCaller x [] = finiteCaller x [] ∧
    mosaicCaller x [0] = finiteCaller x [0] := by
  unfold mosaicCaller finiteCaller
  cases embeddedCut (markedLoop x) <;> exact ⟨rfl, rfl⟩

end CriticalFK.P874
