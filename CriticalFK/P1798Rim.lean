import CriticalFK.P1629Limits
import CriticalFK.P1644Steps
import CriticalFK.P1697Trees
import CriticalFK.P961Track
import CriticalFK.P1374Cells

/-! P1798: the slot at a height above the target, on the rim of a caller and at a later step. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1798
open I01 S08 P1153 P1374 P961

/-- The two sides as in the paths. -/
def sg (i : Fin 2) : F14.Side := if i = 0 then .left else .right

theorem sg_len (b : SlotFrame) (i : Fin 2) : (b.sideList (sg i)).length = P1311.sd b.lengths i := by
  fin_cases i <;> rfl

/-- The height `h` on a side, as a place of the rim. -/
theorem frame_place {B : List ℕ} {s t : ℕ} (hs : s < B.length) (ht : t < B.length) (hst : s ≠ t) :
    let b := frameAt B s t
    b.left.length + b.right.length + 2 = B.length ∧
    (∀ h < b.left.length, b.left[h]? = B[(s + b.left.length - h) % B.length]?) ∧
    ∀ h < b.right.length, b.right[h]? = B[(s + b.left.length + 2 + h) % B.length]? := by
  intro b
  have h1 : (s + b.left.length + 1) % B.length = t := target_index hs ht hst
  set p := B.length with hp
  set σ := (s + p - t) % p with hσ
  have hσ1 : σ < p := Nat.mod_lt _ (by omega)
  have hσ0 : 0 < σ := by
    rcases lt_or_gt_of_ne hst with h | h
    · rw [hσ, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hσ, show s + p - t = (s - t) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have e1 : b.left = ((B.rotate t).drop (σ + 1)).reverse := by
    simp only [b, frameAt, ← hp, Nat.mod_eq_of_lt ht]; rfl
  have e2 : b.right = ((B.rotate t).take σ).drop 1 := by
    simp only [b, frameAt, ← hp, Nat.mod_eq_of_lt ht]; rfl
  have l1 : b.left.length = p - (σ + 1) := by rw [e1]; simp [← hp]
  have l2 : b.right.length = σ - 1 := by rw [e2]; simp [← hp]; omega
  refine ⟨by omega, fun h hh => ?_, fun h hh => ?_⟩
  · have a1 : b.left[h]? = (B.rotate t)[p - 1 - h]? := by
      rw [e1, List.getElem?_reverse (by simp [← hp]; omega), List.getElem?_drop]
      congr 1; simp [← hp]; omega
    rw [a1, List.getElem?_rotate (by omega), ← hp]
    congr 1
    rw [← h1, Nat.add_mod_mod, show p - 1 - h + (s + b.left.length + 1) = s + b.left.length - h + p by omega, Nat.add_mod_right]
  · have a1 : b.right[h]? = (B.rotate t)[1 + h]? := by
      rw [e2, List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
    rw [a1, List.getElem?_rotate (by omega), ← hp]
    congr 1
    rw [← h1, Nat.add_mod_mod]; congr 1; omega

/-- State and event. -/
theorem state_ex {x : PalmSample} {a : S12.Address} {l : ℕ} {e} (he : (requestTrace x a)[l]? = some e) : ∃ z, requestState x a l = some z := by
  cases hc : finiteCaller x a with
  | none => simp [requestTrace, hc] at he
  | some c =>
    simp only [requestTrace, hc, Option.map_some, Option.getD_some] at he
    have h1 := (List.getElem?_eq_some_iff.1 he).1
    by_cases h0 : l = 0
    · exact ⟨_, by simp [requestState, hc, h0]; rfl⟩
    · refine ⟨((callerTrace x.2.1 c)[l - 1]'(by omega)).after, ?_⟩
      simp only [requestState, hc, h0, Option.bind_eq_bind, Option.bind_some, ite_false]
      rw [List.getElem?_eq_getElem (by omega)]; rfl

theorem state_next {x : PalmSample} {a : S12.Address} {l : ℕ} {e} (he : (requestTrace x a)[l]? = some e) : requestState x a (l + 1) = some e.after := by
  cases hc : finiteCaller x a with
  | none => simp [requestTrace, hc] at he
  | some c =>
    simp only [requestTrace, hc, Option.map_some, Option.getD_some] at he
    unfold requestState
    simp [hc, he]

theorem state_len {x : PalmSample} {a : S12.Address} {i : ℕ} {z} (h : requestState x a i = some z) : z.frame.lengths = P1311.fs x a i := by
  unfold requestState at h
  obtain ⟨c, hc, h'⟩ := Option.bind_eq_some_iff.mp h
  clear h
  rw [P1311.fs_some hc]
  unfold P661.callerSides
  split_ifs at h' with h0
  · subst h0
    obtain rfl := Option.some.inj h'
    simp [S48.callerSplit]
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel] at he
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    simp only [List.length_cons, List.length_map, Nat.add_sub_cancel]
    rw [min_eq_left (by omega), List.getElem?_cons_succ, List.getElem?_map, he]
    rfl

/-- **Below the running minimum the side lists are the first ones.** -/
theorem kept {x : PalmSample} {a : S12.Address} {i : Fin 2} {h : ℕ} {z0} (h0 : requestState x a 0 = some z0) : ∀ (l : ℕ) {e z},
    (requestTrace x a)[l]? = some e → requestState x a l = some z → (∀ k ≤ l, h < P1311.sd (P1311.fs x a k) i) →
      (z.frame.sideList (sg i))[h]? = (z0.frame.sideList (sg i))[h]?
  | 0, e, z, _, hz, _ => by cases h0.symm.trans hz; rfl
  | l + 1, e, z, he, hz, hk => by
    have hl := (List.getElem?_eq_some_iff.1 he).1
    have he' : (requestTrace x a)[l]? = some (requestTrace x a)[l] := List.getElem?_eq_getElem (by omega)
    obtain ⟨y, hy⟩ := state_ex he'
    have hz' := state_next he'
    cases hz'.symm.trans hz
    rw [← kept h0 l he' hy fun k hk' => hk k (by omega)]
    refine applySlot_get (request_fair hy he').1.2.2.1 (sg i) h ?_ ?_
    · rw [sg_len, state_len hz]; exact hk _ le_rfl
    · rw [sg_len, state_len hy]; exact hk _ (by omega)

/-- A step which makes a side shorter by more than one slot is a bridge on this side; its size. -/
theorem bridge_of {b c : SideLengths} {e : F14.Step} {i : Fin 2} (h : lengthStep b e = some c) (hl : P1311.sd c i + 1 < P1311.sd b i) :
    e = .bridge (sg i) (P1311.sd b i - P1311.sd c i - 2) ∧ P1311.sd c i + 2 ≤ P1311.sd b i := by
  cases e with
  | bridge s j =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> fin_cases i <;> simp [P1311.sd, SideLengths.set, SideLengths.get, sg] at hl h1 ⊢ <;> omega
  | face s runs =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> fin_cases i <;> simp [P1311.sd, SideLengths.set, SideLengths.get] at hl h1 <;> omega

/-- A place of the rim of a bridge child, as a height on the side. -/
theorem child_place (b : SlotFrame) (i : Fin 2) {k t : ℕ} (hk : k ≤ (b.sideList (sg i)).length) (ht : t < k) :
    (P799.bridgeList b (sg i) k)[t]? = (b.sideList (sg i))[if i = 0 then (b.sideList (sg i)).length - 1 - t else (b.sideList (sg i)).length - k + t]? := by
  fin_cases i
  · simp only [sg, P799.bridgeList, SlotFrame.sideList, Fin.zero_eta, ite_true] at hk ⊢
    rw [List.getElem?_reverse (by simp; omega), List.getElem?_drop]
    congr 1; simp; omega
  · simp [sg, P799.bridgeList, SlotFrame.sideList]

end CriticalFK.P1798
#print axioms CriticalFK.P1798.kept
#print axioms CriticalFK.P1798.frame_place
#print axioms CriticalFK.P1798.bridge_of
