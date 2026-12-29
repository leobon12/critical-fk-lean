import CriticalFK.P961Track
import CriticalFK.P961Positions
import CriticalFK.P1312Trace

/-! P965: boundary slots along one route. Between two states of a caller exactly the first `low` entries of a side list
survive, at the same height, where `low` is the least length of this side in between; everything above is new. The first
frame is read from the rim. The rim of a detached bridge child is the top of a side list (`P799.bridgeBoundaries_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P965
open I01 S08 P799 P961

/-- Slots strictly between the active one and the target on one side, at state `i` of the caller named `n`. -/
def sideLen (x : PalmSample) (n : S12.Address) (i : ℕ) (s : F14.Side) : ℕ :=
  ((mosaicState x n i).map fun z => (z.frame.sideList s).length).getD 0

/-- Least length of a side at the states `l, ..., r`. -/
def low (x : PalmSample) (n : S12.Address) (l r : ℕ) (s : F14.Side) : ℕ :=
  sInf {k | ∃ i, l ≤ i ∧ i ≤ r ∧ k = sideLen x n i s}

variable {x : PalmSample} {n : S12.Address}

theorem low_self (l : ℕ) (s : F14.Side) : low x n l l s = sideLen x n l s := by
  have : {k | ∃ i, l ≤ i ∧ i ≤ l ∧ k = sideLen x n i s} = {sideLen x n l s} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨i, h1, h2, h3⟩ => by rw [h3, le_antisymm h2 h1], fun h => ⟨l, le_rfl, le_rfl, h⟩⟩
  rw [low, this, csInf_singleton]

theorem low_succ {l r : ℕ} (h : l ≤ r) (s : F14.Side) :
    low x n l (r + 1) s = min (low x n l r s) (sideLen x n (r + 1) s) := by
  have h1 : {k | ∃ i, l ≤ i ∧ i ≤ r + 1 ∧ k = sideLen x n i s} =
      {k | ∃ i, l ≤ i ∧ i ≤ r ∧ k = sideLen x n i s} ∪ {sideLen x n (r + 1) s} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge r i with h4 | h4
      · exact .inr (by rw [h3, show i = r + 1 by omega])
      · exact .inl ⟨i, h1, h4, h3⟩
    · rintro (⟨i, h1, h2, h3⟩ | h3)
      · exact ⟨i, h1, by omega, h3⟩
      · exact ⟨r + 1, by omega, le_rfl, h3⟩
  have h2 : {k | ∃ i, l ≤ i ∧ i ≤ r ∧ k = sideLen x n i s}.Nonempty := ⟨_, l, le_rfl, h, rfl⟩
  rw [low, h1, csInf_union (OrderBot.bddBelow _) h2 (OrderBot.bddBelow _) (singleton_nonempty _), csInf_singleton]
  rfl

def lows (x : PalmSample) (n : S12.Address) (l r : ℕ) : SideLengths := ⟨low x n l r .left, low x n l r .right⟩

theorem lows_get (l r : ℕ) (s : F14.Side) : (lows x n l r).get s = low x n l r s := by cases s <;> rfl

theorem lows_succ {l r : ℕ} (h : l ≤ r) {w} (hw : mosaicState x n (r + 1) = some w) :
    lows x n l (r + 1) = clamp (lows x n l r) w.frame.lengths := by
  simp only [lows, clamp, low_succ h, sideLen, hw, Option.map_some, Option.getD_some]
  rfl

/-- **Survival.** Of a side list at a later state exactly the entries below `low` were on the boundary at the earlier
state, and they stand at the same height as there. -/
theorem survive {c} (hc : mosaicCaller x n = some c) {l : ℕ} {z} (hz : mosaicState x n l = some z)
    (hp : 0 < z.disk.filling.1) (hd : Function.Injective z.disk.dart) : ∀ (d : ℕ) {w}, mosaicState x n (l + d) = some w →
      l + d ≤ (mosaicTrace x n).length → OldBoundary z.disk.boundary w.disk ∧
        SidePrefix z.disk.boundary w.frame (lows x n l (l + d)) ∧ Agree z.frame w.frame (lows x n l (l + d)) := by
  intro d
  induction d with
  | zero =>
    intro w hw _
    cases hz.symm.trans hw
    have hl : ∀ s, (lows x n l (l + 0)).get s = (z.frame.sideList s).length := fun s => by
      rw [lows_get, Nat.add_zero, low_self, sideLen, hz]; rfl
    refine ⟨oldBoundary_of_subset hd fun _ h => h, fun s => ⟨(hl s).le, fun i hi => ?_⟩, fun _ _ _ => rfl⟩
    rw [hl s]
    exact iff_of_true (P1312.frame_boundary hc hz hp (.inr (.inr ⟨s, List.getElem_mem hi⟩))) hi
  | succ d ih =>
    intro w hw hlen
    have he : (mosaicTrace x n)[l + d]? = some (mosaicTrace x n)[l + d] := List.getElem?_eq_getElem (by omega)
    obtain ⟨y, hy, hv, -, -, hs⟩ := P872.step_data hc he
    cases (show mosaicState x n (l + d + 1) = some w from hw).symm.trans hs
    obtain ⟨h1, h2, h3⟩ := ih hy (by omega)
    have hl := lows_succ (x := x) (n := n) (show l ≤ l + d by omega) hs
    rw [← Nat.add_assoc, hl]
    exact ⟨oldBoundary_after hv h1, P951.Gap2_of _ _ _ _ hv _ _ h1 h2, agree_after hv h2 h3⟩

/-- The first frame in positions on the rim: heights are counted from the target. -/
theorem first_left {B : List ℕ} {S T h : ℕ} (hT : T < B.length) (hh : h < ((frameAt B S T).sideList .left).length) :
    ((frameAt B S T).sideList .left)[h]? = B[(T + B.length - 1 - h) % B.length]? := by
  have hp : 0 < B.length := by omega
  simp only [frameAt, SlotFrame.sideList, List.length_reverse, List.length_drop, List.length_rotate, Nat.mod_eq_of_lt hT] at hh ⊢
  rw [List.getElem?_reverse (by simpa using hh), List.getElem?_drop, List.length_drop, List.length_rotate,
    List.getElem?_rotate (by omega)]
  congr 2
  omega

theorem first_right {B : List ℕ} {S T h : ℕ} (hT : T < B.length) (hh : h < ((frameAt B S T).sideList .right).length) :
    ((frameAt B S T).sideList .right)[h]? = B[(T + 1 + h) % B.length]? := by
  simp only [frameAt, SlotFrame.sideList, List.length_drop, List.length_take, List.length_rotate] at hh ⊢
  rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_rotate (by omega), Nat.mod_eq_of_lt hT]
  congr 2
  omega

#print axioms survive
#print axioms first_left
#print axioms first_right
end CriticalFK.P965
