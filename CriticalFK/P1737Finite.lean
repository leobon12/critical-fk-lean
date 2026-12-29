import CriticalFK.P1682Gaps
import CriticalFK.P1647Settle

/-! P1737, finite part: the number of the target in the rim of its birth; the place of a label in the rim of a parent, from its place in the rim
of a bridge child; the place in the original rim of a fresh caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1737
open I01 S08 P965 P1645 P1647 P1682

theorem mod_eq {a X R e : ℤ} (h0 : 0 ≤ a) (h1 : a < R) (h : a = X - e * R) : a = X % R := by
  rw [← Int.sub_mul_emod_self_right X e R, ← h, Int.emod_eq_of_lt h0 h1]

theorem idx_eq {B : List ℕ} (hB : B.Nodup) {i v : ℕ} (h : B[i]? = some v) : B.idxOf v = i := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hB.idxOf_getElem i h1

/-- Places after a rotation. -/
theorem idx_rotate {B : List ℕ} (hB : B.Nodup) {v : ℕ} (hv : v ∈ B) (S : ℕ) :
    ((B.rotate S).idxOf v : ℤ) = ((B.idxOf v : ℤ) - S) % B.length := by
  have hv' : v ∈ B.rotate S := List.mem_rotate.2 hv
  have h1 := List.idxOf_lt_length_iff.2 hv'
  rw [List.length_rotate] at h1
  have h2 := List.getElem?_idxOf hv'
  rw [List.getElem?_rotate h1] at h2
  rw [idx_eq hB h2]
  push_cast
  rw [Int.emod_sub_emod, add_sub_cancel_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast h1)]

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- **The number of the target** in the original rim. -/
theorem birth_value (hc : mosaicCaller x n = some c)
    (hu : ∀ i ≤ n.length, ∀ j ≤ n.length, ∀ c d, mosaicCaller x (n.take i) = some c → mosaicCaller x (n.take j) = some d →
      c.disk.key = d.disk.key → n.take i = n.take j) (ht : (targetPoolIndex x n).isSome) :
    ∃ t, c.target x.2.1 = some t ∧ birthMarkValue x (targetKey x n) = c.originalRim.idxOf t := by
  obtain ⟨J, b, h1, h2, -, h4, h5⟩ := P964.last_fresh n hc
  have hb := P964.poolBirth_eq hc hu h1
  have hT : ∀ i, b.targetAt x.2.1 i = c.targetAt x.2.1 i := fun i => by unfold FanCaller.targetAt; rw [h4, h5]
  by_cases h : ∃ j, ∃ t, c.targetAt x.2.1 j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
  · have e1 : targetPoolIndex x n = some (Nat.find h) := by
      unfold targetPoolIndex; simp only [hc]; exact dite_eq_left h
    have e2 : c.target x.2.1 = c.targetAt x.2.1 (Nat.find h) := by unfold FanCaller.target; exact dite_eq_left h
    obtain ⟨t, h6, -⟩ := Nat.find_spec h
    refine ⟨t, e2.trans h6, ?_⟩
    unfold birthMarkValue targetKey
    simp only [hb, h2, e1, Option.getD_some, hT, h6, Option.map_some, h5]
  · exfalso
    have e1 : targetPoolIndex x n = none := by unfold targetPoolIndex; simp only [hc]; exact dite_eq_right h
    rw [e1] at ht; cases ht

/-- What must be added to the place on the rim of a child which is cut off by a bridge on the side `s` at the step `l`. -/
def shift (x : PalmSample) (n : S12.Address) (l : ℕ) (k : ℤ) (s : F14.Side) : ℤ :=
  sourceAt x n + sideLen x n 0 .left + 1 + match s with
    | .left => - (sideLen x n l .left : ℤ)
    | .right => 1 + sideLen x n l .right - k

/-- **From the rim of a bridge child to the rim of the parent.** -/
theorem lift_idx (hc : mosaicCaller x n = some c) {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e)
    {s : F14.Side} {k : ℕ} (hs : e.step = .bridge s k) {v : ℕ} (hv : v ∈ e.child.boundary) (hv' : v ∈ c.disk.boundary) :
    (c.disk.boundary.idxOf v : ℤ) = ((e.child.boundary.idxOf v : ℤ) + shift x n l k s) % rimLen x n := by
  have h0 : 0 < (mosaicTrace x n).length := List.length_pos_of_mem (List.mem_of_getElem? he)
  obtain ⟨z0, R, hz0⟩ := rim_of hc h0
  obtain ⟨z', hz', hpe, -⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨h, h1, -, h3⟩ := child_rim hpe hs (List.getElem?_idxOf hv) (targetAt x n)
  have h4 := side_old hc h0 (Nat.zero_le l) R.state hz h1
  have h5 := h4.2 (h4.1.1 (by rw [hz0]; exact hv'))
  obtain ⟨p', h6, h7⟩ := R.side s h v h5
  rw [idx_eq R.nodup h6]
  have hlt := (List.getElem?_eq_some_iff.1 h6).1
  have hlen := R.len
  obtain ⟨e1, he1⟩ : ∃ e1 : ℤ, targetAt x n = sourceAt x n + sideLen x n 0 .left + 1 - e1 * rimLen x n := by
    rcases R.tgt with h | h
    · exact ⟨0, by rw [h]; ring⟩
    · exact ⟨1, by rw [h]; ring⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : ℤ, (p' : ℤ) = pos (targetAt x n) s h - e2 * rimLen x n := by
    rcases h7 with h | h | h
    · exact ⟨0, by rw [h]; ring⟩
    · exact ⟨-1, by rw [h]; ring⟩
    · exact ⟨1, by rw [h]; ring⟩
  refine mod_eq (e := e1 + e2) (by omega) (by omega) ?_
  rw [he2, h3]
  cases s with
  | left => simp only [shift, sideLen_eq hz, SlotFrame.sideList]; linear_combination he1
  | right => simp only [shift, sideLen_eq hz, SlotFrame.sideList]; linear_combination he1

/-- The original rim of a fresh caller begins at the source. -/
theorem fresh_idx (hc : mosaicCaller x n = some c) (hf : c.fresh = true) {v : ℕ} (hv : v ∈ c.disk.boundary) :
    (c.originalRim.idxOf v : ℤ) = ((c.disk.boundary.idxOf v : ℤ) - sourceAt x n) % rimLen x n := by
  have C := P964.clear_mosaic n hc
  have hr : c.originalRim = c.disk.boundary.rotate c.sourceIndex := by
    rcases C.shape with ⟨-, D, b, rfl⟩ | ⟨h, -⟩
    · rfl
    · rw [hf] at h; cases h
  rw [hr, idx_rotate (P656.boundary_nodup c.disk C.inj) hv, sourceAt_eq hc, rimLen_eq hc, P656.boundary_length]

/-- A caller which goes on with an old list was cut off by a bridge; its rim list is that of the parent, and its eligible labels were on the rim of the parent. -/
theorem old_birth {d : FanCaller (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x n = some d) {e : PeelEvent (ST1.representative x.2.1.1.1)}
    (hf : (detachedCaller x.2.1 d e).fresh = false) :
    (∃ s k, e.step = .bridge s k) ∧ (detachedCaller x.2.1 d e).originalRim = d.originalRim ∧
      ∀ v ∈ (detachedCaller x.2.1 d e).eligible, v ∈ d.disk.boundary := by
  rcases P957.detached_shape x.2.1 d e with ⟨pos, h⟩ | ⟨-, h⟩
  · rw [h] at hf; cases hf
  · refine ⟨?_, by rw [h], fun v hv => ?_⟩
    · cases hs : e.step with
      | bridge s k => exact ⟨s, k, rfl⟩
      | face s runs => simp only [detachedCaller, hs, freshCaller] at hf; cases hf
    · rw [h] at hv
      exact (((P964.clear_mosaic n hd).el v).1 (List.mem_filter.1 hv).1).2

end CriticalFK.P1737
