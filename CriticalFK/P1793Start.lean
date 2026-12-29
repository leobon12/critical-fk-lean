import CriticalFK.P1793Same
import CriticalFK.P1802Source

/-! P1793, first half of `Gap10` for a terminal at `.start`. A fresh disk is read from its own root (`StartSafe`): the difference is 0. Any other
disk is read from its slot 0 (`start_read`): the position is the place on the rim, except that the slot 0 stands at 0 and at the perimeter, if the
frame has no target of its own. Which of the two is read is the same in all realizations (`twice`): both values are rows, the order of the values
is in `c.transports`, and the witness of the smaller one is the slot 0, by `SameLift.head` in all realizations. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1793
open I01 S08 P872 P873 P1649 P1514 P866
open P865 (pieces_get pieceAt request_eq fine_of firstAt firstAt_eq isRing ring_jump adm_of Occurs)
open P1802 (Once once_nil once_arc once_back)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l u h i v b y : ℕ} {r : MosaicRequest}
  {c : FiniteChartCode} {q : Row}

/-! ### The frame which starts at the slot 0 -/

theorem frame_read {B : List ℕ} {T : ℕ} (hB : 0 < B.length) :
    B[0]? = some (frameAt B 0 T).active ∧
    ((v, b) ∈ ((frameAt B 0 T).active :: (frameAt B 0 T).left.reverse ++ [(frameAt B 0 T).target]).zipIdx →
      B[b]? = some v ∨ b = B.length ∧ B[0]? = some v) ∧
    ((v, b) ∈ sideLabels (frameAt B 0 T) .right → b = 0 ∧ B[0]? = some v ∨ 0 < b ∧ b < B.length ∧ B[B.length - b]? = some v) := by
  set R := B.length with hR
  have ht : T % R < R := Nat.mod_lt _ hB
  set t := T % R with htd
  have get : ∀ j, j < R → (B.rotate t)[j]? = B[(j + t) % R]? := fun j hj => List.getElem?_rotate (by omega)
  set s := (0 + R - t) % R with hs
  have hsR : s < R := Nat.mod_lt _ hB
  have hst : (t = 0 ∧ s = 0) ∨ (0 < t ∧ s = R - t) := by
    rcases Nat.eq_zero_or_pos t with h | h
    · left; exact ⟨h, by rw [hs, h]; simp⟩
    · right; exact ⟨h, by rw [hs, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]⟩
  have some_get : ∀ j, j < R → B[j]? = some (B[j]?.getD 0) := fun j hj => by rw [List.getElem?_eq_getElem hj]; rfl
  have hact : (frameAt B 0 T).active = B[0]?.getD 0 := by
    change (B.rotate t)[s]?.getD 0 = _
    rw [get s hsR]
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp
    · rw [h2, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have htgt : (frameAt B 0 T).target = B[t]?.getD 0 := by
    change (B.rotate t)[0]?.getD 0 = _
    rw [get 0 hB, Nat.zero_add, Nat.mod_eq_of_lt ht]
  have hl : (frameAt B 0 T).left.reverse = (B.rotate t).drop (s + 1) := by
    change ((B.rotate t).drop (s + 1)).reverse.reverse = _
    rw [List.reverse_reverse]
  have hr : (frameAt B 0 T).right = ((B.rotate t).take s).drop 1 := rfl
  refine ⟨by rw [hact]; exact some_get 0 hB, fun hv => ?_, fun hv => ?_⟩
  · rw [List.mk_mem_zipIdx_iff_getElem?, hl, hact, htgt] at hv
    have hlen := (List.getElem?_eq_some_iff.1 hv).1
    simp only [List.length_append, List.length_cons, List.length_drop, List.length_rotate, List.length_nil] at hlen
    rcases b with - | j
    · left
      simp only [List.cons_append, List.getElem?_cons_zero] at hv
      rw [← hv]; exact some_get 0 hB
    · simp only [List.cons_append, List.getElem?_cons_succ] at hv
      rw [List.getElem?_append] at hv
      simp only [List.length_drop, List.length_rotate, List.getElem?_drop] at hv
      split_ifs at hv with h
      · left
        rw [get _ (by omega)] at hv
        rw [← hv]; congr 1
        rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show s + 1 + j + t = (j + 1) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hj : j = R - (s + 1) := by omega
        rw [hj, Nat.sub_self, List.getElem?_cons_zero] at hv
        rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; rw [h1] at hv; exact ⟨by omega, by rw [← hv]; exact some_get 0 hB⟩
        · left; rw [show j + 1 = t by omega, ← hv]; exact some_get t ht
  · rcases mem_sideLabels.1 hv with ⟨rfl, rfl⟩ | ⟨g, h1, h2⟩
    · left; exact ⟨rfl, by rw [hact]; exact some_get 0 hB⟩
    · right
      change g + b = (frameAt B 0 T).right.length at h1
      change (frameAt B 0 T).right[g]? = some v at h2
      have h3 := (List.getElem?_eq_some_iff.1 h2).1
      rw [hr] at h1 h2 h3
      simp only [List.length_drop, List.length_take, List.length_rotate] at h1 h3
      rw [List.getElem?_drop, List.getElem?_take, ite_eq_left (by omega), get _ (by omega)] at h2
      refine ⟨by omega, by omega, ?_⟩
      rw [← h2]; congr 1
      rcases hst with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **What a terminal at `.start` reads**, if its disk is not fresh. -/
theorem start_read (hx : c.Realized x P m) (hi : (reqs c)[i]? = some (.terminal n .start)) (hf : freshAt x n = some false) (hy : y = 0 ∨ y = 1)
    (hv : (v, b) ∈ chartInterface x P c.key.requests m (i, false, y)) :
    0 < (rim x n).length ∧
    (y = 0 → (b : ℤ) = rimPos x n v ∨ b = (rim x n).length ∧ rimPos x n v = 0) ∧
    (y = 1 → b = 0 ∧ rimPos x n v = 0 ∨ rimPos x n v = (rim x n).length - b ∧ 0 < rimPos x n v) ∧
    (rimPos x n v = 0 → (v, 0) ∈ chartInterface x P c.key.requests m (i, false, y)) ∧
    ((((chartInterface x P c.key.requests m (i, false, y)).head?).map Prod.fst = some v) ↔ rimPos x n v = 0) := by
  have A := adm_of hx.1
  obtain ⟨d, hd⟩ := P865.caller_of (A.valid i _ hi) (by rintro ⟨_, _, h⟩; cases h)
  have hz := P874.requestState_zero hd
  have hR : rim x n = d.disk.boundary := P1804.rim_eq hd
  have hfr : d.fresh = false := by
    unfold P866.freshAt at hf; rw [show mosaicCaller x n = some d from hd] at hf; simpa using hf
  have hS := P1803.source_zero hd hfr
  have hB : 0 < d.disk.boundary.length := by
    obtain ⟨w, hw, hp⟩ := A.alive i n .start hi
    cases hz.symm.trans hw
    rw [P656.boundary_length]; exact hp
  have e := stop_ports (x := x) (P := P) (m := m) hi y hz
  have hnf : ¬ (requestStep x P (mosaicRequests c.key.requests) m n .start = 0 ∧
      ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true) := fun h => by
    have := h.2
    rw [show (mosaicCaller x n) = some d from hd] at this
    simp [hfr] at this
  rw [ite_eq_right hnf] at e
  have hfr0 : (P874.start x d).frame = frameAt d.disk.boundary 0 (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)) := by
    change frameAt d.disk.boundary d.sourceIndex _ = _
    rw [hS]
  rw [hfr0] at e
  obtain ⟨g1, g2, g3⟩ := frame_read (v := v) (b := b) (T := d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)) hB
  set f := frameAt d.disk.boundary 0 (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)) with hfd
  have pos : ∀ {p w : ℕ}, d.disk.boundary[p]? = some w → rimPos x n w = p := fun h => (P1805.rim_place ⟨d, hd, h⟩).2
  have back : v ∈ rim x n → rimPos x n v = 0 → v = f.active := fun h1 h2 => by
    obtain ⟨p, d', hd', hp⟩ := P1805.place_rim h1
    cases hd.symm.trans hd'
    have := pos hp
    obtain rfl : p = 0 := by omega
    exact Option.some.inj (hp.symm.trans g1)
  have hrim := start_rim hx hi hy hv
  have head : ((chartInterface x P c.key.requests m (i, false, y)).head?) = some (f.active, 0) := by
    rw [e]; rcases hy with rfl | rfl
    · simp [List.zipIdx_cons]
    · simp [sideLabels, List.zipIdx_cons]
  rw [head]
  refine ⟨by rw [hR]; exact hB, ?_, ?_, fun h => ?_, ?_⟩
  · rintro rfl
    rw [e] at hv
    rcases g2 (by simpa using hv) with h | ⟨h1, h2⟩
    · exact .inl (pos h).symm
    · exact .inr ⟨by rw [hR]; exact h1, by rw [pos h2]; rfl⟩
  · rintro rfl
    rw [e] at hv
    rcases g3 (by simpa using hv) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, by rw [pos h2]; rfl⟩
    · right; rw [pos h3, hR]; omega
  · rw [back hrim h]
    exact List.mem_of_mem_head? (by rw [head]; rfl)
  · constructor
    · intro h
      obtain rfl : f.active = v := by simpa using h
      rw [pos g1]; rfl
    · intro h; rw [back hrim h]; rfl

end CriticalFK.P1793
