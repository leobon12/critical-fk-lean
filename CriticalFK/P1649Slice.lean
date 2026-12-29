import CriticalFK.P1649Jump
import CriticalFK.P1648Outer

/-! P1649: the outer side of a slice of a ring is an interval on one side of the caller just after the jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P872 P865 P1514 P1374
open P1645 (Here)

theorem side_right {s : F14.Side} (h : s ≠ .left) : s = .right := by
  cases s
  · exact (h rfl).elim
  · rfl

theorem filter_fst (L : List (ℕ × ℕ)) (q : ℕ → Bool) : (L.filter fun a => q a.1).map Prod.fst = (L.map Prod.fst).filter q := by
  rw [List.filter_map]; rfl

/-- The outer list of a slice is a part of the boundary. -/
theorem outer_list {B : List ℕ} {ρ a n : ℕ} (hρ : ρ ∉ B) (hn : a + n ≤ B.length + 1) :
    ((((List.range' a n).map fun r => if r = 0 then ρ else B[r - 1]?.getD 0).zipIdx).filter fun q => q.1 ∈ B).map Prod.fst =
      (B.drop (max a 1 - 1)).take (a + n - 1 - (max a 1 - 1)) := by
  have key : ∀ a n, a + n ≤ B.length → ((List.range' (a + 1) n).map fun r => if r = 0 then ρ else B[r - 1]?.getD 0) = (B.drop a).take n := by
    intro a n h
    apply List.ext_getElem
    · simp; omega
    · intro k h1 h2
      simp only [List.length_map, List.length_range'] at h1
      have h3 : a + k < B.length := by omega
      simp [show a + 1 + k - 1 = a + k by omega, List.getElem?_eq_getElem h3]
  have all : ∀ a n, ((B.drop a).take n).filter (fun q => decide (q ∈ B)) = (B.drop a).take n := fun a n =>
    List.filter_eq_self.2 fun v hv => decide_eq_true (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  rw [filter_fst _ fun v => decide (v ∈ B), List.zipIdx_map_fst]
  rcases a with - | a
  · rcases n with - | n
    · simp
    · rw [List.range'_succ, List.map_cons, List.filter_cons, ite_eq_right (by simpa using hρ), key 0 n (by omega), all]
      congr 1; omega
  · rw [key a n (by omega), all]
    congr 1
    · omega
    · congr 1; omega

section one
variable {x : PalmSample} {n : S12.Address} {l : ℕ} {w : PeelState (ST1.representative x.2.1.1.1)}

/-- The slots of one side on the boundary, from the active slot on. -/
theorem side_place (hz : mosaicState x n l = some w) (hw : w.Valid) {α : ℕ} (hα : w.disk.boundary[α]? = some w.frame.active) (s : F14.Side) {q v : ℕ} {y : ℤ}
    (h0 : 0 ≤ y) (h1 : y ≤ sideLen x n l s) (hq : (q : ℤ) = α - P1648.sg s * y) (hv : w.disk.boundary[q]? = some v) : Dep x n l s y v := by
  rw [P1647.sideLen_eq hz] at h1
  rcases h0.eq_or_lt with h2 | h2
  · subst h2
    obtain rfl : q = α := by simpa using hq
    exact .inl ⟨rfl, w, hz, Option.some.inj (hα.symm.trans hv)⟩
  obtain ⟨hL, hs, -⟩ := P1648.slot_place hw hα
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (w.frame.sideList s).length - y := ⟨((w.frame.sideList s).length - y).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hl : i < (w.frame.sideList s).length := by omega
  obtain ⟨r, h3, h4⟩ := hs s i _ (List.getElem?_eq_getElem hl)
  have h5 := (List.getElem?_eq_some_iff.1 h3).1
  have h6 := (List.getElem?_eq_some_iff.1 hv).1
  have : r = q := by
    rw [show ((w.frame.sideList s).length : ℤ) - i = y by omega] at h4
    omega
  subst this
  refine .inr (.inr ⟨i, by rw [P1647.sideLen_eq hz]; exact hi, w, hz, ?_⟩)
  rw [List.getElem?_eq_getElem hl, ← h3, hv]

/-- An interval of the boundary, read along the left side. -/
theorem left_reads (hz : mosaicState x n l = some w) (hw : w.Valid) (hα : w.disk.boundary[0]? = some w.frame.active) {a b : ℕ}
    (hb : b ≤ sideLen x n l .left + 1) : Reads ((w.disk.boundary.drop a).take (b - a)) a b (Dep x n l .left) := by
  have hL := (P1648.slot_place hw hα).1
  have hs := P1647.sideLen_eq hz .left
  simp only [SlotFrame.sideList] at hs
  refine ⟨by simp only [List.length_take, List.length_drop]; omega, fun k v hv v' => ?_⟩
  have hk := (List.getElem?_eq_some_iff.1 hv).1
  simp only [List.length_take, List.length_drop] at hk
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop] at hv
  have := side_place hz hw hα .left (q := a + k) (y := a + k) (by omega) (by omega) (by simp [P1648.sg]) hv
  exact ⟨fun h => this.val h, fun h => h ▸ this⟩

/-- An interval of the boundary before the active slot, read along the right side. -/
theorem right_reads (hz : mosaicState x n l = some w) (hw : w.Valid) {α : ℕ} (hα : w.disk.boundary[α]? = some w.frame.active)
    (hr : α ≤ sideLen x n l .right) {a b : ℕ} (hb : b ≤ α + 1) (hab : a ≤ b) :
    Reads ((w.disk.boundary.drop a).take (b - a)).reverse (α + 1 - b) (α + 1 - a) (Dep x n l .right) := by
  have h5 := (List.getElem?_eq_some_iff.1 hα).1
  have hl : ((w.disk.boundary.drop a).take (b - a)).length = b - a := by simp only [List.length_take, List.length_drop]; omega
  refine ⟨by rw [List.length_reverse, hl]; omega, fun k v hv v' => ?_⟩
  have hk := (List.getElem?_eq_some_iff.1 hv).1
  rw [List.length_reverse, hl] at hk
  rw [List.getElem?_reverse (by omega), hl, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop] at hv
  have := side_place hz hw hα .right (q := a + (b - a - 1 - k)) (y := α + 1 - b + k) (by omega) (by omega) (by simp only [P1648.sg]; omega) hv
  exact ⟨fun h => this.val h, fun h => h ▸ this⟩
end one

section gen
variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {s : F14.Side} {y y' : ℕ → ℤ}

theorem Hgt.min (C : Ctx X P h m N) (H : Hgt X P h m n s y) (H' : Hgt X P h m n s y') : Hgt X P h m n s fun j => Min.min (y j) (y' j) := by
  rcases H.le C H' with e | e
  · exact H.congr (e.mono fun j e => min_eq_left e)
  · exact H'.congr (e.mono fun j e => min_eq_right (not_le.1 e).le)

theorem Hgt.max (C : Ctx X P h m N) (H : Hgt X P h m n s y) (H' : Hgt X P h m n s y') : Hgt X P h m n s fun j => Max.max (y j) (y' j) := by
  rcases H.le C H' with e | e
  · exact H'.congr (e.mono fun j e => max_eq_right e)
  · exact H.congr (e.mono fun j e => max_eq_left (not_le.1 e).le)
end gen

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}
local notation "XX" => fun j => p.finite j ω

/-- **The outer sides of the slices.** -/
theorem Env.outer (E : Env p ω m h) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    Good XX p.scale h m (Names p ω h m) (lab p ω h m i true 0) := by
  have hj := (ring_jump hr).1
  have C := E.ctx
  have hn : r.address ∈ Names p ω h m := .inl (Base0.of hi (by rintro ⟨_, _, rfl⟩; cases hr) (by rintro a rfl; cases hr))
  obtain ⟨c0, ca⟩ := E.cut hi hj
  obtain ⟨s, hs⟩ := P1648.ring_side E.seen hi hr
  obtain ⟨c1, c2, hcut⟩ := P1648.ring_times (m := m) hi hr
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ q.1 = runs.length ∧
      q.2.1 = ⌊(q.1 : ℝ) * mosaicTime m (P1648.ringTimes r).1⌋₊ ∧ q.2.2 = ⌊(q.1 : ℝ) * mosaicTime m (P1648.ringTimes r).2⌋₊ ∧
      q.2.1 < q.2.2 ∧ q.2.2 ≤ q.1 ∧ 3 ≤ q.1 ∧ mosaicState (p.finite j ω) r.address (stp XX p.scale h m r.address (.afterJump i) j) = some e.after ∧ e.after.Valid ∧
      sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.afterJump i) j) s + 2 =
        sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.beforeJump i) j) s + q.1 ∧
      e.after.disk.boundary[P1648.act0 s q.1]? = some e.after.frame.active ∧
      P1648.act0 s q.1 ≤ sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.afterJump i) j) .right ∧
      lab p ω h m i true 0 j = (e.after.disk.boundary.drop (max (if s = .left then q.2.1 else q.1 - q.2.2) 1 - 1)).take
        ((if s = .left then q.2.1 else q.1 - q.2.2) + (q.2.2 - q.2.1) - 1 - (max (if s = .left then q.2.1 else q.1 - q.2.2) 1 - 1)) := by
    filter_upwards [P1648.ring_state E.seen hi hr, E.late.legal.at hi, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := P1647.valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := P1647.face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨-, -, k3, k4, -⟩ := P1648.outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    obtain ⟨z', e', s', runs', k1, k2, k5, k6, k7, ⟨ρ, hρ, k8⟩, -⟩ := P1648.face_read hi hr hv
    cases h3.1.symm.trans k1.1; cases h3.2.symm.trans k1.2
    cases h7.symm.trans k5
    rw [hcut] at k6 k7 k8
    dsimp only at k6 k7 k8
    obtain ⟨lo, hlo⟩ : ∃ lo : ℕ, lo = ⌊(runs.length : ℝ) * mosaicTime m (P1648.ringTimes r).1⌋₊ := ⟨_, rfl⟩
    obtain ⟨hh, hhh⟩ : ∃ hh : ℕ, hh = ⌊(runs.length : ℝ) * mosaicTime m (P1648.ringTimes r).2⌋₊ := ⟨_, rfl⟩
    rw [← hlo, ← hhh] at k6 k8
    rw [← hhh] at k7
    have e1 := P1647.sideLen_eq h5
    have e0 := P1647.sideLen_eq h3.1
    have hL : e.after.frame.left.length + e.after.frame.right.length + 2 = e.after.disk.boundary.length := (P1648.slot_place hw k3).1.symm
    refine ⟨(runs.length, lo, hh), z, e, runs, h3, h7, rfl, hlo, hhh, k6, k7, h8, h5, hw, ?_, k3, ?_, ?_⟩
    · rw [show sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.afterJump i) j) s = _ from e1 s,
        show sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.beforeJump i) j) s = _ from e0 s]
      omega
    · rw [show sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.afterJump i) j) .right = _ from e1 .right]; exact k4
    · rw [lab, k8, ← outer_list hρ ?_]
      · by_cases h0 : s = .left
        · simp only [h0, ite_true]
        · simp only [h0, ite_false]
      · cases s <;> simp only [SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 ⊢ <;> omega
  obtain ⟨q, G⟩ := G.choice
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ (q j).1 = runs.length :=
    G.mono fun j ⟨z, e, runs, h1, h2, h3, _⟩ => ⟨z, e, runs, h1, h2, h3⟩
  have hB := C.side hn c0 s
  have hA := C.side hn ca s
  -- the heights of the two cuts, at least the length before the jump
  have cut : ∀ t, RingCut h i r.address t → ∀ v : ℕ → ℕ, (∀ᶠ j in atTop, v j = ⌊((q j).1 : ℝ) * mosaicTime m t⌋₊) → (∀ᶠ j in atTop, v j ≤ (q j).1) →
      Hgt XX p.scale h m r.address s fun j => (sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.afterJump i) j) s : ℤ) + 2 - v j := by
    intro t ht v hv hv'
    rcases hB with ⟨a, ha⟩ | ⟨hb, -⟩
    swap
    · refine .inr ⟨tendsto_atTop_mono' _ ?_ hb, _, 0, .slice ht hNj, ?_⟩
      · filter_upwards [G, hv'] with j ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ h2; omega
      · filter_upwards [G, hv] with j ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ h2
        dsimp only [lowAt]; rw [P965.low_self, h2]
        change _ = ((sideLen (p.finite j ω) r.address (stp XX p.scale h m r.address (.beforeJump i) j) s : ℕ) : ℤ) + _ - _ + 0
        omega
    · exact absurd ha (by
        intro ha
        have := C.large r.address hn _ _ c0 c0 (.of_forall fun j => le_rfl) s
        obtain ⟨j, h1, h2⟩ := (ha.and (this.eventually_gt_atTop a)).exists
        rw [lowAt, P965.low_self] at h2
        exact absurd h1 (ne_of_gt h2))
  have u1 : ∀ᶠ j in atTop, (q j).2.1 = ⌊((q j).1 : ℝ) * mosaicTime m (P1648.ringTimes r).1⌋₊ ∧ (q j).2.1 ≤ (q j).1 := by
    filter_upwards [G] with j ⟨_, _, _, _, _, _, h, _, h1, h2, _⟩; exact ⟨h, by omega⟩
  have u2 : ∀ᶠ j in atTop, (q j).2.2 = ⌊((q j).1 : ℝ) * mosaicTime m (P1648.ringTimes r).2⌋₊ ∧ (q j).2.2 ≤ (q j).1 := by
    filter_upwards [G] with j ⟨_, _, _, _, _, _, _, h, h1, h2, _⟩; exact ⟨h, h2⟩
  have k1 := cut _ c1 (fun j => (q j).2.1) (u1.mono fun _ h => h.1) (u1.mono fun _ h => h.2)
  have k2 := cut _ c2 (fun j => (q j).2.2) (u2.mono fun _ h => h.1) (u2.mono fun _ h => h.2)
  by_cases h0 : s = .left
  · subst h0
    refine Good.side C hn ca .left (A := fun j => ((max (q j).2.1 1 - 1 : ℕ) : ℤ)) (B := fun j => (((q j).2.2 - 1 : ℕ) : ℤ))
      ((Hgt.min C (k1.add (-1)) hA).congr ?_) ((k2.add (-1)).congr ?_) ?_ ?_
    · exact .of_forall fun j => by omega
    · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _⟩; omega
    · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _, _, h4, _⟩; omega
    · filter_upwards [G] with j ⟨_, e, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rw [h9, ite_eq_left rfl, show (q j).2.1 + ((q j).2.2 - (q j).2.1) - 1 = (q j).2.2 - 1 by omega]
      exact left_reads h4 h5 h7 (by omega)
  · obtain rfl : s = .right := side_right h0
    have K : Good XX p.scale h m (Names p ω h m) fun j => (lab p ω h m i true 0 j).reverse := by
      refine Good.side C hn ca .right (A := fun j => ((q j).2.1 : ℤ)) (B := fun j => Min.min ((q j).2.2 : ℤ) ((q j).1 - 1))
        ((k1.add (-2)).congr ?_) ((Hgt.max C (hB.add (-1)) (k2.add (-2))).congr ?_) ?_ ?_
      · exact .of_forall fun j => by ring
      · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _, _, h4, _⟩
        clear hs hcut hNj cut; simp only [min_def, max_def]; split_ifs <;> omega
      · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _, _, h4, _⟩; omega
      · filter_upwards [G] with j ⟨_, e, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        rw [h9, ite_eq_right (by simp)]
        simp only [P1648.act0, reduceCtorEq, ite_false] at h7 h8
        have := right_reads h4 h5 h7 h8 (a := max ((q j).1 - (q j).2.2) 1 - 1) (b := (q j).1 - (q j).2.2 + ((q j).2.2 - (q j).2.1) - 1) (by omega) (by omega)
        convert this using 1 <;> omega
    exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

end CriticalFK.P1649
