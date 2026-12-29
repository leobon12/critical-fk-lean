import CriticalFK.P2246Near

/-! P2279: what a sweep does to a rim. The rim before the sweep is U ++ C, the rim after it N ++ C (cyclic lists): U the labels at its slots, N the new labels, C what stays. The labels of U and of N stand in the order of
their positions, counted from the active slot: port 0 upwards, port 1 downwards (`Cut`, `cut_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2279
open I01 S03 S08 P1856 P2051 P2052 P2129 P2246 P1649
open P865 (request_eq)

/-! ### Lists -/
/-- The rim from the target to the target, the active slot at the place `b.right.length`. -/
abbrev line (b : SlotFrame) : List ℕ := b.slots.reverse

theorem line_eq (b : SlotFrame) : line b = b.right ++ b.active :: (b.left.reverse ++ [b.target]) := by
  rw [line, P656.slots_reverse]; simp

theorem line_left {b : SlotFrame} {v j : ℕ} : (v,j) ∈ sideLabels b .left ↔ j ≤ b.left.length ∧ (line b)[b.right.length + j]? = some v := by
  rw [show sideLabels b .left = (b.active :: b.left.reverse).zipIdx from rfl, List.mem_zipIdx_iff_getElem?, line_eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.cons_append]
  dsimp only
  constructor
  · intro h
    have h1 := (List.getElem?_eq_some_iff.1 h).1
    exact ⟨by simpa [Nat.lt_succ_iff] using h1, by rw [List.getElem?_append_left h1]; exact h⟩
  · rintro ⟨h1, h⟩
    rwa [List.getElem?_append_left (by simpa [Nat.lt_succ_iff] using h1)] at h

theorem line_right {b : SlotFrame} {v j : ℕ} : (v,j) ∈ sideLabels b .right ↔ j ≤ b.right.length ∧ (line b)[b.right.length - j]? = some v := by
  rw [show sideLabels b .right = (b.active :: b.right.reverse).zipIdx from rfl, List.mem_zipIdx_iff_getElem?, line_eq,
    show b.right ++ b.active :: (b.left.reverse ++ [b.target]) = (b.right ++ [b.active]) ++ (b.left.reverse ++ [b.target]) by simp, List.getElem?_append_left (by simp),
    show b.active :: b.right.reverse = (b.right ++ [b.active]).reverse by simp]
  dsimp only
  have key : j ≤ b.right.length → (b.right ++ [b.active]).reverse[j]? = (b.right ++ [b.active])[b.right.length - j]? := fun h => by
    rw [List.getElem?_reverse (by simp; omega)]; congr 1; simp
  constructor
  · intro h
    have h1 : j ≤ b.right.length := by have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
    exact ⟨h1, key h1 ▸ h⟩
  · rintro ⟨h1, h⟩; rwa [key h1]

/-- **What stays is one arc of the rim.** -/
theorem split {z w : SlotFrame} {l r : ℕ} (tL : w.left.take l = z.left.take l) (tR : w.right.take r = z.right.take r) (hT : w.target = z.target)
    (nL : ∀ v ∈ w.left.drop l, v ∉ line z) (nR : ∀ v ∈ w.right.drop r, v ∉ line z) (uL : ∀ v ∈ z.left.drop l, v ∈ line w → v = w.active) (uR : ∀ v ∈ z.right.drop r, v ∈ line w → v = w.active)
    (hg : z.active ∉ line w) (hz : (line z).Nodup)
    (hA : w.active ∈ line z → (w.left.length = l ∧ z.left[l]? = some w.active) ∨ (w.right.length = r ∧ z.right[r]? = some w.active)) :
    ∃ X U N Y, line z = X ++ U ++ Y ∧ line w = X ++ N ++ Y ∧ Y ≠ [] ∧ U ≠ [] ∧ (∀ v ∈ U, v ∉ line w) ∧ ∀ v ∈ N, v ∉ line z := by
  have e1 := line_eq z
  have e2 := line_eq w
  have a1 := (List.take_append_drop l z.left).symm
  have a2 := (List.take_append_drop r z.right).symm
  have b1 := (List.take_append_drop l w.left).symm
  have b2 := (List.take_append_drop r w.right).symm
  rw [tL] at b1; rw [tR] at b2
  by_cases h : w.active ∈ line z
  · rcases hA h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have c1 : z.left.drop l = w.active :: z.left.drop (l+1) := by
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
        rw [List.drop_eq_getElem_cons h3, h4]
      have c2 : w.left.drop l = [] := List.drop_eq_nil_of_le h1.le
      have e1' : line z = z.right.take r ++ (z.right.drop r ++ z.active :: (z.left.drop (l+1)).reverse) ++ (w.active :: (z.left.take l).reverse ++ [z.target]) := by
        rw [e1]; conv_lhs => rw [a1, a2, c1]
        simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      have hne : ∀ v ∈ z.right.drop r ++ z.active :: (z.left.drop (l+1)).reverse, v ≠ w.active := fun v hv e => by
        rw [e1'] at hz
        have := (List.nodup_append.1 hz).2.2 v (List.mem_append_right _ hv) w.active (by simp)
        exact this e
      refine ⟨z.right.take r, _, w.right.drop r, _, e1', ?_, by simp, by simp, fun v hv hw => ?_, nR⟩
      · rw [e2]; conv_lhs => rw [b1, b2, c2, hT]
        simp only [List.append_assoc, List.cons_append, List.append_nil]
      · have hn := hne v hv
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv
        rcases hv with hv | rfl | hv
        · exact hn (uR v hv hw)
        · exact hg hw
        · exact hn (uL v (by rw [c1]; exact List.mem_cons_of_mem _ hv) hw)
    · have c1 : z.right.drop r = w.active :: z.right.drop (r+1) := by
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
        rw [List.drop_eq_getElem_cons h3, h4]
      have c2 : w.right.drop r = [] := List.drop_eq_nil_of_le h1.le
      have e1' : line z = (z.right.take r ++ [w.active]) ++ (z.right.drop (r+1) ++ z.active :: (z.left.drop l).reverse) ++ ((z.left.take l).reverse ++ [z.target]) := by
        rw [e1]; conv_lhs => rw [a1, a2, c1]
        simp only [List.reverse_append, List.append_assoc, List.cons_append, List.nil_append]
      have hne : ∀ v ∈ z.right.drop (r+1) ++ z.active :: (z.left.drop l).reverse, v ≠ w.active := fun v hv e => by
        rw [e1', List.append_assoc] at hz
        exact (List.nodup_append.1 hz).2.2 w.active (by simp) v (List.mem_append_left _ hv) e.symm
      refine ⟨_, _, (w.left.drop l).reverse, _, e1', ?_, by simp, by simp, fun v hv hw => ?_, fun v hv => nL v (List.mem_reverse.1 hv)⟩
      · rw [e2]; conv_lhs => rw [b1, b2, c2, hT]
        simp only [List.reverse_append, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
      · have hn := hne v hv
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv
        rcases hv with hv | rfl | hv
        · exact hn (uR v (by rw [c1]; exact List.mem_cons_of_mem _ hv) hw)
        · exact hg hw
        · exact hn (uL v hv hw)
  · have old : ∀ {v}, v ∈ line z → v = w.active → False := fun h1 h2 => h (h2 ▸ h1)
    refine ⟨z.right.take r, z.right.drop r ++ z.active :: (z.left.drop l).reverse, w.right.drop r ++ w.active :: (w.left.drop l).reverse, (z.left.take l).reverse ++ [z.target], ?_, ?_, by simp, by simp,
      fun v hv hw => ?_, fun v hv => ?_⟩
    · rw [e1]; conv_lhs => rw [a1, a2]
      simp only [List.reverse_append, List.append_assoc, List.cons_append]
    · rw [e2]; conv_lhs => rw [b1, b2, hT]
      simp only [List.reverse_append, List.append_assoc, List.cons_append]
    · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv
      rcases hv with hv | rfl | hv
      · exact old (by rw [e1]; simp [List.mem_of_mem_drop hv]) (uR v hv hw)
      · exact hg hw
      · exact old (by rw [e1]; simp [List.mem_of_mem_drop hv]) (uL v hv hw)
    · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv
      rcases hv with hv | rfl | hv
      exacts [nR v hv, h, nL v hv]

theorem cyc_rot {l : List ℕ} {r v w} : Cyc (l.rotate r) v w ↔ Cyc l v w := by
  refine ⟨cyc_rotate, fun h => ?_⟩
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [List.eq_nil_of_length_eq_zero h0] at h ⊢; simpa using h
  · refine cyc_rotate (r := l.length - r % l.length) ?_
    rw [← List.rotate_mod l r, List.rotate_rotate, Nat.add_sub_cancel' (Nat.mod_lt _ h0).le, List.rotate_length]; exact h

theorem cyc_mid {X U Y : List ℕ} {v w} : Cyc (X ++ U ++ Y) v w ↔ Cyc (U ++ (Y ++ X)) v w := by
  rw [← cyc_rot (l := X ++ U ++ Y) (r := X.length), List.append_assoc, List.rotate_append_length_eq, List.append_assoc]

/-! ### One sweep -/
/-- Position on a side, counted from the active slot along the rim. -/
def co (y p : ℕ) : ℤ := if y = 0 then p else -p

/-- The rims before and after the sweep E. -/
structure Cut (S : Scene) (E : ℕ) where
  (U N C : List ℕ) (u n : ℤ)
  zrim : ∀ v w, Cyc (front S E) v w ↔ Cyc (U ++ C) v w
  wrim : ∀ v w, Cyc (rear S E false) v w ↔ Cyc (N ++ C) v w
  znd : (U ++ C).Nodup
  wnd : (N ++ C).Nodup
  hU : U ≠ []
  hC : C ≠ []
  used : ∀ v c, (∃ y e, Slot S E y e v ∧ c = co y e) ↔ ∃ i : ℕ, U[i]? = some v ∧ c = i - u
  made : ∀ v c, (∃ y p, (v,p) ∈ port S E true y ∧ c = co y p) ↔ ∃ i : ℕ, N[i]? = some v ∧ c = i - n
  /-- The rim after the sweep belongs to a disk. -/
  disk : ∃ D : EmbeddedDisk S.map, P659.Located D ∧ rear S E false = D.boundary

/-- Positions of a part of a line. -/
theorem part {b : SlotFrame} {X U Y L : List ℕ} (e : line b = X ++ U ++ Y) (hY : b.target ∉ U) (hU : ∀ v ∈ U, v ∉ L) (hX : ∀ v, v ∈ X ∨ v ∈ Y → v ∈ L) (v : ℕ) (c : ℤ) :
    (∃ y p, ((y = 0 ∨ y = 1) ∧ (v,p) ∈ sideLabels b (P1793.sd y) ∧ v ∉ L) ∧ c = co y p) ↔ ∃ i : ℕ, U[i]? = some v ∧ c = i - ((b.right.length : ℤ) - X.length) := by
  have inU : ∀ {q : ℕ}, (line b)[q]? = some v → v ∉ L → X.length ≤ q ∧ U[q - X.length]? = some v := fun {q} h1 h2 => by
    rw [e, List.append_assoc] at h1
    by_cases h3 : q < X.length
    · rw [List.getElem?_append_left h3] at h1; exact absurd (hX v (.inl (List.mem_of_getElem? h1))) h2
    rw [List.getElem?_append_right (by omega)] at h1
    by_cases h4 : q - X.length < U.length
    · rw [List.getElem?_append_left h4] at h1; exact ⟨by omega, h1⟩
    · rw [List.getElem?_append_right (by omega)] at h1; exact absurd (hX v (.inr (List.mem_of_getElem? h1))) h2
  constructor
  · rintro ⟨y, p, ⟨hy, h1, h2⟩, rfl⟩
    rcases hy with rfl | rfl
    · obtain ⟨h3, h4⟩ := line_left.1 (show (v,p) ∈ sideLabels b .left from h1)
      obtain ⟨h5, h6⟩ := inU h4 h2
      exact ⟨_, h6, by simp only [co, ite_true]; omega⟩
    · obtain ⟨h3, h4⟩ := line_right.1 (show (v,p) ∈ sideLabels b .right from h1)
      obtain ⟨h5, h6⟩ := inU h4 h2
      exact ⟨_, h6, by simp only [co, one_ne_zero, ite_false]; omega⟩
  · rintro ⟨i, h1, rfl⟩
    have hv := List.mem_of_getElem? h1
    have h2 : (line b)[X.length + i]? = some v := by
      rw [e, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1
    by_cases h3 : b.right.length ≤ X.length + i
    · refine ⟨0, X.length + i - b.right.length, ⟨.inl rfl, line_left.2 ⟨?_, by rwa [Nat.add_sub_cancel' h3]⟩, hU v hv⟩, by simp only [co, ite_true]; omega⟩
      by_contra h4
      have h5 := (List.getElem?_eq_some_iff.1 h2).1
      have h6 : (line b).length = b.right.length + b.left.length + 2 := by rw [line_eq]; simp; omega
      have h7 : (line b)[X.length + i]? = some b.target := by
        rw [show X.length + i = b.right.length + b.left.length + 1 by omega, line_eq, List.getElem?_append_right (by omega),
          show b.right.length + b.left.length + 1 - b.right.length = b.left.length + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
        simp
      exact hY (Option.some.inj (h2.symm.trans h7) ▸ hv)
    · refine ⟨1, b.right.length - (X.length + i), ⟨.inr rfl, line_right.2 ⟨by omega, by rwa [show b.right.length - (b.right.length - (X.length + i)) = X.length + i by omega]⟩, hU v hv⟩, ?_⟩
      simp only [co, one_ne_zero, ite_false]; omega

/-- **The rims of a sweep.** -/
theorem cut_of {S : Scene} (hF : S.Fit) {E : ℕ} (hE : Sweep S E) : Nonempty (Cut S E) := by
  obtain ⟨a, c, d, hr⟩ := hE
  obtain ⟨i, H⟩ := num_of_request hr
  obtain ⟨z, w, W⟩ := H.swept hF
  have A := W.alive
  have hz := A.valid W.before
  have hw := A.valid W.after
  have ex1 : ∃ y, mosaicState S.real.sample a (pc S i (.sweep a c d)).first = some y := ⟨z, W.before⟩
  have ex2 : ∃ y, mosaicState S.real.sample a (pc S i (.sweep a c d)).last = some y := ⟨w, W.after⟩
  have mz : ∀ v, v ∈ line z.frame ↔ v ∈ z.disk.boundary := fun v => by rw [List.mem_reverse]; exact P866.slots_boundary hz v
  have mw : ∀ v, v ∈ line w.frame ↔ v ∈ w.disk.boundary := fun v => by rw [List.mem_reverse]; exact P866.slots_boundary hw v
  have bz : ∀ {v}, Bd S.real.sample a (pc S i (.sweep a c d)).first v ↔ v ∈ line z.frame := fun {v} => by
    rw [mz]; exact ⟨fun ⟨y, h1, h2⟩ => by cases W.before.symm.trans h1; exact h2, fun h => ⟨z, W.before, h⟩⟩
  have bw : ∀ {v}, Bd S.real.sample a (pc S i (.sweep a c d)).last v ↔ v ∈ line w.frame := fun {v} => by
    rw [mw]; exact ⟨fun ⟨y, h1, h2⟩ => by cases W.after.symm.trans h1; exact h2, fun h => ⟨w, W.after, h⟩⟩
  have oz : ∀ {s g v}, On S.real.sample a (pc S i (.sweep a c d)).first s g v ↔ (z.frame.sideList s)[g]? = some v := ⟨fun ⟨y, h1, h2⟩ => by cases W.before.symm.trans h1; exact h2, fun h => ⟨z, W.before, h⟩⟩
  have ow : ∀ {s g v}, On S.real.sample a (pc S i (.sweep a c d)).last s g v ↔ (w.frame.sideList s)[g]? = some v := ⟨fun ⟨y, h1, h2⟩ => by cases W.after.symm.trans h1; exact h2, fun h => ⟨w, W.after, h⟩⟩
  have aw : ∀ {v}, IsA S.real.sample a (pc S i (.sweep a c d)).last v ↔ w.frame.active = v := ⟨fun ⟨y, h1, h2⟩ => by cases W.after.symm.trans h1; exact h2, fun h => ⟨w, W.after, h⟩⟩
  have lw : ∀ s, P965.sideLen S.real.sample a (pc S i (.sweep a c d)).last s = (w.frame.sideList s).length := sideLen_eq W.after
  -- the two sides
  have take : ∀ s, (w.frame.sideList s).take (P965.low S.real.sample a (pc S i (.sweep a c d)).first (pc S i (.sweep a c d)).last s) = (z.frame.sideList s).take (P965.low S.real.sample a (pc S i (.sweep a c d)).first (pc S i (.sweep a c d)).last s) := fun s => by
    refine List.ext_getElem? fun g => ?_
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hg
    · refine Option.ext fun v => ⟨fun h => oz.1 (((ow.2 h).old A W.lt.le ex1).2 hg), fun h => ow.1 ((oz.2 h).new A W.lt.le ex2 hg)⟩
    · rfl
  have new : ∀ s, ∀ v ∈ (w.frame.sideList s).drop (P965.low S.real.sample a (pc S i (.sweep a c d)).first (pc S i (.sweep a c d)).last s), v ∉ line z.frame := fun s v hv h => by
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hv
    rw [List.getElem?_drop] at hg
    have := (((ow.2 hg).old A W.lt.le ex1).1).1 (bz.2 h)
    omega
  have use : ∀ s, ∀ v ∈ (z.frame.sideList s).drop (P965.low S.real.sample a (pc S i (.sweep a c d)).first (pc S i (.sweep a c d)).last s), v ∈ line w.frame → v = w.frame.active := fun s v hv h => by
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hv
    rw [List.getElem?_drop] at hg
    rcases (((oz.2 hg).later A W.lt ex2).1).1 (bw.2 h) with h1 | h1
    · omega
    · exact (aw.1 h1).symm
  have hT : w.frame.target = z.frame.target := by
    obtain ⟨y, h1, h2⟩ := (isT_iff A ex1 ex2).1 ⟨z, W.before, rfl⟩
    cases W.after.symm.trans h1; exact h2
  have hzn : (line z.frame).Nodup := List.nodup_reverse.2 hz.2.1
  have hwn : (line w.frame).Nodup := List.nodup_reverse.2 hw.2.1
  obtain ⟨X, U, N, Y, e1, e2, hY, hU, dU, dN⟩ := split (z := z.frame) (w := w.frame) (take .left) (take .right) hT (new .left) (new .right) (use .left) (use .right)
    (fun h => (IsA.gone A W.lt ⟨z, W.before, rfl⟩) (bw.2 h)) hzn (fun h => by
      obtain ⟨s, h1⟩ := (aw.2 rfl).old A W.lt (bz.2 h)
      obtain ⟨h2, h3⟩ := (h1.later A W.lt ex2).2 (aw.2 rfl)
      rw [← h3, oz] at h1
      rw [lw] at h3
      cases s
      · exact .inl ⟨h3.symm, h1⟩
      · exact .inr ⟨h3.symm, h1⟩)
  obtain ⟨q1, hq1⟩ := hz.2.2
  obtain ⟨q2, hq2⟩ := hw.2.2
  have hf : front S E = z.disk.boundary := by
    unfold front; rw [H.piece, Option.bind_some, request_eq]
    have : (pc S i (.sweep a c d)).before = some z := W.before
    simp only [this, Option.map_some, Option.getD_some]
  have hb : rear S E false = w.disk.boundary := by
    unfold rear; rw [H.piece, Option.bind_some, request_eq]
    have : (pc S i (.sweep a c d)).after = some w := W.after
    simp [this]
  have perm : ∀ {X U Y : List ℕ}, (X ++ U ++ Y).Nodup → (U ++ (Y ++ X)).Nodup := fun {X U Y} h => by
    refine (List.Perm.nodup_iff ?_).1 h
    rw [List.append_assoc, ← List.append_assoc U]; exact List.perm_append_comm
  have tz : z.frame.target ∈ line z.frame := by rw [line_eq]; simp
  have tw : w.frame.target ∈ line w.frame := by rw [line_eq]; simp
  exact ⟨{
    U := U, N := N, C := Y ++ X, u := (z.frame.right.length : ℤ) - X.length, n := (w.frame.right.length : ℤ) - X.length
    zrim := fun v v' => by rw [hf, ← cyc_mid, ← e1, line, hq1, cyc_rot]
    wrim := fun v v' => by rw [hb, ← cyc_mid, ← e2, line, hq2, cyc_rot]
    znd := perm (e1 ▸ hzn)
    wnd := perm (e2 ▸ hwn)
    hU := hU
    hC := by simp [hY]
    used := fun v c => by
      rw [← part (L := w.disk.boundary) e1 (fun h => dU _ h (hT ▸ tw)) (fun v h h' => dU v h ((mw v).2 h')) (fun v h => (mw v).1 (by rw [e2]; simp only [List.mem_append]; tauto)) v c]
      simp only [H.slot_sweep, W.inp]
    made := fun v c => by
      rw [← part (L := z.disk.boundary) e2 (fun h => dN _ h (hT ▸ tz)) (fun v h h' => dN v h ((mz v).2 h')) (fun v h => (mz v).1 (by rw [e1]; simp only [List.mem_append]; tauto)) v c]
      simp only [W.out]
    disk := ⟨w.disk, state_located hF W.after, hb⟩ }⟩

/-- A new label belongs to a triangle of the sweep. -/
theorem made_place {S : Scene} (hF : S.Fit) {E : ℕ} (hE : Sweep S E) {y p : ℕ} {t : Fl S} (h : (label S t,p) ∈ port S E true y) {a : Spot} (ha : S.flag a = some t) : a.1 = E := by
  obtain ⟨n, c, d, hr⟩ := hE
  obtain ⟨i, H⟩ := num_of_request hr
  obtain ⟨z, w, W⟩ := H.swept hF
  obtain ⟨-, h1, h2⟩ := (W.out _ _ _).1 h
  have f1 := P1118.state_fit W.before
  have f2 := P1118.state_fit W.after
  obtain ⟨h3, h4⟩ := (bd_iff f2.exact f2.injective).1 (label_on W.after W.alive h1)
  have h5 : .inl t ∈ range z.disk.dart := by
    by_contra h5; exact h2 ((bd_iff f1.exact f1.injective).2 ⟨W.anti h3, h5⟩)
  obtain ⟨a', h6, h7⟩ := (H.place t).2 (H.cons_side hF (.inl ⟨_, _, _, rfl⟩) (W.cons.2 ⟨h5, h4⟩))
  exact (held_apart hF a a' t ha h7).trans h6

/-- For a sweep the rim is the output port. -/
theorem rim_port {S : Scene} {E : ℕ} (hE : Sweep S E) (y : ℕ) : P2051.rim S E y = port S E true y := by
  obtain ⟨n, c, d, hr⟩ := hE
  obtain ⟨i, H⟩ := num_of_request hr
  rw [H.rim, H.ports, request_eq]; rfl
end CriticalFK.P2279
