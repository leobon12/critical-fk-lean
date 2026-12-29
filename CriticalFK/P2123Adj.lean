import CriticalFK.P2123Kid
import CriticalFK.P1879Rim
import CriticalFK.P160Slots
import CriticalFK.P872Geometry

/-! P2123: the active slot of a state, if it is an old slot, stands on the old rim next to the arc of the other old slots.
At the start this is the order of the rim; a step swallows slots at one end and makes the next one active, or makes a new
slot active. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2123
open I01 S08 F14 P1192
open P1825 (Arc core)

/-- The slots of C on the old rim R are one piece B of it; the slot a is not old, or is the neighbour of B on R at the end
where C begins or ends with B. -/
def Adj (R : List ℕ) (a : ℕ) (C : List ℕ) : Prop := ∃ X B Y N M, R = X ++ B ++ Y ∧ C = N ++ B ++ M ∧
  (∀ g ∈ N, g ∉ R) ∧ (∀ g ∈ M, g ∉ R) ∧ (a ∈ R → (N = [] ∧ ∃ X', X = X' ++ [a]) ∨ (M = [] ∧ ∃ Y', Y = a :: Y'))

theorem Adj.arc {R C : List ℕ} {a : ℕ} (h : Adj R a C) : Arc R C := by
  obtain ⟨X, B, Y, N, M, h1, h2, h3, h4, -⟩ := h
  exact ⟨X, B, Y, N, M, h1, h2, h3, h4⟩

theorem adj_new {R C : List ℕ} {a : ℕ} (h : Arc R C) (ha : a ∉ R) : Adj R a C := by
  obtain ⟨X, B, Y, N, M, h1, h2, h3, h4⟩ := h
  exact ⟨X, B, Y, N, M, h1, h2, h3, h4, fun q => absurd q ha⟩

/-- Where an old slot of C stands. -/
theorem place_old {R B N M : List ℕ} {a d : ℕ} (h3 : ∀ g ∈ N, g ∉ R) (h4 : ∀ g ∈ M, g ∉ R) (hd : (N ++ B ++ M)[d]? = some a) (ha : a ∈ R) :
    N.length ≤ d ∧ B[d - N.length]? = some a := by
  by_cases h1 : d < N.length
  · rw [List.append_assoc, List.getElem?_append_left h1] at hd
    exact absurd ha (h3 _ (List.mem_of_getElem? hd))
  refine ⟨not_lt.1 h1, ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (not_lt.1 h1)] at hd
  by_cases h2 : d - N.length < B.length
  · rwa [List.getElem?_append_left h2] at hd
  · rw [List.getElem?_append_right (not_lt.1 h2)] at hd
    exact absurd ha (h4 _ (List.mem_of_getElem? hd))

theorem adj_drop {R C : List ℕ} {a d : ℕ} (h : Arc R C) (hd : C[d]? = some a) : Adj R a (C.drop (d + 1)) := by
  by_cases ha : a ∈ R
  swap
  · exact adj_new (h.drop _) ha
  obtain ⟨X, B, Y, N, M, h1, rfl, h3, h4⟩ := h
  obtain ⟨p1, p2⟩ := place_old h3 h4 hd ha
  obtain ⟨p3, p4⟩ := List.getElem?_eq_some_iff.1 p2
  have e : B = B.take (d - N.length) ++ [a] ++ B.drop (d - N.length + 1) := by
    conv_lhs => rw [← List.take_append_drop (d - N.length) B, List.drop_eq_getElem_cons p3, p4]
    simp
  refine ⟨X ++ B.take (d - N.length) ++ [a], B.drop (d - N.length + 1), Y, [], M, ?_, ?_, by simp, h4, fun _ => .inl ⟨rfl, _, rfl⟩⟩
  · rw [h1]; conv_lhs => rw [e]
    simp only [List.append_assoc]
  · rw [List.append_assoc, List.drop_append, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega : N.length ≤ d + 1),
      show d + 1 - N.length = d - N.length + 1 by omega]
    simp

theorem adj_take {R C : List ℕ} {a d : ℕ} (h : Arc R C) (hd : C[d]? = some a) : Adj R a (C.take d) := by
  by_cases ha : a ∈ R
  swap
  · exact adj_new (h.take _) ha
  obtain ⟨X, B, Y, N, M, h1, rfl, h3, h4⟩ := h
  obtain ⟨p1, p2⟩ := place_old h3 h4 hd ha
  obtain ⟨p3, p4⟩ := List.getElem?_eq_some_iff.1 p2
  have e : B = B.take (d - N.length) ++ [a] ++ B.drop (d - N.length + 1) := by
    conv_lhs => rw [← List.take_append_drop (d - N.length) B, List.drop_eq_getElem_cons p3, p4]
    simp
  refine ⟨X, B.take (d - N.length), a :: (B.drop (d - N.length + 1) ++ Y), N, [], ?_, ?_, h3, by simp, fun _ => .inr ⟨rfl, _, rfl⟩⟩
  · rw [h1]; conv_lhs => rw [e]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [List.append_assoc, List.take_append, List.take_of_length_le p1, List.take_append_of_le_length (by omega)]
    simp

/-- One slot instruction. -/
theorem adj_slot {R : List ℕ} {f f' : SlotFrame} {inst : SlotInstruction} (h : Arc R (core f))
    (hi : applySlot f inst = some f') (hn : ∀ s k xs e, inst = .face s k xs e → ∀ g ∈ xs, g ∉ R) : Adj R f'.active (core f') := by
  have hA := P1825.arc_slot h hi hn
  -- the two ends
  have L : ∀ m a, m < f.left.length → f.left[m]? = some a → Adj R a (core (f.replace .left (f.left.take m) a)) := fun m a hm ha => by
    have e : core (f.replace .left (f.left.take m) a) = (core f).drop (f.left.length - 1 - m + 1) := by
      simp only [core, SlotFrame.replace]
      rw [List.drop_append_of_le_length (by simp; omega), List.reverse_take]
      congr 2; omega
    rw [e]
    refine adj_drop h ?_
    rw [core, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), ← ha]
    congr 1; omega
  have Rr : ∀ m a, m < f.right.length → f.right[m]? = some a → Adj R a (core (f.replace .right (f.right.take m) a)) := fun m a hm ha => by
    have e : core (f.replace .right (f.right.take m) a) = (core f).take (f.left.length + (m + 1)) := by
      simp only [core, SlotFrame.replace]
      rw [List.take_append, List.take_of_length_le (l := f.left.reverse) (by simp), List.length_reverse,
        Nat.add_sub_cancel_left, List.take_succ_cons]
    rw [e]
    refine adj_take h ?_
    rw [core, List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left, List.getElem?_cons_succ, ha]
  cases inst with
  | bridge s j p =>
    change bridgeSlots f s j p = some f' at hi
    rw [P160.bridge_eq] at hi
    split_ifs at hi with h1 h2
    simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨d, -, a, ha, hi⟩ := hi
    split_ifs at hi with h3
    cases hi
    cases s with
    | left => exact L _ a (by simp only [SlotFrame.sideList] at h2 ⊢; omega) ha
    | right => exact Rr _ a (by simp only [SlotFrame.sideList] at h2 ⊢; omega) ha
  | face s k xs co =>
    change faceSlots f s k xs co = some f' at hi
    rw [P160.face_eq] at hi
    have hx := hn s k xs co rfl
    split_ifs at hi with h1 h2 h3 h4
    · simp only [Option.bind_eq_some_iff] at hi
      obtain ⟨a, ha, hi⟩ := hi
      split_ifs at hi
      cases hi
      rw [List.getLast?_eq_getElem?] at ha
      rw [List.dropLast_eq_take]
      have hlt := (List.getElem?_eq_some_iff.1 ha).1
      cases s with
      | left => exact L _ a hlt ha
      | right => exact Rr _ a hlt ha
    · simp only [Option.bind_eq_some_iff] at hi
      obtain ⟨a, ha, hi⟩ := hi
      cases hi
      refine adj_new hA ?_
      have : a ∉ R := hx a (List.mem_of_getLast? ha)
      cases s <;> exact this

section route
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {t : ℕ}

theorem adj_step {R : List ℕ} (z : PeelState (ST1.representative x.1.1)) (a) (h : P1825.Whole R z) (ha : IsPeelEvent x z a) :
    Adj R a.after.frame.active (core a.after.frame) := by
  refine adj_slot h.2 ha.2.2.1 ?_
  intro s m xs e hi g hg hR
  rcases a with ⟨step, inst, C, E⟩
  obtain ⟨hz, hZ, h1, h2, h3⟩ := ha
  dsimp only at hi
  subst hi
  cases step with
  | bridge => exact h3
  | face s' runs =>
    obtain ⟨-, -, hF, h4, -⟩ := h3
    obtain ⟨h5, h6⟩ := h4 g hg
    obtain ⟨-, -, -, e, -, -, hE, -⟩ := hF
    obtain ⟨b, -, hb⟩ := P964.boundary_slot h5
    dsimp only at hE hb
    rw [hE] at hb
    exact h6 (hb ▸ P964.slot_boundary (h.1 _ (hb ▸ hR)))

/-- The order of the rim at the birth. -/
theorem adj_start (hL : P1879.Lined (x := x) c) {a C} (h : c.disk.boundary.rotate c.sourceIndex = a :: C) :
    Adj c.originalRim a C := by
  obtain ⟨X, B, Y, N, M, h1, h2, h3, h4⟩ := hL
  rw [h] at h2
  cases N with
  | cons n N =>
    simp only [List.cons_append, List.cons.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨X, B, Y, N, M, h1, rfl, fun g hg => h3 g (List.mem_cons_of_mem _ hg), h4, fun q => absurd q (h3 _ List.mem_cons_self)⟩
  | nil =>
    cases B with
    | nil =>
      simp only [List.nil_append] at h2
      exact ⟨X, [], Y, [], C, h1, by simp, by simp, fun g hg => h4 g (h2 ▸ List.mem_cons_of_mem _ hg), fun q => absurd q (h4 _ (h2 ▸ List.mem_cons_self))⟩
    | cons b B =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨X ++ [a], B, Y, [], M, by rw [h1]; simp, by simp, by simp, h4, fun _ => .inl ⟨rfl, X, rfl⟩⟩

theorem adj_state (hc : P656.CallerValid c) (ht : c.target x = some t) (hC : P964.Clear x c) (hL : P1879.Lined (x := x) c) {l z}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) : Adj c.originalRim z.frame.active (core z.frame) := by
  rcases P1879.before_cases hz with ⟨-, rfl⟩ | ⟨n, a, -, ha, rfl⟩
  · refine adj_start hL ?_
    rw [← P1879.start_rim hc ht]; rfl
  · obtain ⟨y, hy, hya⟩ := P1825.trace_keep P1825.whole_step _ _ (P1879.start_whole hc ht hC hL) a (P1879.trace_eq hc ht ▸ List.mem_of_getElem? ha)
    exact adj_step y a hy hya

end route

/-- Every caller with a name is valid and shows its old rim in one piece. -/
theorem valid_of {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hC : P964.Clear x c) : P656.CallerValid c := by
  rcases hC.shape with ⟨-, D, b, rfl⟩ | ⟨-, h⟩
  · exact P656.fresh_valid D hC.inj b
  · exact ⟨hC.inj, fun t ht => ((hC.el t).1 ht).2, by rw [h]; omega⟩

theorem lined_mosaic {x : PalmSample} (n : S12.Address) : ∀ {c}, mosaicCaller x n = some c → P1879.Lined (x := x.2.1) c := by
  induction n using P964.name_induction with
  | h0 => intro c h; obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) h; exact P1879.lined_fresh D b
  | h1 => intro c h; obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inr rfl) h; exact P1879.lined_fresh D b
  | h2 n s ih =>
    intro c h
    obtain ⟨d, hd, e, he, rfl⟩ := P964.child_call h
    have hC := P964.clear_mosaic n hd
    cases hf : (detachedCaller x.2.1 d e).fresh with
    | true =>
      rcases P957.detached_shape x.2.1 d e with ⟨pos, h⟩ | ⟨-, h⟩
      · rw [h]; exact P1879.lined_fresh _ _
      · rw [h] at hf; cases hf
    | false =>
      cases ht : d.target x.2.1 with
      | none => simp [callerTrace, ht] at he
      | some t => exact (P1879.child_lined (valid_of hC) ht hC (ih hd) he hf).1

/-- **An active old slot stands next to the arc.** -/
theorem active_near {R L C : List ℕ} {E : Set ℕ} {lo n st a : ℕ} (hR : R.Nodup) (hA : Adj R a C) (hL : L = a :: C) (S : Strip L R E lo n st)
    (hE : ∀ u ∈ C, u ∈ E ↔ u ∈ R) (hn : 0 < n) (ha : a ∈ R) : R.idxOf a = lo ∨ R.idxOf a + 1 = lo ∨ R.idxOf a = lo + n := by
  have s1 := S.len_le
  subst hL
  by_cases h0 : st = 0
  · left; subst h0
    simpa using S.idx 0 a hn (by simp)
  obtain ⟨X, B, Y, N, M, h1, rfl, h3, h4, h5⟩ := hA
  simp only [List.length_cons, List.length_append] at s1
  -- the place of an old slot
  have pl : ∀ i u, 0 < i → (a :: (N ++ B ++ M))[i]? = some u → (u ∈ R ↔ st ≤ i ∧ i < st + n) := fun i u hi hu => by
    rw [← S.mem i u hi hu]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact (hE u (List.mem_of_getElem? (by simpa using hu))).symm
  obtain ⟨u, hu⟩ : ∃ u, (a :: (N ++ B ++ M))[st]? = some u := ⟨_, List.getElem?_eq_getElem (by simp only [List.length_cons, List.length_append]; omega)⟩
  have huR := (pl st u (by omega) hu).2 ⟨le_rfl, by omega⟩
  have hB : 0 < B.length := by
    obtain ⟨st', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨-, q⟩ := place_old h3 h4 (by simpa using hu) huR
    have := (List.getElem?_eq_some_iff.1 q).1
    omega
  rcases h5 ha with ⟨rfl, X', rfl⟩ | ⟨rfl, Y', rfl⟩
  · right; left
    have g1 : (a :: ([] ++ B ++ M))[1]? = some B[0] := by simp [List.getElem?_append_left hB]
    have hb : B[0] ∈ R := by rw [h1]; simp
    have hst : st = 1 := by have := (pl 1 _ one_pos g1).1 hb; omega
    have k1 := S.idx 0 B[0] hn (by rw [hst]; exact g1)
    have k2 : R[X'.length + 1]? = some B[0] := by
      rw [h1, List.append_assoc, List.getElem?_append_right (by simp)]
      simp [List.getElem?_append_left hB]
    have k3 : R[X'.length]? = some a := by rw [h1]; simp
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 k2
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 k3
    rw [← q1, hR.idxOf_getElem _ p1] at k1
    rw [← q2, hR.idxOf_getElem _ p2]
    omega
  · right; right
    have hlast : N.length + B.length - 1 < (N ++ B).length := by simp; omega
    have g1 : (a :: (N ++ B ++ []))[N.length + B.length]? = some B[B.length - 1] := by
      rw [show N.length + B.length = (N.length + (B.length - 1)) + 1 by omega, List.getElem?_cons_succ, List.append_nil, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem]
    have hb : B[B.length - 1] ∈ R := by rw [h1]; simp
    have hst := (pl _ _ (by omega) g1).1 hb
    simp only [List.length_nil] at s1
    have k1 := S.idx (n - 1) B[B.length - 1] (by omega) (by rw [show st + (n - 1) = N.length + B.length by omega]; exact g1)
    have k2 : R[X.length + (B.length - 1)]? = some B[B.length - 1] := by
      rw [h1, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
    have k3 : R[X.length + B.length]? = some a := by
      rw [h1, List.getElem?_append_right (by simp)]; simp
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 k2
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 k3
    rw [← q1, hR.idxOf_getElem _ p1] at k1
    rw [← q2, hR.idxOf_getElem _ p2]
    omega

end CriticalFK.P2123
#print axioms CriticalFK.P2123.adj_state
#print axioms CriticalFK.P2123.lined_mosaic
#print axioms CriticalFK.P2123.active_near
