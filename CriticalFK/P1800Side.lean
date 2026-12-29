import CriticalFK.P1800Births
import CriticalFK.P1800Read
import CriticalFK.P1648Read
import CriticalFK.P1647Rim
import CriticalFK.P866Heights

/-! P1800: the side of a designated jump is read from the port signature. A bridge: the paired slot stands in the port of its side. A ring: the
first outer slice of a left ring begins with the next active slot, the one of a right ring ends with it; the next active slot is the
first label of the piece which follows in the chain. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1800
open I01 S03 S08 P872 P873 P865 P1629
open P866 (moves)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A list without repetitions with two members gives a wide row. -/
theorem wide_nodup {bs : List (List ℕ)} {a : List ℕ} (ha : a ∈ bs) (hn : a.Nodup) {y z : ℕ} (hy : y ∈ a) (hz : z ∈ a) (h : y ≠ z) : Wide (row bs a) := by
  cases a with
  | nil => cases hy
  | cons w l =>
    have hl : l ≠ [] := by rintro rfl; simp only [List.mem_singleton] at hy hz; exact h (hy.trans hz.symm)
    refine wide_in ha (y := w) (z := l.getLast hl) rfl ?_ fun e => ?_
    · rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hl]; rfl
    · exact (List.nodup_cons.1 hn).1 (e ▸ List.getLast_mem hl)

theorem jump_index {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) : i < (mosaicRequests c.key.requests).length := (List.getElem?_eq_some_iff.1 hi).1

/-! ### Bridges -/

theorem filter_fst (l : List (ℕ × ℕ)) (p : ℕ → Bool) : (l.filter fun a => p a.1).map Prod.fst = (l.map Prod.fst).filter p := by
  rw [List.filter_map]; rfl

/-- **The side of a bridge**, at one realization. -/
theorem bridge_side (hx : c.Realized x P m) {i : ℕ} {n κ} (hi : (reqs c)[i]? = some (.bridge n κ)) {e}
    (he : (mosaicTrace x n)[firstAt x P m (reqs c) i]? = some e) :
    Wide (rowAt x P c.key.requests m (i, false, 0)) ↔ e.step.side = .left := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨cn, hcn⟩ := P1118.caller_of_trace he
  obtain ⟨z, e1, h1, h2, h3, h4⟩ := jump_before hi rfl (A.valid i _ hi)
  rw [firstAt_eq hi] at he
  cases he.symm.trans h2
  obtain ⟨e2, s, k, h5, h6, -, -⟩ := bridge_kind (A.valid i _ hi)
  obtain rfl : e = e2 := by simpa using h4.symm.trans h5
  have h0 : 0 < (mosaicTrace x n).length := List.length_pos_of_mem (List.mem_of_getElem? he)
  obtain ⟨g1, g2, -, g4⟩ := P1647.bridge_eats hcn h0 h1 he h6
  have vz := (P1647.valid_state hcn h0 h1).2.1
  have hl : labels x P c.key.requests m (i, false, 0) =
      (z.frame.active :: z.frame.left.reverse).filter (· ∉ e.after.disk.boundary ++ e.child.boundary) := by
    rw [labels, P1648.port_read (x := x) (P := P) (m := m) (h := c.key.requests) hi]
    simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, request_eq]
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.bridge n κ)).before = some z from h3,
      show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.bridge n κ)).events = [e] from h4]
    simp only [List.head?_cons, PeelState.freshSides, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some, List.map_map]
    rw [show (Prod.fst ∘ fun a : ℕ × ℕ => (a.1, 0)) = Prod.fst from rfl, sideLabels]
    refine (filter_fst _ fun v => decide (v ∉ e.after.disk.boundary ++ e.child.boundary)).trans ?_
    rw [List.zipIdx_map_fst]; rfl
  have hmem : labels x P c.key.requests m (i, false, 0) ∈ allLabels x P c.key.requests m := labels_mem (port_mem (jump_index hi) false (.inl rfl))
  have hhead : (labels x P c.key.requests m (i, false, 0)).head? = some z.frame.active := by
    rw [hl, List.filter_cons_of_pos (by simpa using g1)]; rfl
  rw [h6]
  change _ ↔ s = .left
  constructor
  · intro hw
    obtain ⟨y, w, h7, h8, h9⟩ := wide_out hmem hw
    cases hhead.symm.trans h7
    rw [hl] at h8
    obtain ⟨h10, h11⟩ := List.mem_filter.1 h8
    have h10 := (List.mem_cons.1 h10).resolve_left h9
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 h10)
    exact ((g4 .left t w ht).1 (of_decide_eq_true h11)).1.symm
  · rintro rfl
    have hlt : (e.after.frame.sideList .left).length + 1 < (z.frame.sideList .left).length := by omega
    have hp := List.getElem?_eq_getElem hlt
    have hout := (g4 .left _ _ hp).2 ⟨rfl, rfl⟩
    have hne := P1647.active_side vz hp
    have hnd : (z.frame.active :: z.frame.left.reverse).Nodup :=
      List.nodup_cons.2 ⟨fun h => P669.active_notMem vz .left (List.mem_reverse.1 h), List.nodup_reverse.2 (P669.side_nodup vz .left)⟩
    refine wide_nodup hmem (hl ▸ hnd.filter _) (List.mem_of_mem_head? hhead) (hl ▸ List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_reverse.2 (List.mem_of_getElem? hp)), ?_⟩) hne.symm
    simpa using hout

/-! ### The piece after a jump -/

/-- After a designated jump the chain goes on with a sweep, or it ends in the terminal. -/
theorem next_piece {q : MosaicRequests} {n : S12.Address} {S J} (hS : Served q n S J) {k : ℕ} (hk : k ∈ J) :
    ∃ i : ℕ, (∃ u : MosaicTime, q[i]? = some (.sweep n (.afterJump k) u)) ∨ q[i]? = some (.terminal n (.afterJump k)) := by
  obtain ⟨i0, t0, h0, hch⟩ := hS
  have key : (∃ (i : ℕ) (u : MosaicTime), q[i]? = some (.sweep n (.afterJump k) u)) ∨ t0 = .afterJump k := by
    clear h0
    induction hch with
    | nil => cases hk
    | sweep _ hi ih =>
      rcases ih hk with h | rfl
      · exact .inl h
      · exact .inl ⟨_, _, hi⟩
    | jump _ _ _ _ ih =>
      rcases List.mem_cons.1 hk with rfl | hk
      · exact .inr rfl
      · rcases ih hk with h | h
        · exact .inl h
        · cases h
  rcases key with ⟨i, u, h⟩ | rfl
  · exact ⟨i, .inl ⟨u, h⟩⟩
  · exact ⟨i0, .inr h0⟩

/-- The piece after a jump begins with the active slot after the jump. -/
theorem next_head (hx : c.Realized x P m) {k i : ℕ} {r n} (hk : (reqs c)[k]? = some r) (hr : r.isJump = true) (ha : r.address = n)
    (hi : (∃ u, (reqs c)[i]? = some (.sweep n (.afterJump k) u)) ∨ (reqs c)[i]? = some (.terminal n (.afterJump k))) {e}
    (he : (mosaicTrace x n)[firstAt x P m (reqs c) k]? = some e) :
    (labels x P c.key.requests m (i, false, 0)).head? = some e.after.frame.active := by
  subst ha
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨cn, hcn⟩ := P1118.caller_of_trace he
  have hstep : requestStep x P (reqs c) m r.address (.afterJump k) = firstAt x P m (reqs c) k + 1 := by
    simp [requestStep, (jump_step hk hr (A.valid k r hk)).1]
  obtain ⟨-, -, -, -, -, hw⟩ := step_data hcn he
  rw [← hstep] at hw
  rcases hi with ⟨u, hi⟩ | hi
  · have hv := A.valid i _ hi
    obtain ⟨w, hw2⟩ := Option.isSome_iff_exists.1 hv.2.2.1
    have hlt : requestStep x P (reqs c) m r.address (.afterJump k) < requestStep x P (reqs c) m r.address u := hv.2.2.2.2.2.1
    have hw2' : mosaicState x r.address (requestStep x P (reqs c) m r.address u) = some w := hw2
    have hlen := P1374.state_length (by rw [hw2']; rfl)
    obtain ⟨e', he'⟩ : ∃ e', (mosaicTrace x r.address)[requestStep x P (reqs c) m r.address (.afterJump k)]? = some e' :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨z', hz', hpe, -, hsp, hs'⟩ := step_data hcn he'
    cases hw.symm.trans hz'
    have hact : e.after.frame.active ∈ e.after.disk.boundary := (P1647.mem_boundary hpe.1).2 (.inl rfl)
    have hout : e.after.frame.active ∉ w.disk.boundary := fun h => by
      have h1 := P866.slot_between hcn (Nat.le_succ _) hlt hw hs' hw2' hact h
      obtain ⟨d, hd, h2⟩ := boundary_dart h1
      exact hsp.slot d (.inr hd) h2
    rw [labels, P1648.port_read (x := x) (P := P) (m := m) (h := c.key.requests) hi]
    simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, request_eq]
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep r.address (.afterJump k) u)).before = some e.after from hw,
      show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep r.address (.afterJump k) u)).after = some w from hw2]
    simp only [PeelState.freshSides, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some, sideLabels, List.zipIdx_cons]
    rw [List.filter_cons_of_pos (by simpa using hout)]; rfl
  · have h1 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal r.address (.afterJump k))).last ≠ 0 := by
      change requestStep x P (reqs c) m r.address (.afterJump k) ≠ 0
      rw [hstep]; omega
    rw [labels, P1648.port_read (x := x) (P := P) (m := m) (h := c.key.requests) hi]
    simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, request_eq]
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal r.address (.afterJump k))).after = some e.after from hw]
    simp only [h1, false_and, ite_false, List.getElem?_cons_zero, Option.getD_some, List.cons_append, List.zipIdx_cons, List.map_cons, List.head?_cons]

/-! ### Rings -/

/-- The label of an outer base; the base 0 is glued to the old active slot. -/
def base (B : List ℕ) (ρ r : ℕ) : ℕ := if r = 0 then ρ else B[r - 1]?.getD 0

/-- What is known of the outer side of the first slice of a ring. -/
structure Outer (x : PalmSample) (L : List ℕ) (s : F14.Side) (N H : ℕ) (B : List ℕ) (ρ act : ℕ) : Prop where
  pos : 0 < H
  le : H ≤ N
  len : N ≤ B.length
  nodup : B.Nodup
  root : ρ ∉ B
  active : 2 ≤ N → act = B[if s = .left then 0 else N - 2]?.getD 0
  list : L = ((List.range' (if s = .left then 0 else N - H) H).map (base B ρ)).filter (· ∈ B)

theorem outer_of {P : ℝ} {h : ℕ} {m : MosaicMarks} (A : Adm x P (mosaicRequests h) m) {j : ℕ} {n κ u} (hj : (mosaicRequests h)[j]? = some (.chunk n κ .start u)) :
    ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ) (ρ : ℕ), (mosaicTrace x n)[firstAt x P m (mosaicRequests h) j]? = some e ∧ e.step = .face s runs ∧
      Outer x (labels x P h m (j, true, 0)) s runs.length ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ e.after.disk.boundary ρ e.after.frame.active := by
  have hv := A.valid j _ hj
  obtain ⟨z, e, s, runs, hjmp, hd, hs, h1, h2, ⟨ρ, h3, h4⟩, -⟩ := P1648.face_read hj rfl hv
  obtain ⟨cn, hcn⟩ := P1118.caller_of_trace hjmp.2
  have hf : requestStep x P (mosaicRequests h) m n (.beforeJump j) = firstAt x P m (mosaicRequests h) j := by
    simp [requestStep, show designatedStep x P (mosaicRequests h) m n j = _ from (jump_step hj rfl hv).1]
  obtain ⟨hz, he⟩ : mosaicState x n (requestStep x P (mosaicRequests h) m n (.beforeJump j)) = some z ∧
    (mosaicTrace x n)[requestStep x P (mosaicRequests h) m n (.beforeJump j)]? = some e := hjmp
  obtain ⟨z', hz', hpe, -⟩ := step_data hcn he
  cases hz.symm.trans hz'
  have hF := P1172.event_face hpe hs
  have hp := P656.valid_perimeter hpe.1
  simp only [S08.SideLengths.perimeter] at hp
  have h0 : ⌊(runs.length : ℝ) * (P1514.cuts m (.chunk n κ .start u)).1⌋₊ = 0 := by simp [P1514.cuts, mosaicTime]
  rw [h0] at h1
  refine ⟨e, s, runs, ρ, hf ▸ he, hs, h1, h2, ?_, P656.boundary_nodup _ hpe.2.1.1, h3, fun h => ((P1646.Gap5_of.2 x n _ z e s runs hz he hs).2.2 h), ?_⟩
  · rw [P656.boundary_length]
    have := hF.2.2.1; omega
  · simp only [h0, Nat.sub_zero] at h4
    rw [labels, h4]
    refine (filter_fst _ fun v => decide (v ∈ e.after.disk.boundary)).trans ?_
    rw [List.zipIdx_map_fst]
    congr 1
    split_ifs <;> rfl

variable {L : List ℕ} {s : F14.Side} {N H : ℕ} {B : List ℕ} {ρ act : ℕ}

theorem Outer.mem (O : Outer x L s N H B ρ act) {v : ℕ} (hv : v ∈ L) : v ∈ B ∧ ∃ r, (if s = .left then 0 else N - H) ≤ r ∧
    r < (if s = .left then 0 else N - H) + H ∧ base B ρ r = v := by
  rw [O.list] at hv
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hv
  obtain ⟨r, h3, h4⟩ := List.mem_map.1 h1
  have h3 := List.mem_range'_1.1 h3
  exact ⟨by simpa using h2, r, h3.1, h3.2, h4⟩

theorem Outer.inj (O : Outer x L s N H B ρ act) {r r' : ℕ} (h : r ≤ N) (h' : r' ≤ N) (hr : base B ρ r ∈ B) (he : base B ρ r = base B ρ r') : r = r' := by
  have hl := O.len
  have n0 : ∀ {r}, base B ρ r ∈ B → r ≠ 0 := by rintro r h rfl; exact O.root (by simpa [base] using h)
  have a := n0 hr
  have b := n0 (he ▸ hr)
  unfold base at he
  rw [ite_eq_right a, ite_eq_right b, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some,
    O.nodup.getElem_inj_iff] at he
  omega

theorem Outer.bound (O : Outer x L s N H B ρ act) : (if s = .left then 0 else N - H) + H ≤ N := by
  have := O.le
  split_ifs <;> omega

theorem Outer.nd (O : Outer x L s N H B ρ act) : L.Nodup := by
  have hb := O.bound
  rw [O.list, List.filter_map]
  refine List.Nodup.map_on (fun r hr r' hr' he => ?_) ((List.nodup_range' (step := 1)).filter _)
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
  have h1 := List.mem_range'_1.1 h1
  have h3 := List.mem_range'_1.1 (List.mem_filter.1 hr').1
  exact O.inj (by omega) (by omega) (by simpa using h2) he

/-- A long slice has two labels. -/
theorem Outer.two (O : Outer x L s N H B ρ act) (h : 4 ≤ H) : ∃ y ∈ L, ∃ z ∈ L, y ≠ z := by
  have hb := O.bound
  have hl := O.len
  have key : ∀ r, 0 < r → (if s = .left then 0 else N - H) ≤ r → r < (if s = .left then 0 else N - H) + H → base B ρ r ∈ L ∧ base B ρ r ∈ B := by
    intro r h0 h1 h2
    have h3 : base B ρ r ∈ B := by
      unfold base; rw [ite_eq_right h0.ne', List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    rw [O.list]
    exact ⟨List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_range'_1.2 ⟨h1, h2⟩), by simpa using h3⟩, h3⟩
  have k1 := key ((if s = .left then 0 else N - H) + 1) (by omega) (by omega) (by omega)
  have k2 := key ((if s = .left then 0 else N - H) + 2) (by omega) (by omega) (by omega)
  refine ⟨_, k1.1, _, k2.1, fun e => ?_⟩
  have := O.inj (by omega) (by omega) k1.2 e
  omega

/-- The first slice of a left ring begins with the active slot; the one of a right ring does not, if it has two labels. -/
theorem Outer.head (O : Outer x L s N H B ρ act) {y z : ℕ} (hy : L.head? = some y) (hz : z ∈ L) (hne : z ≠ y) : y = act ↔ s = .left := by
  have hb := O.bound
  have hl := O.len
  have hle := O.le
  have hym := List.mem_of_mem_head? hy
  -- two labels need two bases
  have h2 : 2 ≤ H := by
    obtain ⟨-, r, h1, h2, h3⟩ := O.mem hym
    obtain ⟨-, r', h1', h2', h3'⟩ := O.mem hz
    have : r ≠ r' := by rintro rfl; exact hne (h3'.symm.trans h3)
    omega
  have ha := O.active (by omega)
  cases s with
  | left =>
    simp only [iff_true]
    simp only [ite_true] at ha
    have hL := O.list
    simp only [ite_true] at hL
    obtain ⟨H', rfl⟩ : ∃ H', H = H' + 2 := ⟨H - 2, by omega⟩
    have h1 : base B ρ (0 + 1) ∈ B := by
      have h3 : base B ρ (0 + 1) = B[0]?.getD 0 := rfl
      rw [h3, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, List.filter_cons_of_neg (by simpa [base] using O.root),
      List.filter_cons_of_pos (by simpa using h1)] at hL
    rw [hL] at hy
    rw [ha, ← Option.some.inj hy]; rfl
  | right =>
    simp only [reduceCtorEq, iff_false]
    simp only [reduceCtorEq, ite_false] at ha
    intro hya
    have hL := O.list
    simp only [reduceCtorEq, ite_false] at hL
    obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
    have hact : base B ρ (N - (H' + 1) + H') = act := by
      rw [ha]; unfold base; rw [ite_eq_right (by omega)]; congr 2; omega
    rw [← List.range'_append_1 (m := H') (n := 1), List.map_append, List.filter_append] at hL
    -- the first label belongs to an earlier base
    generalize hF : ((List.range' (N - (H' + 1)) H').map (base B ρ)).filter (· ∈ B) = F at hL
    cases F with
    | nil =>
      rw [List.nil_append] at hL
      have h1 : ∀ v ∈ L, v = act := fun v hv => by
        rw [hL] at hv
        have := (List.mem_filter.1 hv).1
        simpa [hact] using this
      exact hne ((h1 z hz).trans (h1 y hym).symm)
    | cons w F =>
      rw [hL] at hy
      obtain rfl : w = y := Option.some.inj hy
      have h1 : w ∈ ((List.range' (N - (H' + 1)) H').map (base B ρ)).filter (· ∈ B) := hF ▸ List.mem_cons_self
      obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
      obtain ⟨r, h5, h6⟩ := List.mem_map.1 h3
      have h5 := List.mem_range'_1.1 h5
      have := O.inj (r := r) (r' := N - (H' + 1) + H') (by omega) (by omega) (by rw [h6]; simpa using h4) (by rw [h6, hact, hya])
      omega

/-- The first slices are wide: this is what stability gives. -/
def Large (c : FiniteChartCode) : Prop := ∀ (j : ℕ) n κ u, (reqs c)[j]? = some (.chunk n κ .start u) →
  ∀ x P m, c.Realized x P m → Wide (rowAt x P c.key.requests m (j, true, 0))

/-- **The side of a ring**, at one realization. -/
theorem ring_side (hx : c.Realized x P m) {j i : ℕ} {n κ u} (hj : (reqs c)[j]? = some (.chunk n κ .start u))
    (hw : Wide (rowAt x P c.key.requests m (j, true, 0))) (hi : i < (mosaicRequests c.key.requests).length) {e}
    (he : (mosaicTrace x n)[firstAt x P m (reqs c) j]? = some e) (hh : (labels x P c.key.requests m (i, false, 0)).head? = some e.after.frame.active) :
    SameHead (rowAt x P c.key.requests m (j, true, 0)) (rowAt x P c.key.requests m (i, false, 0)) ↔ e.step.side = .left := by
  obtain ⟨e', s, runs, ρ, h1, h2, O⟩ := outer_of (adm_of hx.1) hj
  cases he.symm.trans h1
  have m1 : labels x P c.key.requests m (j, true, 0) ∈ allLabels x P c.key.requests m := labels_mem (port_mem (jump_index hj) true (.inl rfl))
  have m2 : labels x P c.key.requests m (i, false, 0) ∈ allLabels x P c.key.requests m := labels_mem (port_mem hi false (.inl rfl))
  obtain ⟨y, z, h3, h4, h5⟩ := wide_out m1 hw
  rw [rowAt, rowAt, same_head m1 m2 h3 hh, O.head h3 h4 h5, h2]; rfl

/-- **Sides.** -/
theorem side_of (H : Normal c) (hL : Large c) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hi : (reqs c)[i]? = some r)
    (hr : r.isJump = true) : (P866.jumpEvent c x P m i).map (·.step.side) = (P866.jumpEvent c x' P' m' i).map (·.step.side) := by
  obtain ⟨-, e, h1, -, h2⟩ := jump_event hx hi hr
  obtain ⟨-, e', h1', -, h2'⟩ := jump_event hx' hi hr
  rw [h1, h1', Option.map_some, Option.map_some]
  suffices h : e.step.side = .left ↔ e'.step.side = .left by
    cases a : e.step.side <;> cases b : e'.step.side <;> simp_all
  cases r with
  | bridge n κ =>
    rw [← bridge_side hx hi h2, ← bridge_side hx' hi h2', rows_same hx hx' (port_mem (jump_index hi) false (.inl rfl))]
  | face n κ => exact absurd rfl ((H.form.plain _ (List.mem_of_getElem? hi) n).2 κ)
  | chunk n κ t u =>
    obtain ⟨S, J, hS, -, -, h3⟩ := H.form.chains n (occurs_moves hi (moves_central rfl))
    obtain ⟨C, hiC, hC, k, hk, hkJ⟩ := h3 i κ t u hi
    obtain ⟨j, hjC, u0, hj⟩ := slices_first hC (List.ne_nil_of_mem hiC)
    obtain ⟨_, _, hk'⟩ := slices_get hC k hk
    obtain ⟨i', hi'⟩ := next_piece hS hkJ
    have hlt : i' < (mosaicRequests c.key.requests).length := by rcases hi' with ⟨_, h⟩ | h <;> exact jump_index h
    have key : ∀ {x P m} {e : PeelEvent (ST1.representative x.2.1.1.1)}, c.Realized x P m → (mosaicTrace x n)[firstAt x P m (reqs c) i]? = some e →
        (SameHead (rowAt x P c.key.requests m (j, true, 0)) (rowAt x P c.key.requests m (i', false, 0)) ↔ e.step.side = .left) := by
      intro x P m e hx he
      refine ring_side hx hj (hL j n κ u0 hj x P m hx) hlt (by rw [slices_same hx.1 hC hjC hiC]; exact he) ?_
      exact next_head hx hk' rfl rfl hi' (by rw [slices_same hx.1 hC hk hiC]; exact he)
    rw [← key hx h2, ← key hx' h2', rows_same hx hx' (port_mem (jump_index hj) true (.inl rfl)), rows_same hx hx' (port_mem hlt false (.inl rfl))]
  | _ => cases hr

end CriticalFK.P1800
