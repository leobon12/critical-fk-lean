import CriticalFK.P2063Plan
import CriticalFK.P1343Ring
import CriticalFK.P2010Side

/-! P2109: the ring of one face step. Every slot of the inner disk lies in a triangle of the ring; near to it in the order of the outer bases there is a
triangle with a new slot of the survivor (`ring_pair`). Rank among the inner bases and rank among the outer ones are compared by the runs (`count_runs`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2109
open I01 S03 S08 P490 P656 P872

/-! ### Counting in the word of a ring -/

theorem ct_append (u v : List Bool) (b : Bool) (i : ℕ) : ct (u ++ v) b (u.length + i) = ct u b u.length + ct v b i := by
  unfold ct; simp [List.take_append, List.filter_append, List.take_of_length_le (show u.length ≤ u.length + i by omega)]

theorem ct_rep (a i : ℕ) (hi : i ≤ a) : ct (true :: List.replicate a false) true (i + 1) = 1 ∧ ct (true :: List.replicate a false) false (i + 1) = i := by
  unfold ct
  simp [List.take_replicate, hi]

/-- The inner base at the position `i` belongs to the run of the last outer base before it. -/
theorem count_runs (L : List ℕ) : ∀ i : ℕ, (word L)[i]? = some false → 1 ≤ ct (word L) true i ∧ ct (word L) true i ≤ L.length ∧
    (L.take (ct (word L) true i - 1)).sum ≤ ct (word L) false i ∧ ct (word L) false i < (L.take (ct (word L) true i)).sum := by
  induction L with
  | nil => intro i h; simp [word] at h
  | cons a L ih =>
    intro i h
    have e : word (a :: L) = (true :: List.replicate a false) ++ word L := by simp [word]
    rw [e] at h ⊢
    have hl : (true :: List.replicate a false).length = a + 1 := by simp
    rcases Nat.lt_or_ge i (a + 1) with h1 | h1
    · rcases i with _ | i
      · simp at h
      · have h2 := ct_rep a i (by omega)
        have h3 : ∀ b, ct ((true :: List.replicate a false) ++ word L) b (i + 1) = ct (true :: List.replicate a false) b (i + 1) := fun b => by
          unfold ct; rw [List.take_append_of_le_length (by rw [hl]; omega)]
        rw [h3, h3, h2.1, h2.2]
        simp; omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left] at h
      obtain ⟨h2, h3, h4, h5⟩ := ih i h
      have h6 := ct_append (true :: List.replicate a false) (word L)
      rw [hl] at h6
      rw [h6, h6, (ct_rep a a le_rfl).1, (ct_rep a a le_rfl).2]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h2
      rw [ht] at h3 h4 h5 ⊢
      simp only [Nat.add_sub_cancel_left] at h4 ⊢
      rw [show 1 + t = t + 1 by omega] at h5 ⊢
      refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.sum_cons]; omega
      · rw [show 1 + (t + 1) = (t + 1) + 1 by omega]
        simp only [List.take_succ_cons (i := t + 1), List.sum_cons]; omega

/-! ### One face step -/
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

/-- `u` is the flag of a ring triangle with outer base number in `[lo, hi)`. -/
def InRing (x : FiniteSample k) (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) (lo hi : ℕ)
    (u : ST1.Flag (ST4.size k)) : Prop := .inl u ∈ range z.disk.dart ∧
  ∃ i : Fin (facePanel x z e).length, lo ≤ (facePanel x z e).baseIndex i ∧ (facePanel x z e).baseIndex i < hi ∧ (facePanel x z e).flag i = some u

theorem panel_eq (hv : IsPeelEvent x z e) (hs : e.step = .face s runs) : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g ∧
    ∀ (q : Fin (runWord s runs).length) u lo hi, z.disk.dart (g (.inr (q, (runWord s runs)[q]))) = .inl u → lo ≤ P1172.baseNumber s runs q →
      P1172.baseNumber s runs q < hi → InRing x z e lo hi u := by
  obtain ⟨-, -, -, e₀, h1, h2, h3, -⟩ := P1343.event_face hv hs
  have hx : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, h1, h2, h3⟩
  refine ⟨hx.choose, hx.choose_spec, fun q u lo hi hu h4 h5 => ?_⟩
  have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length, fun i => P1172.baseNumber s runs i,
      fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i])))),
      fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map (fun b => sideNumber (z.disk.dart (hx.choose b))),
      fun i => (runWord s runs)[i]⟩ := by
    unfold facePanel; rw [hs]; exact dite_eq_left hx
  unfold InRing
  rw [hF]
  exact ⟨⟨_, hu⟩, q, h4, h5, by change crossedFlag _ = _; rw [hu]; rfl⟩

/-- The base of a ring triangle is the base of the triangle of its crossed side. -/
theorem base_side (hx : Exact z.disk) {g} (hg : FacePanelIdentification x z s runs e.child e.after.disk g) {a} {i : Fin (runWord s runs).length}
    (hb : faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i = some (.inl a))
    (hu : ¬ faceCrossed e.child.filling.2 e.after.disk.filling.2 (.inl a : FaceDart _ _ (runWord s runs).length)) :
    ∃ u, z.disk.dart (g (.inr (i, (runWord s runs)[i]))) = .inl u ∧ z.disk.dart (g (.inl a)) = .inr (triangleOf _ u) := by
  obtain ⟨⟨hf, hN, hc, -⟩, -⟩ := hg
  have cr : ∀ b, ∃ t, z.disk.dart (g (.inr (i, b))) = .inl t := fun b => (hx.2.1 _).1 ((hc _).1 trivial)
  have nx : ∀ b, z.disk.dart (g (faceNext e.child.filling.2 e.after.disk.filling.2 (runWord s runs) (.inr (i, b)))) =
      tutteNext _ (z.disk.dart (g (.inr (i, b)))) := fun b => by
    rw [hN]; exact hx.2.2 _ ((hc _).1 trivial)
  obtain ⟨u, h1⟩ := cr (runWord s runs)[i]
  obtain ⟨v, h2⟩ := cr (!(runWord s runs)[i])
  refine ⟨u, h1, ?_⟩
  have h3 := nx (runWord s runs)[i]
  rw [next_ring, ite_eq_left rfl, h1, h2] at h3
  have h4 := nx (!(runWord s runs)[i])
  rw [next_ring, ite_eq_right (by simp), hb, h2] at h4
  change z.disk.dart (g (.inl a)) = _ at h4
  have h5 : ∀ t, z.disk.dart (g (.inl a)) ≠ .inl t := fun t ht => hu ((hc _).2 ((hx.2.1 _).2 ⟨t, ht⟩))
  rw [h4] at h5 ⊢
  unfold tutteNext at h3 h5 ⊢
  dsimp only at h3 h5 ⊢
  split_ifs at h3 with h6
  split_ifs at h5 ⊢ with h7
  · exact absurd rfl (h5 _)
  · obtain rfl := Sum.inl.inj h3
    rw [P70.triangleOf_seam]

theorem number_false {i : Fin (runWord s runs).length} (h : (runWord s runs)[i] = false) :
    P1172.baseNumber s runs i = if s = .left then ct (runWord s runs) true i - 1 else runs.length - 1 - (ct (runWord s runs) true i - 1) := by
  unfold P1172.baseNumber
  have h1 := ct_succ true i
  rw [h] at h1
  rw [P1646.count_ct, h1]; simp

theorem number_true' {i : Fin (runWord s runs).length} (h : (runWord s runs)[i] = true) :
    P1172.baseNumber s runs i = if s = .left then ct (runWord s runs) true i else runs.length - 1 - ct (runWord s runs) true i := by
  unfold P1172.baseNumber
  rw [P1646.number_true i h]

/-- **An inner slot and a new slot of the survivor in neighbouring triangles.** -/
theorem ring_pair (hx : Exact z.disk) (hv : IsPeelEvent x z e) (hs : e.step = .face s runs) (hk : 3 ≤ runs.length) {l : ℕ} (hl : l < e.child.filling.1) :
    ∃ b b' u u', ∃ m S r lo : ℕ, boundaryDart e.child.filling.2 l = some b ∧ e.child.dart b = .inr (triangleOf _ u) ∧ InRing x z e lo (lo + 3) u ∧
      boundaryDart e.after.disk.filling.2 m = some b' ∧ e.after.disk.dart b' = .inr (triangleOf _ u') ∧ InRing x z e lo (lo + 3) u' ∧
      l = (e.child.filling.1 - S) % e.child.filling.1 ∧ S < e.child.filling.1 ∧ r < runs.length ∧ m + 1 = max r 2 ∧ m + 1 < runs.length ∧
      ((ord s runs).take r).sum ≤ S ∧ S < ((ord s runs).take (r + 1)).sum := by
  obtain ⟨g, hg, hR⟩ := panel_eq hv hs
  obtain ⟨hpos, hsum, hq, -⟩ := P1343.event_face hv hs
  have hp : 2 ≤ z.disk.filling.1 := by rw [valid_perimeter hv.1]; unfold SideLengths.perimeter; omega
  have H := run_RW e.child.filling.2 e.after.disk.filling.2 s hpos hsum.symm (by omega)
  have hB := bd_exists e.child.filling.2 (by omega) l
  obtain ⟨b, hb⟩ := hB
  -- the inner base
  obtain ⟨i₀, a1, a2⟩ := ct_surj (w := runWord s runs) (b := false) (c := (e.child.filling.1 - l) % e.child.filling.1) (by rw [H.inner]; exact Nat.mod_lt _ (by omega))
  have a3 : (e.child.filling.1 - (e.child.filling.1 - l) % e.child.filling.1) % e.child.filling.1 = l := by
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · simp
    · rw [Nat.mod_eq_of_lt (show e.child.filling.1 - l < _ by omega), show e.child.filling.1 - (e.child.filling.1 - l) = l by omega, Nat.mod_eq_of_lt hl]
  obtain ⟨i, b1, b2⟩ := next_base (D := e.child.filling.2) (E := e.after.disk.filling.2) (w := runWord s runs) (a := .inl (.inl b))
    ⟨i₀, by rw [ring_base_false a1, a2, a3, hb]; rfl⟩
  obtain ⟨c1, c2⟩ : (runWord s runs)[i] = false ∧ boundaryDart e.child.filling.2 ((e.child.filling.1 - ct (runWord s runs) false i) % e.child.filling.1) = some b := by
    cases hw : (runWord s runs)[i] with
    | true =>
      rcases base_cases i _ b1 with ⟨-, -, h⟩ | ⟨-, -, a, -, h⟩ | ⟨h, -⟩
      · simp at h
      · simp at h
      · rw [hw] at h; cases h
    | false =>
      refine ⟨rfl, ?_⟩
      rw [ring_base_false hw] at b1
      obtain ⟨b₁, h1, h2⟩ := Option.map_eq_some_iff.1 b1
      simp only [Function.comp_apply, Sum.inl.injEq] at h2
      rw [h1, h2]
  have c3 := ct_lt c1
  rw [H.inner] at c3
  have c4 : l = (e.child.filling.1 - ct (runWord s runs) false i) % e.child.filling.1 :=
    bd_inj _ hl (Nat.mod_lt _ (by omega)) (hb.trans c2.symm)
  obtain ⟨d1, d2, d3, d4⟩ := count_runs (ord s runs) i (by change (runWord s runs)[i.val]? = _; rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some c1)
  change 1 ≤ ct (runWord s runs) true i at d1
  change ct (runWord s runs) true i ≤ _ at d2
  change (List.take (ct (runWord s runs) true i - 1) _).sum ≤ ct (runWord s runs) false i at d3
  change ct (runWord s runs) false i < (List.take (ct (runWord s runs) true i) _).sum at d4
  have d5 : (ord s runs).length = runs.length := by unfold ord; split_ifs <;> simp
  rw [d5] at d2
  obtain ⟨u, f1, f2⟩ := base_side hx hg b1 (Slot.uncrossed ⟨l, hb⟩)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' d1
  rw [hr] at d2 d3 d4
  -- the outer base
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = max r 2 := ⟨max r 2 - 1, by omega⟩
  have hm' : m + 1 < runs.length := by omega
  obtain ⟨b', hb'⟩ := bd_exists e.after.disk.filling.2 (by omega) m
  obtain ⟨j₀, g1, g2⟩ := ct_surj (w := runWord s runs) (b := true) (c := m + 1) (by rw [run_true]; exact hm')
  obtain ⟨j, k1, k2⟩ := next_base (D := e.child.filling.2) (E := e.after.disk.filling.2) (w := runWord s runs) (a := .inl (.inr b'))
    ⟨j₀, by rw [ring_base_true g1, g2, ite_eq_right (by omega), Nat.add_sub_cancel, hb']; rfl⟩
  obtain ⟨m1, m2⟩ : (runWord s runs)[j] = true ∧ ct (runWord s runs) true j = m + 1 := by
    rcases base_cases j _ k1 with ⟨-, -, h⟩ | ⟨h, h0, a, ha, h'⟩ | ⟨-, a, -, h⟩
    · simp at h
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h'
      have h3 := ct_lt h
      rw [run_true] at h3
      have := bd_inj _ (by omega) (by omega) (ha.trans ((congrArg some h'.symm).trans hb'.symm))
      exact ⟨h, by omega⟩
    · simp at h
  obtain ⟨u', n1, n2⟩ := base_side hx hg k1 (Slot.uncrossed ⟨m, hb'⟩)
  have p1 := number_false c1
  have p2 := number_true' m1
  rw [hr, Nat.add_sub_cancel] at p1
  rw [m2] at p2
  refine ⟨b, b', u, u', m, ct (runWord s runs) false i, r, if s = .left then r else runs.length - 1 - (m + 1), hb, (hg.2.1 b).trans f2,
    hR i u _ _ f1 ?_ ?_, hb', (hg.2.2 b').trans n2, hR j u' _ _ n1 ?_ ?_, c4, c3, by omega, hm, hm', d3, d4⟩
  · rw [p1]; split_ifs <;> omega
  · rw [p1]; split_ifs <;> omega
  · rw [p2]; split_ifs <;> omega
  · rw [p2]; split_ifs <;> omega

/-- The height of the new slot `m` on the side of the step. -/
def newHeight (s : F14.Side) (runs : List ℕ) (c : SideLengths) (m : ℕ) : ℕ :=
  if s = .left then c.left + 1 - m else c.right + (m + 2) - runs.length

/-- **The occurrence of a new slot.** -/
theorem new_occ (hx : Exact z.disk) (hv : IsPeelEvent x z e) (hs : e.step = .face s runs) {m : ℕ} (hm : 1 ≤ m) (hm' : m + 1 < runs.length) {b'}
    (hb : boundaryDart e.after.disk.filling.2 m = some b') :
    (⟨s, newHeight s runs e.after.frame.lengths m⟩ : F14.Occurrence).Valid e.after.frame.lengths.left e.after.frame.lengths.right ∧
      sideNumber (e.after.disk.dart b') = P1491.occNumber e.after.frame ⟨s, newHeight s runs e.after.frame.lengths m⟩ ∧
      runs.length ≤ e.after.frame.lengths.get s + 2 := by
  have ha := P1646.active_place hx hv hs (by omega)
  obtain ⟨hz, hw, -, hst, -⟩ := hv
  rw [hs] at hst
  have hlen : runs.length ≤ e.after.frame.lengths.get s + 2 := by
    unfold lengthStep at hst
    dsimp only at hst
    split_ifs at hst with h
    rw [← Option.some.inj hst]
    cases s <;> simp [SideLengths.set, SideLengths.get] <;> omega
  have hO : (⟨s, newHeight s runs e.after.frame.lengths m⟩ : F14.Occurrence).Valid e.after.frame.lengths.left e.after.frame.lengths.right := by
    cases s
    · show newHeight .left runs e.after.frame.lengths m ≤ e.after.frame.lengths.left
      simp [newHeight]; omega
    · show newHeight .right runs e.after.frame.lengths m ≤ e.after.frame.lengths.right
      simp only [newHeight, reduceCtorEq, ite_false]; omega
  refine ⟨hO, ?_, hlen⟩
  obtain ⟨h1, h2⟩ := P2010.rim_occ e.after.frame hO
  obtain ⟨j, hj⟩ := valid_frameRim hw
  have hq := valid_perimeter hw
  have hB := boundary_length e.after.disk
  have hnd := boundary_nodup _ hw.1
  have hmq : m < e.after.disk.filling.1 := by
    rw [hq]; unfold SideLengths.perimeter; cases s <;> simp only [SideLengths.get] at hlen <;> omega
  have hi₀ : (if s = .left then 0 else runs.length - 2) < e.after.disk.boundary.length := by
    rw [hB, hq]; unfold SideLengths.perimeter; cases s <;> simp only [SideLengths.get] at hlen <;> first | omega | (simp; omega) | simp
  have hact : (frameRim e.after.frame)[0]? = some e.after.frame.active := rfl
  have hrot : e.after.disk.boundary.rotate (if s = .left then 0 else runs.length - 2) = frameRim e.after.frame := by
    rw [← hj]
    apply rotate_eq_of_first hnd (by omega)
    rw [hj, hact, ha, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hi₀, List.getElem?_eq_getElem hi₀]; rfl
  rw [← hrot, List.getElem?_rotate (by rw [hB, hq]; exact h2), hB, hq] at h1
  have h3 : (S48.occSlot e.after.frame.lengths ⟨s, newHeight s runs e.after.frame.lengths m⟩ + (if s = .left then 0 else runs.length - 2)) %
      e.after.frame.lengths.perimeter = m := by
    rw [hq] at hmq
    cases s with
    | left =>
      simp only [SideLengths.get] at hlen
      simp only [S48.occSlot, newHeight, ite_true, Nat.add_zero]
      rw [show e.after.frame.lengths.left + 1 - (e.after.frame.lengths.left + 1 - m) = m by omega, Nat.mod_eq_of_lt hmq]
    | right =>
      simp only [SideLengths.get] at hlen
      simp only [S48.occSlot, newHeight, reduceCtorEq, ite_false, Nat.mod_add_mod]
      rw [show e.after.frame.lengths.left + 2 + (e.after.frame.lengths.right + (m + 2) - runs.length) + (runs.length - 2) =
        m + e.after.frame.lengths.perimeter by unfold SideLengths.perimeter; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hmq]
  rw [h3, boundary_get_eq _ hmq hb] at h1
  exact Option.some.inj h1
end CriticalFK.P2109
