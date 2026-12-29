import CriticalFK.P2016Defs
import CriticalFK.P1987Plan
import CriticalFK.P1984Place
import CriticalFK.P1983Move

/-! P2016, copy for the `Scene` without `IsProper` of: P2093: `P1987.Gap6` (`Scene → Echo`): the map y which plays the blueprint of the key k' shows the cuts, jumps and slices at the places of k'. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2016.T2093
open I01 P1402 P1893 P1987
open P1302 (callers childStep stopStep entered)
open P1751 (requests)
open P1752 (pieceOf durOf outerOf sweepSet isCut)
open P1984 (jumps)
open P965 (IsCut)
open P1598 (AtJump)
open P865 (isRing)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} {k' : RawChartKey c} {B : Blueprint} {W : Views}
  {a : S12.Address}

/-- The place grows with the cut. -/
theorem place_mono (a : S12.Address) {n n' : ℕ} (h : n ≤ n') : placeOf c P m x k' a n ≤ placeOf c P m x k' a n' := by
  unfold placeOf
  refine add_le_add (Finset.sum_le_sum_of_subset fun j hj => ?_) (Finset.card_le_card fun l hl => ?_)
  · obtain ⟨h1, r, h2, h3, h4⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨h1, r, h2, h3, h4.trans h⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 h1).trans_le h), h2⟩

theorem place_zero (G : P1921.St c P m x) (a : S12.Address) : placeOf c P m x k' a 0 = 0 := by
  have e : (sweepSet c).filter (fun i => ∃ s, (requests c)[i]? = some s ∧ s.address = a ∧ (pieceOf c x P m i s).last ≤ 0) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun i hi => ?_
    rintro ⟨s, h1, -, h3⟩
    obtain ⟨s', h1', hs'⟩ := P1752.mem_sweepSet.1 hi
    rw [h1, Option.some.injEq] at h1'
    subst h1'
    have := (sweep_piece G h1 hs').1; omega
  rw [placeOf, e]; simp

/-- Requests of a jump: how y finds its step. -/
theorem desig_name {r : MosaicRequest} {i : ℕ} (hi : (requests c)[i]? = some r) (hj : r.isJump = true) : ∃ ε f, jumpName r = some (ε, f) ∧
    ∀ (z : PalmSample) (Q : ℝ) (n : MosaicMarks), designatedStep z Q (requests c) n r.address i =
      (jumps ((mosaicTrace z r.address).map (·.step)) f (ε * Q))[n.2[i]?.getD 0]? := by
  cases r <;> simp only [MosaicRequest.isJump, reduceCtorEq] at hj <;>
    exact ⟨_, _, rfl, fun z Q n => by simp only [designatedStep, hi, MosaicRequest.address, ite_true, P1984.indices_jumps]⟩

section
variable (S : Scene c P m x P' k' m' B W y)
include S

theorem st : P1921.St c P m x := P1921.st_of (S.chart.whole S.code)

/-- The steps of y are those of the blueprint. -/
theorem steps (ha : a ∈ callers c) : (B.sheet a).steps.length ≤ (mosaicTrace y a).length ∧
    ∀ t < (B.sheet a).steps.length, ((mosaicTrace y a).map (·.step))[t]? = ((B.sheet a).steps.map Prod.fst)[t]? := by
  obtain ⟨d, hd, -, -, -, hc, -⟩ := S.plays.2 a ha
  have h3 := congrArg P1302.CallerCode.steps hc
  dsimp only [P1302.codeOf] at h3
  rw [← P1921.trace_eq hd] at h3
  have hlen : (B.sheet a).steps.length ≤ (mosaicTrace y a).length := by
    have := congrArg List.length h3
    rw [List.length_map, List.length_zipIdx, List.length_take] at this
    omega
  refine ⟨hlen, fun t ht => ?_⟩
  have h4 := congrArg (·[t]?) h3
  simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_take, ite_eq_left ht] at h4
  rw [List.getElem?_map, List.getElem?_map, ← h4]
  cases (mosaicTrace y a)[t]? <;> simp

/-- **The jumps.** -/
theorem jump {i l : ℕ} (h : designatedStep x P (requests c) m a i = some l) :
    designatedStep y P' (requests c) m' a i = some (placeOf c P m x k' a l) := by
  have G := st S
  obtain ⟨r, -, -, hi, hj, rfl, hl, -⟩ := P1921.desig_piece G h
  obtain ⟨-, -, -, h4, h5, ha⟩ := G.jump_data hi hj
  obtain ⟨ε, f, h1, h2⟩ := desig_name hi hj
  obtain ⟨l', h3, h6⟩ := S.ranked i r ε f hi h1
  rw [h, Option.some.injEq] at h3
  subst h3
  rw [h2, S.marked.rank]
  rw [P1984.big_jumps] at h6
  obtain ⟨s1, s2⟩ := steps S ha
  refine P1984.jumps_prefix (N := (B.sheet r.address).steps.length) (fun t ht => ?_) ?_ h6
  · have h7 : ((B.sheet r.address).steps.map Prod.fst)[t]? = some _ := List.getElem?_eq_getElem (by rw [List.length_map]; exact ht)
    exact ⟨_, _, h7, (s2 t ht).trans h7, .rfl⟩
  · rw [S.drawn.length _ ha]
    have h7 := place_jump G ⟨i, r, hi, hj, rfl, hl⟩ k'
    have h8 : l + 1 ≤ stopStep c x P m r.address := by omega
    have := place_mono (P := P) (m := m) (x := x) (k' := k') r.address h8
    omega

/-- A time of a sweep or of a stop. -/
theorem time {r : MosaicRequest} (hr : r ∈ requests c) (hn : isCut r = false) {t : MosaicTime} (ht : t ∈ r.times)
    (hv : ValidTime x P (requests c) m r.address t) :
    stp c P' m' y r.address t = placeOf c P m x k' r.address (stp c P m x r.address t) := by
  have G := st S
  cases t with
  | start => exact (place_zero G _).symm
  | stop => exact absurd rfl hv.2.1
  | beforeJump i =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hv.2.2 i (.inl rfl))
    simp only [stp, requestStep, hl, jump S hl, Option.getD_some]
  | afterJump i =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hv.2.2 i (.inr rfl))
    simp only [stp, requestStep, hl, jump S hl, Option.getD_some, Option.map_some]
    obtain ⟨r', _, _, h1, h2, h3, h4, -⟩ := P1921.desig_piece G hl
    exact (place_jump G ⟨i, r', h1, h2, h3, h4⟩ k').symm
  | mark lo hi n => exact S.marked.clock r hr hn lo hi n ht

/-- **The cuts.** -/
theorem cut {t : MosaicTime} (h : IsCut c.key.requests a t) : stp c P' m' y a t = placeOf c P m x k' a (stp c P m x a t) := by
  have G := st S
  have hv : ∀ {r}, r ∈ requests c → ∃ i, (pieceOf c x P m i r).Valid P (requests c) m := fun hr => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    exact ⟨i, G.adm.valid i _ hi⟩
  have hd : ∀ {i r}, (requests c)[i]? = some r → r.address = a → r.isJump = true → ∃ l, designatedStep x P (requests c) m a i = some l := by
    rintro i r hi rfl hj
    exact ⟨_, P1921.piece_desig G hi hj⟩
  cases h with
  | start => exact (place_zero G _).symm
  | sweep_first hr =>
    obtain ⟨i, h⟩ := hv hr
    have h := h.2.2.2
    rw [P1598.pc_request] at h
    exact time S hr rfl (by simp [MosaicRequest.times]) h.1
  | sweep_last hr =>
    obtain ⟨i, h⟩ := hv hr
    have h := h.2.2.2
    rw [P1598.pc_request] at h
    exact time S hr rfl (by simp [MosaicRequest.times]) h.2.1
  | stop hr =>
    obtain ⟨i, h⟩ := hv hr
    have h := h.2.2.2
    rw [P1598.pc_request] at h
    exact time S hr rfl (by simp [MosaicRequest.times]) h.1
  | before hi ha hj =>
    obtain ⟨l, hl⟩ := hd hi ha hj
    simp only [stp, requestStep, hl, jump S hl, Option.getD_some]
  | after hi ha hj =>
    obtain ⟨l, hl⟩ := hd hi ha hj
    simp only [stp, requestStep, hl, jump S hl, Option.getD_some, Option.map_some]
    exact (place_jump G ((jump_iff G).1 ⟨_, (List.getElem?_eq_some_iff.1 hi).1, hl⟩) k').symm

/-- The end of a piece. -/
theorem last {i : ℕ} {r : MosaicRequest} (hi : (requests c)[i]? = some r) :
    (pieceOf c y P' m' i r).last = placeOf c P m x k' r.address (pieceOf c x P m i r).last := by
  have G := st S
  have h1 := P1983.ends (w := x) (P := P) (m := m) hi fun hj => by rw [P1921.piece_desig G hi hj]; rfl
  have h2 := P1983.ends (w := y) (P := P') (m := m') hi fun hj => by rw [jump S (P1921.piece_desig G hi hj)]; rfl
  exact h2.2.trans ((cut S (P1983.cuts hi).2).trans (congrArg _ h1.2.symm))

/-- **The stops.** -/
theorem stop (ha : a ∈ callers c) : stopStep c y P' m' a = placeOf c P m x k' a (stopStep c x P m a) := by
  have G := st S
  refine le_antisymm (P1597.foldr_max_le fun k hk => ?_) ?_
  · rcases List.mem_append.1 hk with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨hp, h1⟩ := List.mem_filter.1 hp
      rw [decide_eq_true_eq] at h1
      obtain ⟨i, r, hi, rfl, hr⟩ := P1598.mem_pc hp
      rw [hr] at h1
      subst h1
      have h2 := P1302.last_le_stop (P1598.pc_mem (x := x) (P := P) (m := m) hi)
      rw [P1598.pc_request] at h2
      exact (last S hi).le.trans (place_mono _ h2)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩ := P1596.mem_entered.1 hl
      obtain ⟨d, -, h4, -⟩ := S.plays.2 b hb
      obtain ⟨l', h5, h6⟩ := S.drawn.born b hb h1 h2
      rw [h4 h1 h2, Option.some.injEq, h6] at h3
      have h7 : l' ∈ entered c x b.dropLast := P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h5⟩
      have h8 := place_jump G ((G.entered_iff ha).1 h7) k'
      have h9 : l' + 1 ≤ stopStep c x P m b.dropLast := P1597.entered_lt h7
      have := place_mono (P := P) (m := m) (x := x) (k' := k') b.dropLast h9
      omega
  · obtain ⟨j, t, hj⟩ := G.term ha
    have h1 := P1302.last_le_stop (P1598.pc_mem (x := y) (P := P') (m := m') hj)
    rw [P1598.pc_request] at h1
    rw [G.stop_terminal hj]
    exact (last S hj).symm.le.trans h1

theorem blue : palmBlue y = ∑ i ∈ midRing c, outerOf c k' i := by
  rw [← S.drawn.middle.length, ← S.plays.1, P1598.central_length]

omit S in
/-- A ring which is one slice has no other slices. -/
theorem ring_alone (G : P1921.St c P m x) {j l : ℕ} {ε : ℚ} (hj : (requests c)[j]? = some (.face a ε))
    (hl : designatedStep x P (requests c) m a j = some l) : ringAt c P m x a l = {j} ∧ cutOf c P m x k' {j} j = 0 := by
  have facts : ∀ {i r}, (requests c)[i]? = some r → isRing r = true → r.address = a → designatedStep x P (requests c) m a i = some l →
      ∃ e s runs, (mosaicTrace x a)[l]? = some e ∧ e.step = .face s runs ∧ (pieceOf c x P m i r).first = l ∧
        (pieceOf c x P m i r).last = l + 1 ∧ (pieceOf c x P m i r).outerStart < (pieceOf c x P m i r).outerStop ∧
        (pieceOf c x P m i r).outerStop ≤ runs.length := by
    rintro i r hi hr rfl hd
    have hjr : r.isJump = true := by cases r <;> first | rfl | cases hr
    have hf : (pieceOf c x P m i r).first = l := Option.some.inj ((P1921.piece_desig G hi hjr).symm.trans hd)
    obtain ⟨-, e, z, s, runs, -, h1, -, -, h2, h3, h4, h5, -⟩ := P865.ring_read hr (G.adm.valid i r hi)
    rw [hf] at h1 h2
    exact ⟨e, s, runs, h1, h3, hf, h2, h4, h5⟩
  obtain ⟨e, s, runs, a1, a2, a3, a4, a5, a6⟩ := facts hj rfl rfl hl
  obtain ⟨e', a1', -, -, -, -, -, b⟩ := P1983.jump_of hj rfl hl
  cases a1.symm.trans a1'
  obtain ⟨b1, b2⟩ : (pieceOf c x P m j (.face a ε)).outerStart = 0 ∧ (pieceOf c x P m j (.face a ε)).outerStop = runs.length := by
    rcases b with ⟨⟨_, _, h⟩, -⟩ | ⟨s', v, h, -, g, -⟩
    · rw [a2] at h; cases h
    · rw [a2] at h; cases h; exact g a ε rfl
  constructor
  · ext i
    rw [Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨-, r, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hi
      by_contra hij
      obtain ⟨e₂, s₂, runs₂, c1, c2, c3, c4, c5, c6⟩ := facts h1 h2 h3 h4
      cases a1.symm.trans c1
      rw [a2] at c2
      cases c2
      have hs := G.adm.separate j _ i _ hj h1 (Ne.symm hij)
      unfold MosaicPiece.Separate at hs
      rw [P1598.pc_request, P1598.pc_request] at hs
      have key : (pieceOf c x P m j (.face a ε)).last ≤ (pieceOf c x P m i r).first ∨ (pieceOf c x P m i r).last ≤ (pieceOf c x P m j (.face a ε)).first ∨
          ((pieceOf c x P m j (.face a ε)).outerStop ≤ (pieceOf c x P m i r).outerStart ∨
            (pieceOf c x P m i r).outerStop ≤ (pieceOf c x P m j (.face a ε)).outerStart) := by
        cases r with
        | face b δ => exact (hs h3.symm).imp_right (Or.imp_right fun h => h.2.2.2)
        | chunk b δ t u => exact (hs h3.symm).imp_right (Or.imp_right fun h => h.2.2.2)
        | _ => cases h2
      rcases key with h | h | h | h <;> omega
    · rintro rfl
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hj).1, _, hj, rfl, rfl, hl⟩
  · unfold cutOf
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, r, r', h2, h3, h4⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_singleton] at h1
    subst h1
    cases hj.symm.trans h2
    cases hj.symm.trans h3
    omega

/-- **The slices of a ring.** -/
theorem slice {j l : ℕ} {r : MosaicRequest} (hj : (requests c)[j]? = some r) (hr : isRing r = true)
    (hl : designatedStep x P (requests c) m r.address j = some l) :
    (pieceOf c y P' m' j r).outerStart = cutOf c P m x k' (ringAt c P m x r.address l) j ∧
    (pieceOf c y P' m' j r).outerStop = cutOf c P m x k' (ringAt c P m x r.address l) j + outerOf c k' j := by
  have G := st S
  have hjr : r.isJump = true := by cases r <;> first | rfl | cases hr
  obtain ⟨-, -, -, h4, h5, ha⟩ := G.jump_data hj hjr
  have hy := jump S hl
  obtain ⟨e, g1, -, -, -, -, -, g2⟩ := P1983.jump_of hj hjr hy
  obtain ⟨l', e', s, runs, runs', f, k1, -, -, k2, k3⟩ := S.drawn.ring j r hj hr
  rw [hl, Option.some.injEq] at k1
  subst k1
  have hlt := (List.getElem?_eq_some_iff.1 k2).1
  have h6 := (steps S ha).2 _ hlt
  rw [List.getElem?_map, List.getElem?_map, g1, k2] at h6
  have h6 : e.step = .face s runs' := by simpa using h6
  rcases g2 with ⟨⟨_, _, h⟩, -⟩ | ⟨s', v, h7, -, g3, g4⟩
  · rw [h6] at h; cases h
  rw [h6] at h7
  cases h7
  have hlen := k3.length
  cases r with
  | face a ε =>
    obtain ⟨q1, q2⟩ := g3 a ε rfl
    obtain ⟨q3, q4⟩ := ring_alone (k' := k') G hj hl
    simp only [MosaicRequest.address] at hlen ⊢
    rw [q3] at hlen ⊢
    rw [q4, q1, q2, hlen]
    simp
  | chunk a ε t u =>
    obtain ⟨q1, q2, -⟩ := g4 a ε t u rfl
    obtain ⟨q3, q4⟩ := S.marked.slice j a ε t u hj l hl
    rw [q1, q2, hlen]
    exact ⟨q3, q4⟩
  | _ => cases hr

theorem echo : Echo c P m x P' k' m' y where
  cut _ _ _ h := cut S h
  jump _ _ _ h := jump S h
  stop _ h := stop S h
  slice _ _ h1 h2 _ h3 := slice S h1 h2 h3
  middle j t u h := by
    have h1 := S.marked.middle j t u h
    rw [← blue S] at h1
    exact h1
  blue := blue S

end

/-- **`P1987.Gap6`.** -/
theorem Gap6_of : ReadOrder := fun _ _ _ _ _ _ _ _ _ _ _ S => echo S

end CriticalFK.P2016.T2093
#print axioms CriticalFK.P2016.T2093.Gap6_of
