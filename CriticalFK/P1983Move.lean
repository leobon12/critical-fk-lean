import CriticalFK.P1983Read
import CriticalFK.P1337Mark

/-! P1983: the clauses of a good chart which read the order of the cuts go over from x to y. First part: ends of the pieces, births,
children, `Valid`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1983
open I01 S03 P873 P865
open P1302 (callers childStep readsTarget entered)
open P1751 (requests)
open P1752 (isCut)
open P965 (IsCut)
open P1598 (rq pc pc_request pc_mem mem_pc)
open P1893 (Draft Parallel stp)

theorem addr_mem {c : FiniteChartCode} {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) : r.address ∈ callers c :=
  P1597.mem_callers.2 ⟨r, List.mem_of_getElem? hi, .refl⟩

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

/-- The code of a chart has its key. -/
theorem code_key (D : Draft c P m x) : (P1893.codeAt c P m x).key = c.key := by
  have h : c.key.marks = chartMarkKeys x c.key.requests := D.2.1
  change chartKey x c.key.requests = c.key
  unfold chartKey
  rw [← h]

/-- The chart x is a chart of its own code, so the lemmas of P1921 hold. -/
theorem st (D : Draft c P m x) : P1921.St (P1893.codeAt c P m x) P m x :=
  ⟨⟨D.1, rfl⟩, D.2.2.1.1.2.1, D.2.2.1.1.2.2.1, D.2.2.1.2.1⟩

theorem adm (D : Draft c P m x) : Adm x P (rq c) m := adm_of D.1

theorem jump_x (D : Draft c P m x) {i r} (hi : (rq c)[i]? = some r) (hr : r.isJump = true) :
    designatedStep x P (rq c) m r.address i = some (pc c x P m i r).first := by
  have := (jump_step hi hr ((adm D).valid i r hi)).1
  rwa [firstAt_eq hi] at this

theorem ends_x (D : Draft c P m x) {i r} (hi : (rq c)[i]? = some r) :
    (pc c x P m i r).first = stp c P m x r.address (beg i r) ∧ (pc c x P m i r).last = stp c P m x r.address (en i r) :=
  ends hi fun hr => by rw [jump_x D hi hr]; rfl

theorem caller_x (D : Draft c P m x) {a} (ha : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := (st D).caller ha

theorem nil_mem (D : Draft c P m x) : [] ∈ callers c := by
  obtain ⟨d, hd⟩ := caller_x D D.2.2.1.2.2.2
  obtain ⟨pair, hp⟩ := cut_of hd
  obtain ⟨k, -⟩ := (central_panel hp).2.2.1 0 D.2.2.2.2.1
  obtain ⟨j, hj, -⟩ := central_full (adm D) hp k
  obtain ⟨t, u, hj⟩ := mem_centrals.1 hj
  exact addr_mem hj

/-! ### y -/

section
variable (H : Parallel c P m x P' m' y)
include H

theorem live_y {a} (ha : a ∈ callers c) : Live y a := by
  have h := H.caller a ha
  unfold P965.rimLen at h
  cases hd : mosaicCaller y a with
  | none => simp [hd] at h
  | some d => exact ⟨d, hd, by rw [← P656.boundary_length]; simpa [hd] using h⟩

theorem jump_y {i r} (hi : (rq c)[i]? = some r) (hr : r.isJump = true) :
    designatedStep y P' (rq c) m' r.address i = some (pc c y P' m' i r).first := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (H.desig i r hi hr)
  obtain ⟨e, -, h, -⟩ := jump_of hi hr hl
  exact hl.trans (congrArg some h.symm)

theorem ends_y {i r} (hi : (rq c)[i]? = some r) :
    (pc c y P' m' i r).first = stp c P' m' y r.address (beg i r) ∧ (pc c y P' m' i r).last = stp c P' m' y r.address (en i r) :=
  ends hi fun hr => by rw [jump_y H hi hr]; rfl

theorem state_y {a} (ha : a ∈ callers c) {l : ℕ} (hl : l ≤ (mosaicTrace y a).length) : (mosaicState y a l).isSome = true := by
  obtain ⟨d, hd, -⟩ := live_y H ha
  exact state_some hd hl

theorem cut_le {a} (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) :
    stp c P' m' y a t ≤ stp c P' m' y a u ↔ stp c P m x a t ≤ stp c P m x a u := by
  rw [← not_lt, ← not_lt, H.kind.order a ha u t hu ht]

theorem cut_eq {a} (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) :
    stp c P' m' y a t = stp c P' m' y a u ↔ stp c P m x a t = stp c P m x a u := by
  rw [le_antisymm_iff, le_antisymm_iff, cut_le H ha ht hu, cut_le H ha hu ht]

variable (D : Draft c P m x)
include D

/-- The ends of two pieces of one caller have the same order in x and in y. -/
theorem order2 {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (ha : r.address = s.address) :
    ((pc c y P' m' i r).last ≤ (pc c y P' m' j s).first ↔ (pc c x P m i r).last ≤ (pc c x P m j s).first) ∧
    ((pc c y P' m' i r).last = (pc c y P' m' j s).first ↔ (pc c x P m i r).last = (pc c x P m j s).first) ∧
    ((pc c y P' m' i r).first = (pc c y P' m' j s).first ↔ (pc c x P m i r).first = (pc c x P m j s).first) := by
  obtain ⟨c1, c2⟩ := cuts hi
  obtain ⟨c3, -⟩ := cuts hj
  rw [← ha] at c3
  rw [(ends_y H hi).1, (ends_y H hi).2, (ends_y H hj).1, (ends_x D hi).1, (ends_x D hi).2, (ends_x D hj).1, ← ha]
  exact ⟨cut_le H (addr_mem hi) c2 c3, cut_eq H (addr_mem hi) c2 c3, cut_eq H (addr_mem hi) c1 c3⟩

theorem first_pos {i r} (hi : (rq c)[i]? = some r) : 0 < (pc c y P' m' i r).first ↔ 0 < (pc c x P m i r).first := by
  rw [(ends_y H hi).1, (ends_x D hi).1]
  exact H.kind.order _ (addr_mem hi) .start _ .start (cuts hi).1

/-- A child leaves at the jump of the same request. -/
theorem kid_xy {a s} (h : child a s ∈ callers c) : ∃ i r, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧
    childStep x (child a s) = some (pc c x P m i r).first ∧ childStep y (child a s) = some (pc c y P' m' i r).first := by
  have hn := P1596.child_ne a s
  obtain ⟨d, hd⟩ := caller_x D h
  obtain ⟨l, e, h1, h2, -⟩ := P1597.childStep_child hd
  have hen : l ∈ entered (P1893.codeAt c P m x) x a := P1596.mem_entered.2 ⟨_, h, ⟨hn.1, hn.2, P1596.child_drop a s⟩, h1⟩
  have ha : a ∈ callers c := by
    obtain ⟨r, hr, hu⟩ := P1597.mem_callers.1 h
    exact P1597.mem_callers.2 ⟨r, hr, .head ⟨s, rfl⟩ hu⟩
  obtain ⟨i, r, hi, hr, rfl, hf⟩ := ((st D).entered_iff (a := a) ha).1 hen
  have hi : (rq c)[i]? = some r := hi
  have hf : (pc c x P m i r).first = l := hf
  refine ⟨i, r, hi, hr, rfl, by rw [h1, hf], ?_⟩
  have h3 := H.kind.child _ h hn.1 hn.2 i (List.getElem?_eq_some_iff.1 hi).1
  rw [P1596.child_drop] at h3
  rw [← jump_y H hi hr]
  exact h3.2 (by rw [h1, ← hf]; exact (jump_x D hi hr).symm)

/-- The disk of a designated jump is a caller. -/
theorem closed_xy {i r} (hi : (rq c)[i]? = some r) (hr : r.isJump = true) : ∃ s, child r.address s ∈ callers c ∧
    childStep x (child r.address s) = some (pc c x P m i r).first ∧ childStep y (child r.address s) = some (pc c y P' m' i r).first := by
  have h := D.2.2.1.2.1.2 _ (pc_mem hi) (by rw [pc_request]; exact hr)
  rw [pc_request] at h
  obtain ⟨b, hb, ⟨h1, h2, h3⟩, h4⟩ := P1596.mem_entered.1 h
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [h3] at hs
  subst hs
  refine ⟨s, hb, h4, ?_⟩
  have h5 := H.kind.child _ hb h1 h2 i (List.getElem?_eq_some_iff.1 hi).1
  rw [P1596.child_drop] at h5
  rw [← jump_y H hi hr]
  exact h5.2 (by rw [h4]; exact (jump_x D hi hr).symm)

/-- Two children of one caller leave at different steps. -/
theorem kids_ne {a s s'} (h : child a s ∈ callers c) (h' : child a s' ∈ callers c)
    (he : childStep y (child a s) = childStep y (child a s')) : s = s' := by
  obtain ⟨i, r, hi, -, ha, h1, h2⟩ := kid_xy H D h
  obtain ⟨i', r', hi', -, ha', h1', h2'⟩ := kid_xy H D h'
  rw [h2, h2'] at he
  have hf := (order2 H D hi hi' (ha.trans ha'.symm)).2.2.1 (Option.some.inj he)
  obtain ⟨d, hd⟩ := caller_x D h
  obtain ⟨d', hd'⟩ := caller_x D h'
  obtain ⟨l, e, g1, g2, g3⟩ := P1597.childStep_child hd
  obtain ⟨l', e', g1', g2', g3'⟩ := P1597.childStep_child hd'
  cases h1.symm.trans g1
  cases h1'.symm.trans g1'
  rw [hf] at g2
  cases g2.symm.trans g2'
  have occ : ∀ b ∈ callers c, Occurs (rq c) b := by
    intro b hb
    obtain ⟨t, ht⟩ := D.2.2.1.2.1.1 b hb
    exact ⟨_, ht, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
  exact child_inj ((adm D).unique _ _ (occ _ h) (occ _ h') d d' hd hd' (by rw [g3, g3']))

/-! ### The pieces of y are valid -/

omit D H in
theorem nonneg {t : MosaicTime} (h : t.Interior m) : 0 ≤ mosaicTime m t := by
  cases t with
  | mark lo hi k => exact h.1.trans h.2.2.1.le
  | stop => exact zero_le_one
  | _ => exact le_rfl

theorem valid_time {i : ℕ} {r : MosaicRequest} {t : MosaicTime} (hi : (rq c)[i]? = some r) (ht : t ∈ r.times) (h : ValidTime x P (rq c) m r.address t) :
    ValidTime y P' (rq c) m' r.address t := by
  refine ⟨H.window r (List.mem_of_getElem? hi) t ht, h.2.1, fun j hj => ?_⟩
  have h1 := h.2.2 j hj
  obtain ⟨s, hs, hk, ha⟩ : ∃ s, (rq c)[j]? = some s ∧ s.isJump = true ∧ s.address = r.address := by
    unfold designatedStep at h1
    dsimp only at h1
    cases hs : (rq c)[j]? with
    | none => simp [hs] at h1
    | some s =>
      refine ⟨s, rfl, ?_⟩
      rw [hs] at h1
      cases s <;> simp only [Option.isSome_none, Bool.false_eq_true] at h1 <;>
        (split_ifs at h1 with h2 <;> first | exact ⟨rfl, h2⟩ | cases h1)
  have := H.desig j s hs hk
  rwa [ha] at this

variable (U : Unit c m m') (hP : 1 < P') (hu : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1)
include U hP hu

theorem valid_y {i r} (hi : (rq c)[i]? = some r) : (pc c y P' m' i r).Valid P' (rq c) m' := by
  have hv := (adm D).valid i r hi
  have hm := List.mem_of_getElem? hi
  have ha := addr_mem hi
  obtain ⟨d, hd, -⟩ := live_y H ha
  have h0 := state_y H ha (Nat.zero_le _)
  have hP0 : 0 < P' := by linarith
  have hst : ∀ t, IsCut c.key.requests r.address t → (mosaicState y r.address (stp c P' m' y r.address t)).isSome = true :=
    fun t ht => state_y H ha (H.cut _ ha t ht)
  obtain ⟨c1, c2⟩ := cuts hi
  cases r with
  | fresh a =>
    obtain ⟨-, -, -, d', hd', hf, -, -, h4⟩ := hv
    refine ⟨hP0, h0, h0, d, hd, ?_, (hu _).1, (hu _).2, h4⟩
    obtain ⟨-, -, -, -, h5⟩ := P1337.birth_of (P1337.apart_of D.1 hm) hd'
    have h6 : poolBirth y a = a := (H.kind.birth a ha).trans (h5.1 hf)
    obtain ⟨E, b, h7⟩ := P1311.birth_fresh hd
    have h7 : mosaicCaller y (poolBirth y a) = _ := h7
    rw [h6] at h7
    have hd : mosaicCaller y a = some d := hd
    cases hd.symm.trans h7
    rfl
  | sweep a t u =>
    obtain ⟨-, -, -, h1, h2, h3, -⟩ := hv
    have hlt : stp c P' m' y a t < stp c P' m' y a u := (H.kind.order a ha t u c1 c2).2 h3
    refine ⟨hP0, hst t c1, hst u c2, valid_time H D hi (by simp [MosaicRequest.times]) h1, valid_time H D hi (by simp [MosaicRequest.times]) h2, hlt, ?_⟩
    have hl := H.cut a ha u c2
    change (((mosaicTrace y a).drop (stp c P' m' y a t)).take (stp c P' m' y a u - stp c P' m' y a t)).length = _
    rw [List.length_take, List.length_drop]
    exact min_eq_left (by omega)
  | terminal a t =>
    obtain ⟨-, -, -, h1, h2⟩ := hv
    refine ⟨hP0, hst t c1, hst t c1, valid_time H D hi (by simp [MosaicRequest.times]) h1, fun h => ?_⟩
    exact (first_pos H D hi).2 (h2 h)
  | central t u =>
    obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := hv
    have hr := H.ring i _ hi rfl
    exact ⟨hP0, h0, h0, H.window _ hm t (by simp [MosaicRequest.times]), H.window _ hm u (by simp [MosaicRequest.times]), h3, h4,
      nonneg (H.window _ hm t (by simp [MosaicRequest.times])), (U _ hm rfl u (by simp [MosaicRequest.times])).1, hr.1, hr.2⟩
  | bridge a ε =>
    obtain ⟨e, -, -, -, he, hb, haf, -⟩ := jump_of hi rfl (jump_y H hi rfl)
    unfold MosaicPiece.Valid at hv ⊢
    rw [request_eq] at hv ⊢
    refine ⟨hP0, ?_, by rw [haf]; rfl, hv.2.2.2.1, by rw [he]; rfl⟩
    rw [hb, (ends_y H hi).1]; exact hst _ c1
  | face a ε =>
    obtain ⟨e, -, -, -, he, hb, haf, -⟩ := jump_of hi rfl (jump_y H hi rfl)
    unfold MosaicPiece.Valid at hv ⊢
    rw [request_eq] at hv ⊢
    refine ⟨hP0, ?_, by rw [haf]; rfl, hv.2.2.2.1, by rw [he]; rfl⟩
    rw [hb, (ends_y H hi).1]; exact hst _ c1
  | chunk a ε t u =>
    obtain ⟨e, -, -, -, he, hb, haf, h7⟩ := jump_of hi rfl (jump_y H hi rfl)
    rcases h7 with ⟨-, h7⟩ | ⟨s, runs, hs, -, -, h7⟩
    · cases h7
    obtain ⟨-, -, h9⟩ := h7 a ε t u rfl
    have hr := H.ring i _ hi rfl
    have hr2 : (readMosaicPiece y P' (rq c) m' i (.chunk a ε t u)).outerStop ≤ runs.length := hr.2.trans h9.le
    unfold MosaicPiece.Valid at hv ⊢
    rw [request_eq] at hv ⊢
    obtain ⟨-, -, -, h1, -, -, h3, h4, -⟩ := hv
    refine ⟨hP0, ?_, by rw [haf]; rfl, h1, H.window _ hm t (by simp [MosaicRequest.times]), H.window _ hm u (by simp [MosaicRequest.times]), h3, h4,
      nonneg (H.window _ hm t (by simp [MosaicRequest.times])), (U _ hm rfl u (by simp [MosaicRequest.times])).1, hr.1, by rw [he]; rfl,
      e, by rw [he]; exact List.mem_singleton_self _, s, runs, hs, hr2⟩
    rw [hb, (ends_y H hi).1]; exact hst _ c1

end
end CriticalFK.P1983
