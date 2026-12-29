import CriticalFK.P1972Defs

/-! P1972: steps, states and pieces of two corresponding maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P1302 (childStep entered callers)

variable {x y : PalmSample}

/-- Corresponding states. -/
structure StR (W : Across x.2.1 y.2.1) (z : PeelState (Mp x)) (w : PeelState (Mp y)) : Prop where
  rel : StateRel W z w
  blue : w.disk.blue = z.disk.blue
  loc : Located z.disk
  loc' : Located w.disk
  inj : Function.Injective z.disk.dart
  inj' : Function.Injective w.disk.dart

/-- Corresponding steps. -/
structure EvR (W : Across x.2.1 y.2.1) (e : PeelEvent (Mp x)) (f : PeelEvent (Mp y)) : Prop where
  step : f.step = e.step
  child : DiskRel W.rel e.child f.child
  blue : f.child.blue = e.child.blue
  loc : Located e.child
  loc' : Located f.child
  after : StR W e.after f.after

/-- A caller with a boundary in both maps. -/
def Here (W : Across x.2.1 y.2.1) (a : S12.Address) : Prop :=
  ∃ d e, mosaicCaller x a = some d ∧ mosaicCaller y a = some e ∧ Pal W d e ∧ 0 < d.disk.filling.1

section one
variable {W : Across x.2.1 y.2.1} {d : Cl x} {e : Cl y}

theorem Pal.trace (h : Pal W d e) : List.Forall₂ (EvR W) (callerTrace x.2.1 d) (callerTrace y.2.1 e) := by
  have after_inj : ∀ {z : PalmSample} {c : Cl z} {a}, a ∈ callerTrace z.2.1 c →
      Function.Injective a.after.disk.dart := by
    intro z c a ha
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
    unfold callerTrace at hj
    cases ht : c.target z.2.1 with
    | none => simp [ht] at hj
    | some t =>
      rw [ht] at hj
      obtain ⟨w, -, hw⟩ := P874.peelTrace_state _ _ _ hj
      exact hw.2.1.1
  refine (forall₂_members (h.rel.trace h.valid h.valid' h.loc h.loc')).imp ?_
  rintro a b ⟨ha, hb, h1, h2, h3, h4, h5⟩
  have l1 := caller_trace_located h.loc ha
  have l2 := caller_trace_located h.loc' hb
  exact ⟨h1.symm, h2, by simpa using h4, l1.1, l2.1, ⟨h3, by simpa using h5, l1.2, l2.2, after_inj ha, after_inj hb⟩⟩

theorem Pal.start (h : Pal W d e) (hp : 0 < d.disk.filling.1) : StR W (P874.start x d) (P874.start y e) := by
  refine ⟨⟨h.rel.disks, ?_⟩, h.rel.blue.trans (Bool.false_xor _), h.loc, h.loc', h.valid.1, h.valid'.1⟩
  unfold P874.start
  dsimp only
  rw [h.rel.target h.valid h.valid', h.rel.active h.valid hp, h.rel.disks.boundary W.number, h.rel.source, Option.getD_map,
    idxOf_map_perm, frameAt_map (by rw [boundary_length]; exact hp)]
end one

variable (T : Twin x y)
include T

theorem Twin.trace (a : S12.Address) : List.Forall₂ (EvR T.W) (mosaicTrace x a) (mosaicTrace y a) := by
  have h := T.code a
  unfold mosaicTrace
  generalize mosaicCaller x a = o at h ⊢
  generalize mosaicCaller y a = o' at h ⊢
  cases h with
  | none => exact .nil
  | some h => exact h.trace

theorem Twin.steps (a : S12.Address) (i : ℕ) : ((mosaicTrace y a)[i]?).map (·.step) = ((mosaicTrace x a)[i]?).map (·.step) := by
  have h := forall₂_get (T.trace a) i
  generalize (mosaicTrace x a)[i]? = o at h ⊢
  generalize (mosaicTrace y a)[i]? = o' at h ⊢
  cases h with
  | none => rfl
  | some h => exact congrArg some h.step

theorem Twin.state {a : S12.Address} (h : Here T.W a) (l : ℕ) : Option.Rel (StR T.W) (mosaicState x a l) (mosaicState y a l) := by
  obtain ⟨d, e, hd, he, hp, h0⟩ := h
  rw [P874.requestState_eq hd, P874.requestState_eq he]
  unfold P874.stateAt
  split_ifs with hl
  · exact .some (hp.start h0)
  · have h := forall₂_get (T.trace a) (l - 1)
    generalize (mosaicTrace x a)[l-1]? = o at h ⊢
    generalize (mosaicTrace y a)[l-1]? = o' at h ⊢
    cases h with
    | none => exact .none
    | some h => exact .some h.after

theorem Twin.jumps (a : S12.Address) (P : ℝ) (κ : ℚ) (f : Bool) : mosaicJumpIndices y a P κ f = mosaicJumpIndices x a P κ f := by
  unfold mosaicJumpIndices
  simp only [T.steps, (T.trace a).length_eq.symm]

theorem Twin.child_step (b : S12.Address) : childStep y b = childStep x b := by
  unfold childStep
  simp only [T.jumps, T.blue]

theorem Twin.entered (c : FiniteChartCode) (a : S12.Address) : entered c y a = entered c x a := by
  unfold P1302.entered
  simp only [T.child_step]

theorem Twin.designated (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (i : ℕ) :
    designatedStep y P q m a i = designatedStep x P q m a i := by
  unfold designatedStep
  simp only [T.jumps]

theorem Twin.time (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (t : MosaicTime) :
    requestStep y P q m a t = requestStep x P q m a t := by
  cases t with
  | stop => exact (T.trace a).length_eq.symm
  | beforeJump i => simp only [requestStep, T.designated]
  | afterJump i => simp only [requestStep, T.designated]
  | _ => rfl

theorem Twin.valid_time {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {a : S12.Address} {t : MosaicTime} :
    ValidTime y P q m a t ↔ ValidTime x P q m a t := by
  unfold ValidTime
  simp only [T.designated]

/-- One step in both maps. -/
theorem Twin.move {a : S12.Address} (h : Here T.W a) {l : ℕ} {e} (he : (mosaicTrace x a)[l]? = some e) :
    ∃ z w f, mosaicState x a l = some z ∧ mosaicState y a l = some w ∧ (mosaicTrace y a)[l]? = some f ∧ StR T.W z w ∧
      IsPeelEvent x.2.1 z e ∧ IsPeelEvent y.2.1 w f ∧ EvR T.W e f := by
  have h1 := forall₂_get (T.trace a) l
  rw [he] at h1
  cases hf : (mosaicTrace y a)[l]? with
  | none => rw [hf] at h1; cases h1
  | some f =>
    rw [hf] at h1
    have h2 := T.state h l
    obtain ⟨d, e', hd, he', -, -⟩ := h
    obtain ⟨z, hz, hv⟩ := P874.request_event hd he
    obtain ⟨w, hw, hv'⟩ := P874.request_event he' hf
    rw [hz, hw] at h2
    cases h1 with
    | some h1 =>
    cases h2 with
    | some h2 => exact ⟨z, w, f, hz, hw, rfl, h2, hv, hv', h1⟩

/-- Corresponding pieces. -/
structure PcR (W : Across x.2.1 y.2.1) (p : MosaicPiece x) (p' : MosaicPiece y) : Prop where
  request : p'.request = p.request
  first : p'.first = p.first
  last : p'.last = p.last
  start : p'.outerStart = p.outerStart
  stop : p'.outerStop = p.outerStop
  before : Option.Rel (StR W) p.before p'.before
  after : Option.Rel (StR W) p.after p'.after
  events : List.Forall₂ (EvR W) p.events p'.events
  move : ∀ (i : ℕ) (e), p.events[i]? = some e → ∃ z w f, p.eventBefore i = some z ∧ p'.eventBefore i = some w ∧
    p'.events[i]? = some f ∧ StR W z w ∧ IsPeelEvent x.2.1 z e ∧ IsPeelEvent y.2.1 w f ∧ EvR W e f

theorem Twin.quiet {p : MosaicPiece x} {p' : MosaicPiece y} (h1 : p'.request = p.request) (h2 : p'.first = p.first)
    (h3 : p'.last = p.last) (h4 : p'.outerStart = p.outerStart) (h5 : p'.outerStop = p.outerStop)
    (h6 : Option.Rel (StR T.W) p.before p'.before) (h7 : Option.Rel (StR T.W) p.after p'.after) (h8 : p.events = [])
    (h9 : p'.events = []) : PcR T.W p p' :=
  ⟨h1, h2, h3, h4, h5, h6, h7, by rw [h8, h9]; exact .nil, fun i e h => by rw [h8] at h; simp at h⟩

omit T in
theorem forall₂_part {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (i j : ℕ) :
    List.Forall₂ R ((l.drop i).take j) ((l'.drop i).take j) :=
  List.forall₂_take j (List.forall₂_drop i h)

theorem Twin.jump (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) (hr : r.isJump = true)
    (h : Here T.W r.address) : PcR T.W (readMosaicPiece x P q m i r) (readMosaicPiece y P q m i r) := by
  have key : ∀ κ f k, (mosaicJump x r.address P κ f k = none ∧ mosaicJump y r.address P κ f k = none) ∨
      ∃ j e e', mosaicJump x r.address P κ f k = some (j, e) ∧ mosaicJump y r.address P κ f k = some (j, e') ∧
        (mosaicTrace x r.address)[j]? = some e ∧ (mosaicTrace y r.address)[j]? = some e' := by
    intro κ f k
    unfold mosaicJump
    rw [T.jumps]
    cases (mosaicJumpIndices x r.address P κ f)[k]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some j =>
      have h1 := forall₂_get (T.trace r.address) j
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases h2 : (mosaicTrace x r.address)[j]? with
      | none =>
        cases h3 : (mosaicTrace y r.address)[j]? with
        | none => exact .inl ⟨rfl, rfl⟩
        | some f => rw [h2, h3] at h1; cases h1
      | some e =>
        cases h3 : (mosaicTrace y r.address)[j]? with
        | none => rw [h2, h3] at h1; cases h1
        | some f => exact .inr ⟨j, e, f, rfl, rfl, h2, h3⟩
  have fin : ∀ (j : ℕ) (e e'), (mosaicTrace x r.address)[j]? = some e → (mosaicTrace y r.address)[j]? = some e' →
      ∀ (p : MosaicPiece x) (p' : MosaicPiece y), p = ⟨r, j, j+1, mosaicState x r.address j, some e.after, [e], p.outerStart, p.outerStop⟩ →
        p' = ⟨r, j, j+1, mosaicState y r.address j, some e'.after, [e'], p.outerStart, p.outerStop⟩ → PcR T.W p p' := by
    intro j e e' h1 h2 p p' hp hp'
    obtain ⟨z, w, f, a1, a2, a3, a4, a5, a6, a7⟩ := T.move h h1
    obtain rfl := Option.some.inj (h2.symm.trans a3)
    rw [hp, hp']
    refine ⟨rfl, rfl, rfl, rfl, rfl, T.state h j, .some a7.after, .cons a7 .nil, fun i e'' hi => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      exact ⟨z, w, _, a1, a2, rfl, a4, a5, a6, a7⟩
    | succ i => simp at hi
  have hs : ∀ {j : ℕ} {e e'}, (mosaicTrace x r.address)[j]? = some e → (mosaicTrace y r.address)[j]? = some e' → e'.step = e.step := by
    intro j e e' h1 h2
    have := T.steps r.address j
    rw [h1, h2] at this
    exact Option.some.inj this
  cases r with
  | bridge a κ =>
    rcases key κ false (m.2[i]?.getD 0) with ⟨h1, h2⟩ | ⟨j, e, e', h1, h2, h3, h4⟩ <;> dsimp only [MosaicRequest.address] at h1 h2 <;>
      simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
    · exact T.quiet rfl rfl rfl rfl rfl .none .none rfl rfl
    · exact fin j e e' h3 h4 _ _ rfl (by simp only [hs h3 h4]; rfl)
  | face a κ =>
    rcases key κ true (m.2[i]?.getD 0) with ⟨h1, h2⟩ | ⟨j, e, e', h1, h2, h3, h4⟩ <;> dsimp only [MosaicRequest.address] at h1 h2 <;>
      simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
    · exact T.quiet rfl rfl rfl rfl rfl .none .none rfl rfl
    · exact fin j e e' h3 h4 _ _ rfl (by simp only [hs h3 h4]; rfl)
  | chunk a κ t u =>
    rcases key κ true (m.2[i]?.getD 0) with ⟨h1, h2⟩ | ⟨j, e, e', h1, h2, h3, h4⟩ <;> dsimp only [MosaicRequest.address] at h1 h2 <;>
      simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
    · exact T.quiet rfl rfl rfl rfl rfl .none .none rfl rfl
    · exact fin j e e' h3 h4 _ _ rfl (by simp only [hs h3 h4]; rfl)
  | _ => cases hr

theorem Twin.piece (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) (h : Here T.W r.address) :
    PcR T.W (readMosaicPiece x P q m i r) (readMosaicPiece y P q m i r) := by
  by_cases hr : r.isJump = true
  · exact T.jump P q m i r hr h
  cases r with
  | fresh a => exact T.quiet rfl rfl rfl rfl rfl (T.state h 0) (T.state h 0) rfl rfl
  | central t u =>
    refine T.quiet rfl rfl rfl ?_ ?_ (T.state h 0) (T.state h 0) rfl rfl
    · simp only [readMosaicPiece, T.blue]
    · simp only [readMosaicPiece, T.blue]
  | terminal a t =>
    refine T.quiet rfl (T.time ..) (T.time ..) rfl rfl ?_ ?_ rfl rfl
    · change Option.Rel _ (mosaicState x a (requestStep x P q m a t)) (mosaicState y a (requestStep y P q m a t))
      rw [T.time]; exact T.state h _
    · change Option.Rel _ (mosaicState x a (requestStep x P q m a t)) (mosaicState y a (requestStep y P q m a t))
      rw [T.time]; exact T.state h _
  | sweep a t u =>
    have e1 : readMosaicPiece y P q m i (.sweep a t u) = ⟨.sweep a t u, requestStep x P q m a t, requestStep x P q m a u,
        mosaicState y a (requestStep x P q m a t), mosaicState y a (requestStep x P q m a u),
        ((mosaicTrace y a).drop (requestStep x P q m a t)).take (requestStep x P q m a u - requestStep x P q m a t), 0, 0⟩ := by
      simp only [readMosaicPiece, MosaicRequest.address, T.time]
    rw [e1]
    refine ⟨rfl, rfl, rfl, rfl, rfl, T.state h _, T.state h _, forall₂_part (T.trace a) _ _, fun j e hj => ?_⟩
    change (((mosaicTrace x a).drop (requestStep x P q m a t)).take (requestStep x P q m a u - requestStep x P q m a t))[j]? = some e at hj
    rw [List.getElem?_take] at hj
    split_ifs at hj with hl
    rw [List.getElem?_drop] at hj
    obtain ⟨z, w, f, a1, a2, a3, a4⟩ := T.move h hj
    obtain ⟨d, d', hd, hd', -⟩ := h
    have pre : ∀ {v : PalmSample} {c} (_ : mosaicCaller v a = some c) {z}, mosaicState v a (requestStep x P q m a t + j) = some z →
        MosaicPiece.eventBefore (x := v) ⟨.sweep a t u, requestStep x P q m a t, requestStep x P q m a u,
          mosaicState v a (requestStep x P q m a t), mosaicState v a (requestStep x P q m a u),
          ((mosaicTrace v a).drop (requestStep x P q m a t)).take (requestStep x P q m a u - requestStep x P q m a t), 0, 0⟩ j = some z := by
      intro v c hc z hz
      unfold MosaicPiece.eventBefore
      split_ifs with h0
      · subst h0; exact hz
      · rw [P874.requestState_eq hc, P874.stateAt, ite_eq_right (by omega)] at hz
        rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
          show requestStep x P q m a t + (j - 1) = requestStep x P q m a t + j - 1 by omega]
        exact hz
    refine ⟨z, w, f, pre hd a1, pre hd' a2, ?_, a4⟩
    dsimp only
    rw [List.getElem?_take, ite_eq_left hl, List.getElem?_drop]
    exact a3
  | _ => exact absurd rfl hr

end CriticalFK.P1972
