import CriticalFK.P1619Disk
import CriticalFK.P1351

/-! P1619: the requests of a chart read corresponding pieces in both maps, if no request starts inside of D. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1619
open I01 P594 S03 P656 P1158 P1616

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

theorem rel_cases {α β : Type*} {R : α → β → Prop} {a : Option α} {b : Option β} (h : Option.Rel R a b) :
    (a = none ∧ b = none) ∨ ∃ u v, a = some u ∧ b = some v ∧ R u v := by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some h => exact .inr ⟨_, _, rfl, rfl, h⟩

theorem rel_map {α β γ δ : Type*} {R : α → β → Prop} {T : γ → δ → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) (f : α → γ) (g : β → δ) (hfg : ∀ u v, a = some u → b = some v → R u v → T (f u) (g v)) :
    Option.Rel T (a.map f) (b.map g) := by
  cases h with
  | none => exact .none
  | some h => exact .some (hfg _ _ rfl rfl h)

theorem rel_map_eq {α β γ : Type*} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) (f : α → γ) (g : β → γ) (hfg : ∀ u v, R u v → g v = f u) : b.map g = a.map f := by
  cases h with
  | none => rfl
  | some h => exact congrArg some (hfg _ _ h)

/-- Corresponding callers with corresponding routes. -/
structure Near (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (c : FC x) (c' : FC x') : Prop where
  pair : Pair D D' ρ c c'
  trace : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')

theorem near_callers (h : Outside x x' D D' ρ) {l : S12.Address} (hf : FanLift l x x' D D' ρ) {a : S12.Address}
    (h1 : ∀ e, mosaicCaller x a = some e → ¬ rg e.disk ⊆ rg D)
    (h2 : ∀ e, mosaicCaller x' a = some e → ¬ rg e.disk ⊆ rg D') :
    Option.Rel (Near D D' ρ) (mosaicCaller x a) (mosaicCaller x' a) := by
  have good : ∀ {e e'}, mosaicCaller x a = some e → mosaicCaller x' a = some e' → CallerLift D D' ρ e e' →
      Pair D D' ρ e e' := by
    intro e e' he he' hl
    have g := P1291.mosaic_good h.bit he
    have g' := P1291.mosaic_good h.bit' he'
    exact ⟨hl, g.1, g'.1, g.2, g'.2⟩
  cases he : mosaicCaller x a with
  | some e =>
    obtain ⟨e', he', hl, hr⟩ := hf.mosaic a e he (h1 e he)
    rw [he']
    exact .some ⟨good he he' hl, hr⟩
  | none =>
    cases he' : mosaicCaller x' a with
    | none => exact .none
    | some e' =>
      obtain ⟨e, he2, -⟩ := hf.mosaic' a e' he' (h2 e' he')
      rw [he] at he2; cases he2

/-- Corresponding states of a route. -/
structure StLift (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (φ : Equiv.Perm ℕ)
    (z : PeelState (ST1.representative x.2.1.1.1)) (z' : PeelState (ST1.representative x'.2.1.1.1)) : Prop where
  disk : DiskLift D D' ρ z.disk z'.disk
  lengths : z'.frame.lengths = z.frame.lengths
  active : 0 < z.disk.filling.1 → z'.frame.active = φ z.frame.active

theorem event_state (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {e e'} (h : EventLift D D' ρ e e') :
    StLift D D' ρ φ e.after e'.after := by
  refine ⟨h.after, ?_, fun _ => hφ _ _ h.frame.2.1⟩
  obtain ⟨-, -, h1, h2⟩ := h.frame
  simp only [S08.SlotFrame.lengths, h1.length_eq, h2.length_eq]

theorem start_state (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (ht : Tape x x' ρ) {c : FC x} {c' : FC x'}
    (h : Pair D D' ρ c c') : StLift D D' ρ φ (P874.start x c) (P874.start x' c') := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · refine ⟨h.lift.disk, ?_, fun hp' => absurd (show 0 < c.disk.filling.1 from hp') (by omega)⟩
    unfold P874.start
    simp only [boundary_nil hp, boundary_nil (h.lift.disk.per.trans hp), h.lift.source, List.idxOf_nil]
  · have h2 : (c'.target x'.2.1).getD c'.active = φ ((c.target x.2.1).getD c.active) := by
      rw [h.lift.target ht hφ h.valid h.valid', h.lift.active hφ h.valid hp]
      cases c.target x.2.1 <;> rfl
    have h3 : (P874.start x' c').frame = P659.frameMap φ (P874.start x c).frame := by
      unfold P874.start
      simp only
      rw [h2, lab_map hφ h.lift.disk.boundary, h.lift.source, P659.idxOf_map_perm,
        P659.frameAt_map (by rw [boundary_length]; exact hp)]
    refine ⟨h.lift.disk, ?_, fun _ => ?_⟩
    · rw [h3, P659.frameMap_lengths]
    · rw [h3]; rfl

section address
variable {a : S12.Address} (ha : Option.Rel (Near D D' ρ) (mosaicCaller x a) (mosaicCaller x' a))
include ha

theorem trace_lift : List.Forall₂ (EventLift D D' ρ) (mosaicTrace x a) (mosaicTrace x' a) := by
  unfold mosaicTrace
  rcases rel_cases ha with ⟨h1, h2⟩ | ⟨c, c', h1, h2, h⟩ <;> rw [h1, h2]
  · exact .nil
  · exact h.trace

theorem state_lift (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (ht : Tape x x' ρ) (i : ℕ) :
    Option.Rel (StLift D D' ρ φ) (mosaicState x a i) (mosaicState x' a i) := by
  have htr := trace_lift ha
  rcases rel_cases ha with ⟨h1, h2⟩ | ⟨c, c', h1, h2, h⟩
  · simp only [mosaicState, h1, h2]; exact .none
  · rw [P874.requestState_eq h1, P874.requestState_eq h2]
    unfold P874.stateAt
    split_ifs
    · exact .some (start_state hφ ht h.pair)
    · exact rel_map (P659.forall₂_get htr _) _ _ fun _ _ _ _ => event_state hφ

theorem step_eq (i : ℕ) : (((mosaicTrace x' a)[i]?).map (·.step) : Option F14.Step) = ((mosaicTrace x a)[i]?).map (·.step) :=
  rel_map_eq (P659.forall₂_get (trace_lift ha) i) _ _ fun _ _ h => h.step.symm

theorem indices_eq (P : ℝ) (q : ℚ) (f : Bool) : mosaicJumpIndices x' a P q f = mosaicJumpIndices x a P q f := by
  unfold mosaicJumpIndices
  simp only [step_eq ha, (trace_lift ha).length_eq]

theorem designated_eq (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) :
    designatedStep x' P q m a i = designatedStep x P q m a i := by
  unfold designatedStep
  simp only [indices_eq ha]

theorem request_eq (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (t : MosaicTime) :
    requestStep x' P q m a t = requestStep x P q m a t := by
  cases t <;> simp only [requestStep, designated_eq ha, (trace_lift ha).length_eq]

theorem jump_lift (P : ℝ) (q : ℚ) (f : Bool) (r : ℕ) : Option.Rel (fun u v => v.1 = u.1 ∧ EventLift D D' ρ u.2 v.2)
    (mosaicJump x a P q f r) (mosaicJump x' a P q f r) := by
  unfold mosaicJump
  rw [indices_eq ha]
  cases (mosaicJumpIndices x a P q f)[r]? with
  | none => exact .none
  | some i =>
    rcases rel_cases (P659.forall₂_get (trace_lift ha) i) with ⟨h1, h2⟩ | ⟨e, e', h1, h2, h⟩ <;>
      simp only [bind, Option.bind, h1, h2]
    · exact .none
    · exact .some ⟨rfl, h⟩

end address

structure PieceLift (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (φ : Equiv.Perm ℕ)
    (p : MosaicPiece x) (p' : MosaicPiece x') : Prop where
  request : p'.request = p.request
  first : p'.first = p.first
  last : p'.last = p.last
  before : Option.Rel (StLift D D' ρ φ) p.before p'.before
  after : Option.Rel (StLift D D' ρ φ) p.after p'.after
  events : List.Forall₂ (EventLift D D' ρ) p.events p'.events
  outerStart : p'.outerStart = p.outerStart
  outerStop : p'.outerStop = p.outerStop

theorem forall₂_drop_take {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (l r : ℕ) : List.Forall₂ R ((a.drop l).take r) ((b.drop l).take r) :=
  List.forall₂_take r (List.forall₂_drop l h)

theorem piece_lift (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (ht : Tape x x' ρ) (hP : palmBlue x' = palmBlue x)
    {q : MosaicRequest} (ha : Option.Rel (Near D D' ρ) (mosaicCaller x q.address) (mosaicCaller x' q.address))
    (P : ℝ) (qs : MosaicRequests) (m : MosaicMarks) (i : ℕ) :
    PieceLift D D' ρ φ (readMosaicPiece x P qs m i q) (readMosaicPiece x' P qs m i q) := by
  have hs := fun j => state_lift ha hφ ht j
  have jump : ∀ (ε : ℚ) (f : Bool) (r : ℕ) (g : F14.Step → ℕ × ℕ),
      PieceLift D D' ρ φ
        (match mosaicJump x q.address P ε f r with
          | none => ⟨q, 0, 0, none, none, [], 0, 0⟩
          | some (j,e) => ⟨q, j, j+1, mosaicState x q.address j, some e.after, [e], (g e.step).1, (g e.step).2⟩)
        (match mosaicJump x' q.address P ε f r with
          | none => ⟨q, 0, 0, none, none, [], 0, 0⟩
          | some (j,e) => ⟨q, j, j+1, mosaicState x' q.address j, some e.after, [e], (g e.step).1, (g e.step).2⟩) := by
    intro ε f r g
    rcases rel_cases (jump_lift ha P ε f r) with ⟨h1, h2⟩ | ⟨⟨j, e⟩, ⟨j', e'⟩, h1, h2, h3, h4⟩ <;> rw [h1, h2]
    · exact ⟨rfl, rfl, rfl, .none, .none, .nil, rfl, rfl⟩
    · obtain rfl : j' = j := h3
      exact ⟨rfl, rfl, rfl, hs _, .some (event_state hφ h4), .cons h4 .nil,
        congrArg (fun s => (g s).1) h4.step.symm, congrArg (fun s => (g s).2) h4.step.symm⟩
  cases q with
  | fresh a => exact ⟨rfl, rfl, rfl, hs 0, hs 0, .nil, rfl, rfl⟩
  | sweep a t u =>
    have e1 := request_eq ha P qs m t
    have e2 := request_eq ha P qs m u
    refine ⟨rfl, e1, e2, ?_, ?_, ?_, rfl, rfl⟩
    · change Option.Rel _ (mosaicState x a (requestStep x P qs m a t)) (mosaicState x' a (requestStep x' P qs m a t))
      rw [show requestStep x' P qs m a t = _ from e1]; exact hs _
    · change Option.Rel _ (mosaicState x a (requestStep x P qs m a u)) (mosaicState x' a (requestStep x' P qs m a u))
      rw [show requestStep x' P qs m a u = _ from e2]; exact hs _
    · change List.Forall₂ _ (((mosaicTrace x a).drop (requestStep x P qs m a t)).take (requestStep x P qs m a u - requestStep x P qs m a t))
        (((mosaicTrace x' a).drop (requestStep x' P qs m a t)).take (requestStep x' P qs m a u - requestStep x' P qs m a t))
      rw [show requestStep x' P qs m a t = _ from e1, show requestStep x' P qs m a u = _ from e2]
      exact forall₂_drop_take (trace_lift ha) _ _
  | terminal a t =>
    have e1 := request_eq ha P qs m t
    have e2 : Option.Rel (StLift D D' ρ φ) (mosaicState x a (requestStep x P qs m a t))
        (mosaicState x' a (requestStep x' P qs m a t)) := by
      rw [show requestStep x' P qs m a t = _ from e1]; exact hs _
    exact ⟨rfl, e1, e1, e2, e2, .nil, rfl, rfl⟩
  | central t u =>
    refine ⟨rfl, rfl, rfl, hs 0, hs 0, .nil, ?_, ?_⟩ <;> simp only [readMosaicPiece, hP]
  | bridge a ε => exact jump ε false _ fun s => (0, (match s with | .face _ v => v | _ => []).length)
  | face a ε => exact jump ε true _ fun s => (0, (match s with | .face _ v => v | _ => []).length)
  | chunk a ε t u =>
    exact jump ε true _ fun s => (⌊((match s with | .face _ v => v | _ => []).length:ℝ)*mosaicTime m t⌋₊,
      ⌊((match s with | .face _ v => v | _ => []).length:ℝ)*mosaicTime m u⌋₊)

end CriticalFK.P1619
