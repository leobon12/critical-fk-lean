import CriticalFK.P1618Panel
import CriticalFK.I01DefsChartCompiler

/-! P1618: the pieces of a chart correspond, and φ carries their interfaces. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1618
open I01 P594 S03 S08 P656 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

/-- Corresponding pieces. -/
structure PieceLift (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (φ : Equiv.Perm ℕ)
    (p : MosaicPiece x) (p' : MosaicPiece x') : Prop where
  request : p'.request = p.request
  last : p'.last = p.last
  start : p'.outerStart = p.outerStart
  stop : p'.outerStop = p.outerStop
  before : Option.Rel (StateLift D D' ρ φ) p.before p'.before
  after : Option.Rel (StateLift D D' ρ φ) p.after p'.after
  events : List.Forall₂ (EventLift D D' ρ) p.events p'.events
  panel : p.request.isChunk = true → PanelRel φ p.panel p'.panel
  fresh : ((mosaicCaller x' p.request.address).map (·.fresh)).getD false =
    ((mosaicCaller x p.request.address).map (·.fresh)).getD false

theorem forall₂_drop {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (n k : ℕ) :
    List.Forall₂ R ((l.drop n).take k) ((l'.drop n).take k) :=
  List.forall₂_take k (List.forall₂_drop n h)

theorem piece_lift {l b : S12.Address} {e : FC x} {e' : FC x'} (h : Outside x x' D D' ρ) (ht : Tape x x' ρ)
    (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hl : HoleDisk l x D) (hP : palmBlue x' = palmBlue x) (P : ℝ)
    (all : MosaicRequests) (m : MosaicMarks) (i : ℕ) {q : MosaicRequest} (hq : q.address = b)
    (R : Ready D D' ρ b e e') :
    PieceLift D D' ρ φ (readMosaicPiece x P all m i q) (readMosaicPiece x' P all m i q) := by
  have fr : ((mosaicCaller x' b).map (·.fresh)).getD false = ((mosaicCaller x b).map (·.fresh)).getD false := by
    rw [R.here, R.there]; exact R.pair.lift.fresh
  have s := R.state ht hφ
  have r := R.requestStep P all m
  have jump : ∀ (ε : ℚ) (f : Bool) (k : ℕ), (mosaicJump x b P ε f k = none ∧ mosaicJump x' b P ε f k = none) ∨
      ∃ j a a' y y', mosaicJump x b P ε f k = some (j,a) ∧ mosaicJump x' b P ε f k = some (j,a') ∧
        mosaicState x b j = some y ∧ mosaicState x' b j = some y' ∧ Step D D' ρ φ y y' a a' := by
    intro ε f k
    unfold mosaicJump
    rw [R.jumps]
    cases h1 : (mosaicJumpIndices x b P ε f)[k]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some j =>
      have h2 : j < (mosaicTrace x b).length := by
        have := List.mem_of_getElem? h1
        unfold mosaicJumpIndices at this
        exact List.mem_range.1 (List.mem_filter.1 this).1
      obtain ⟨a', y, y', g1, g2, g3, g4⟩ := R.step ht hφ (List.getElem?_eq_getElem h2)
      refine .inr ⟨j, _, a', y, y', ?_, ?_, g2, g3, g4⟩
      · simp [bind, Option.bind, List.getElem?_eq_getElem h2]
      · simp [bind, Option.bind, g1]
  cases q with
  | fresh b₁ =>
    obtain rfl : b₁ = b := hq
    exact ⟨rfl, rfl, rfl, rfl, s 0, s 0, .nil, fun h => (by cases h), fr⟩
  | sweep b₁ t u =>
    obtain rfl : b₁ = b := hq
    refine ⟨rfl, r u, rfl, rfl, ?_, ?_, ?_, fun h => (by cases h), fr⟩
    · change Option.Rel _ (mosaicState x b₁ (requestStep x P all m b₁ t)) (mosaicState x' b₁ (requestStep x' P all m b₁ t))
      rw [r t]; exact s _
    · change Option.Rel _ (mosaicState x b₁ (requestStep x P all m b₁ u)) (mosaicState x' b₁ (requestStep x' P all m b₁ u))
      rw [r u]; exact s _
    · change List.Forall₂ _
        (((mosaicTrace x b₁).drop (requestStep x P all m b₁ t)).take (requestStep x P all m b₁ u - requestStep x P all m b₁ t))
        (((mosaicTrace x' b₁).drop (requestStep x' P all m b₁ t)).take
          (requestStep x' P all m b₁ u - requestStep x' P all m b₁ t))
      rw [r t, r u]
      exact forall₂_drop R.events _ _
  | terminal b₁ t =>
    obtain rfl : b₁ = b := hq
    refine ⟨rfl, r t, rfl, rfl, ?_, ?_, .nil, fun h => (by cases h), fr⟩
    · change Option.Rel _ (mosaicState x b₁ (requestStep x P all m b₁ t)) (mosaicState x' b₁ (requestStep x' P all m b₁ t))
      rw [r t]; exact s _
    · change Option.Rel _ (mosaicState x b₁ (requestStep x P all m b₁ t)) (mosaicState x' b₁ (requestStep x' P all m b₁ t))
      rw [r t]; exact s _
  | central t u =>
    obtain rfl : [] = b := hq
    refine ⟨rfl, rfl, ?_, ?_, s 0, s 0, .nil, fun _ => central_panel h hφ hl, fr⟩
    · change ⌊(palmBlue x' : ℝ) * _⌋₊ = _; rw [hP]; rfl
    · change ⌊(palmBlue x' : ℝ) * _⌋₊ = _; rw [hP]; rfl
  | bridge b₁ ε =>
    obtain rfl : b₁ = b := hq
    rcases jump ε false (m.2[i]?.getD 0) with ⟨h1, h2⟩ | ⟨j, a, a', y, y', h1, h2, h3, h4, h5⟩
    · simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
      exact ⟨rfl, rfl, rfl, rfl, .none, .none, .nil, fun h => (by cases h), fr⟩
    · simp only [readMosaicPiece, MosaicRequest.address, h1, h2, h3, h4]
      refine ⟨rfl, rfl, rfl, ?_, .some h5.state, .some (after_lift hφ h5.event), .cons h5.event .nil,
        fun h => (by cases h), fr⟩
      dsimp only
      rw [h5.event.step]
  | face b₁ ε =>
    obtain rfl : b₁ = b := hq
    rcases jump ε true (m.2[i]?.getD 0) with ⟨h1, h2⟩ | ⟨j, a, a', y, y', h1, h2, h3, h4, h5⟩
    · simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
      exact ⟨rfl, rfl, rfl, rfl, .none, .none, .nil,
        fun _ => ⟨rfl, rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fr⟩
    · simp only [readMosaicPiece, MosaicRequest.address, h1, h2, h3, h4]
      refine ⟨rfl, rfl, rfl, ?_, .some h5.state, .some (after_lift hφ h5.event), .cons h5.event .nil,
        fun _ => face_panel h hφ h5, fr⟩
      dsimp only
      rw [h5.event.step]
  | chunk b₁ ε t u =>
    obtain rfl : b₁ = b := hq
    rcases jump ε true (m.2[i]?.getD 0) with ⟨h1, h2⟩ | ⟨j, a, a', y, y', h1, h2, h3, h4, h5⟩
    · simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
      exact ⟨rfl, rfl, rfl, rfl, .none, .none, .nil,
        fun _ => ⟨rfl, rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fr⟩
    · simp only [readMosaicPiece, MosaicRequest.address, h1, h2, h3, h4]
      refine ⟨rfl, rfl, ?_, ?_, .some h5.state, .some (after_lift hφ h5.event), .cons h5.event .nil,
        fun _ => face_panel h hφ h5, fr⟩
      · dsimp only
        rw [h5.event.step]
      · dsimp only
        rw [h5.event.step]

/-- φ on the labels of an interface. -/
abbrev lift (φ : Equiv.Perm ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) := List.map (Prod.map φ id)

theorem lift_filter (φ : Equiv.Perm ℕ) (old : List ℕ) (l : List (ℕ × ℕ)) :
    (lift φ l).filter (fun a => a.1 ∉ old.map φ) = lift φ (l.filter fun a => a.1 ∉ old) := by
  unfold lift
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun a _ => ?_
  simp only [Function.comp_apply, Prod.map_fst, List.mem_map_of_injective φ.injective]

theorem lift_filter_in (φ : Equiv.Perm ℕ) (old : List ℕ) (l : List (ℕ × ℕ)) :
    (lift φ l).filter (fun a => a.1 ∈ old.map φ) = lift φ (l.filter fun a => a.1 ∈ old) := by
  unfold lift
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun a _ => ?_
  simp

theorem labels_lift (b : SlotFrame) (s : F14.Side) :
    sideLabels (P659.frameMap φ b) s = lift φ (sideLabels b s) := by
  unfold sideLabels lift
  rw [← List.zipIdx_map]
  cases s <;> simp [P659.frameMap, SlotFrame.sideList]

section
variable {z w : PeelState (ST1.representative x.2.1.1.1)} {z' w' : PeelState (ST1.representative x'.2.1.1.1)}

theorem fresh_sides (hz : StateLift D D' ρ φ z z') (old : List ℕ) :
    z'.freshSides (old.map φ) = (z.freshSides old).map (lift φ) := by
  unfold PeelState.freshSides
  rw [hz.frame]
  simp only [List.map_cons, List.map_nil, labels_lift, lift_filter]

theorem StateLift.rim (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hz : StateLift D D' ρ φ z z') :
    z'.disk.boundary = z.disk.boundary.map φ := lab_map hφ hz.disk.boundary
end

variable {p : MosaicPiece x} {p' : MosaicPiece x'}

theorem PieceLift.outputs (h : PieceLift D D' ρ φ p p') (hφ : ∀ i i', Lab ρ i i' → i' = φ i) :
    p'.outputs = p.outputs.map (lift φ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold MosaicPiece.outputs
  rw [h1, h3, h4]
  cases hq : p.request with
  | fresh | bridge | terminal => rfl
  | sweep b t u =>
    dsimp only
    cases hb : p.before <;> cases hb' : p'.before <;> rw [hb, hb'] at h5 <;> cases h5
    · rfl
    rename_i hz
    cases ha : p.after <;> cases ha' : p'.after <;> rw [ha, ha'] at h6 <;> cases h6
    · rfl
    rename_i hw
    dsimp only
    rw [hz.rim hφ, fresh_sides hw]
  | central t u =>
    have hp := h8 (by rw [hq]; rfl)
    simp only [hp.interface, List.map_cons, List.map_nil]
  | face b ε =>
    have hp := h8 (by rw [hq]; rfl)
    dsimp only
    cases ha : p.after <;> cases ha' : p'.after <;> rw [ha, ha'] at h6 <;> cases h6
    · rfl
    rename_i hw
    simp only [hp.interface, List.map_cons, List.map_nil, hw.rim hφ, lift_filter_in]
  | chunk b ε t u =>
    have hp := h8 (by rw [hq]; rfl)
    dsimp only
    cases ha : p.after <;> cases ha' : p'.after <;> rw [ha, ha'] at h6 <;> cases h6
    · rfl
    rename_i hw
    simp only [hp.interface, List.map_cons, List.map_nil, hw.rim hφ, lift_filter_in]

theorem PieceLift.root (h : PieceLift D D' ρ φ p p') : p'.holdsRoot ↔ p.holdsRoot := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold MosaicPiece.holdsRoot
  rw [h1, h3, h4]
  cases hq : p.request with
  | chunk b ε t u => exact (h8 (by rw [hq]; rfl)).root _ _
  | _ => exact Iff.rfl

theorem PieceLift.inputs (h : PieceLift D D' ρ φ p p') (hφ : ∀ i i', Lab ρ i i' → i' = φ i) :
    p'.inputs = p.inputs.map (lift φ) := by
  have hr := h.root
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  -- what a step leaves of the boundary
  have rest : ∀ {a a'}, EventLift D D' ρ a a' → a'.after.disk.boundary ++ a'.child.boundary =
      (a.after.disk.boundary ++ a.child.boundary).map φ := by
    intro a a' ha
    rw [List.map_append, lab_map hφ ha.after.boundary, lab_map hφ ha.child.boundary]
  unfold MosaicPiece.inputs
  rw [h1]
  cases hq : p.request with
  | fresh | central => rfl
  | sweep b t u =>
    dsimp only
    cases hb : p.before <;> cases hb' : p'.before <;> rw [hb, hb'] at h5 <;> cases h5
    · rfl
    rename_i hz
    cases ha : p.after <;> cases ha' : p'.after <;> rw [ha, ha'] at h6 <;> cases h6
    · rfl
    rename_i hw
    dsimp only
    rw [hw.rim hφ, fresh_sides hz]
  | bridge b ε =>
    dsimp only
    cases hb : p.before <;> cases hb' : p'.before <;> rw [hb, hb'] at h5 <;> cases h5
    · rfl
    rename_i hz
    cases he : p.events <;> cases he' : p'.events <;> rw [he, he'] at h7 <;> cases h7
    · rfl
    rename_i ha _
    simp only [List.head?_cons, rest ha, fresh_sides hz, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp [lift, List.map_map]
  | face b ε =>
    dsimp only
    cases hb : p.before <;> cases hb' : p'.before <;> rw [hb, hb'] at h5 <;> cases h5
    · rfl
    rename_i hz
    cases he : p.events <;> cases he' : p'.events <;> rw [he, he'] at h7 <;> cases h7
    · rfl
    rename_i ha _
    simp only [List.head?_cons, rest ha, fresh_sides hz, hr]
    split_ifs <;> rfl
  | chunk b ε t u =>
    dsimp only
    cases hb : p.before <;> cases hb' : p'.before <;> rw [hb, hb'] at h5 <;> cases h5
    · rfl
    rename_i hz
    cases he : p.events <;> cases he' : p'.events <;> rw [he, he'] at h7 <;> cases h7
    · rfl
    rename_i ha _
    simp only [List.head?_cons, rest ha, fresh_sides hz, hr]
    split_ifs <;> rfl
  | terminal b t =>
    rw [hq] at h9
    dsimp only at h9 ⊢
    cases ha : p.after <;> cases ha' : p'.after <;> rw [ha, ha'] at h6 <;> cases h6
    · rfl
    rename_i hw
    dsimp only
    rw [h2, h9]
    split_ifs
    · simp only [List.map_cons, List.map_nil, lift, ← List.zipIdx_map, hw.rim hφ]
    · simp only [List.map_cons, List.map_nil, hw.frame, labels_lift]
      simp only [lift, ← List.zipIdx_map]
      simp [P659.frameMap]

end CriticalFK.P1618
