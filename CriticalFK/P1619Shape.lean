import CriticalFK.P1619Pieces

/-! P1619: the rings of both maps have the same letters, so the pieces have the same integers. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1619
open I01 P594 S03 P656 P1158 P1616

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

/-- The outer indices of the letters of a ring, in order. -/
def shape {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) : List ℕ := List.ofFn r.baseIndex

theorem shape_count {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (p : ℕ → Bool) :
    ((List.finRange r.length).filter fun i => p (r.baseIndex i)).length = ((shape r).filter p).length := by
  unfold shape
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  rfl

/-- The letters of the central ring, read from its word. -/
def wordShape {k l : ℕ} (w : RingWord k l) : List ℕ :=
  List.ofFn fun i : Fin (k+l) => ((List.ofFn w.val).take (i.val+1)).count true - 1

/-- The number of inner letters before the first outer one. -/
def wordLead {k l : ℕ} (w : RingWord k l) : ℕ := ((List.finRange (k+l)).takeWhile fun i => !w.val i).length

theorem central_cutting {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    ∃ (w : RingWord (palmBlue x) (palmRed x)) (F : Disk (palmBlue x)) (G : Disk (palmRed x)) (e : Sd x ≃ RingDart F G),
      Cutting x.2.2 w F G e ∧ (shape (centralPanel x) = wordShape w ∧ P2243.panelHead x = wordLead w) ∧
      ∀ a ∈ rg (x := x) pair.1 ∪ rg (x := x) pair.2, ∃ b, e a = .inl b := by
  unfold embeddedCut at hp
  dsimp only at hp
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at hp; simp only [bind, Option.bind] at hp; contradiction
  | some c =>
    rw [hq] at hp
    simp only [bind, Option.bind] at hp
    split at hp
    case isFalse => contradiction
    case isTrue h =>
    cases Option.some.inj hp
    obtain ⟨h1, h2, h3, i, hi, h4⟩ := h.choose_spec
    refine ⟨c.1, c.2.1, c.2.2, h.choose, ⟨i.pos, h1, h2, h3, fun hh => ?_⟩, ?_, ?_⟩
    · have : i = ⟨0, hh⟩ := Fin.ext hi
      exact h4.trans (congrArg (fun i => (Sum.inr (i, true) : RingDart c.2.1 c.2.2)) this)
    · have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
          (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
          (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
          (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
          c.1.val⟩ := by
        unfold centralPanel palmBlue palmRed
        dsimp only
        rw [hq]
        exact dif_pos h
      unfold P2243.panelHead
      rw [hpanel]; exact ⟨rfl, rfl⟩
    · rintro a (⟨b, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨_, h.choose.apply_symm_apply _⟩
      · exact ⟨_, h.choose.apply_symm_apply _⟩

theorem central_shape (h : Outside x x' D D' ρ) {pair pair'} (hp : embeddedCut (markedLoop x) = some pair)
    (hp' : embeddedCut (markedLoop x') = some pair') (hD : rg D ⊆ rg (x := x) pair.1 ∪ rg (x := x) pair.2) :
    shape (centralPanel x') = shape (centralPanel x) ∧ P2243.panelHead x' = P2243.panelHead x := by
  obtain ⟨w, F, G, e, H, ⟨hs, hh⟩, hr⟩ := central_cutting hp
  obtain ⟨w', F', G', e', H', ⟨hs', hh'⟩, -⟩ := central_cutting hp'
  have hoff : ∀ m b, ps e H.pos m b ∉ rg D := by
    intro m b hm
    obtain ⟨u, hu⟩ := hr _ (hD hm)
    rw [ps, Equiv.apply_symm_apply] at hu
    cases hu
  have h1 := ring_length h H H' hoff
  have h2 := ring_first h H H' hoff
  have key : ∀ {k l k' l' : ℕ} {w : RingWord k l} {F : Disk k} {G : Disk l} {e : Sd x ≃ RingDart F G}
      {w' : RingWord k' l'} {F' : Disk k'} {G' : Disk l'} {e' : Sd x' ≃ RingDart F' G'} (H : Cutting x.2.2 w F G e)
      (_ : Cutting x'.2.2 w' F' G' e') (_ : ∀ m b, ps e H.pos m b ∉ rg D), k' = k → l' = l →
      wordShape w' = wordShape w ∧ wordLead w' = wordLead w := by
    rintro k l _ _ w F G e w' F' G' e' H H' hoff rfl rfl
    rw [ring_word h H H' hoff]; exact ⟨rfl, rfl⟩
  rw [hs, hs', hh, hh']; exact key H H' hoff h2 (by omega)

/-- The letters of the ring of one step. -/
def stepShape : F14.Step → List ℕ
  | .bridge _ _ => []
  | .face s runs => List.ofFn fun i : Fin (runWord s runs).length => P1351.baseAt s runs i

theorem face_shape {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)}
    {a : PeelEvent (ST1.representative y.1.1)} (ha : IsPeelEvent y z a) : shape (facePanel y z a) = stepShape a.step := by
  cases hs : a.step with
  | bridge s j => unfold facePanel; rw [hs]; rfl
  | face s runs =>
    have hx : ∃ e, FacePanelIdentification y z s runs a.child a.after.disk e := by
      obtain ⟨-, -, -, -, h⟩ := ha
      cases hi : a.instruction with
      | bridge => rw [hs, hi] at h; exact h.elim
      | face s' d r c =>
        rw [hs, hi] at h
        obtain ⟨-, -, ⟨-, -, -, e, h1, h2, h3, -⟩, -⟩ := h
        exact ⟨e, h1, h2, h3⟩
    have hpanel : facePanel y z a = ⟨(runWord s runs).length, runs.length,
        (fun i => P1351.baseAt s runs i),
        (fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))),
        (fun i => (faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i).map
          (fun b => sideNumber (z.disk.dart (hx.choose b)))),
        (fun i => (runWord s runs)[i])⟩ := by
      unfold facePanel
      rw [hs]
      exact dite_eq_left hx
    rw [hpanel]; rfl

/-- The ring of a jump piece has the letters of its step. -/
theorem jump_shape {a : S12.Address} {P : ℝ} {ε : ℚ} {f : Bool} {r : ℕ} {j e}
    (h : mosaicJump x a P ε f r = some (j,e)) : ∃ z, mosaicState x a j = some z ∧ shape (facePanel x.2.1 z e) = stepShape e.step := by
  obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨z, hz, hv, -⟩ := P872.step_data hc he
  exact ⟨z, hz, face_shape hv⟩

theorem panel_shape {q : MosaicRequest} (hq : q.isChunk = true)
    (ha : Option.Rel (Near D D' ρ) (mosaicCaller x q.address) (mosaicCaller x' q.address))
    (hc : shape (centralPanel x') = shape (centralPanel x)) (P : ℝ) (qs : MosaicRequests) (m : MosaicMarks) (i : ℕ) :
    shape (readMosaicPiece x' P qs m i q).panel = shape (readMosaicPiece x P qs m i q).panel := by
  have jump : ∀ (a : S12.Address) (_ : Option.Rel (Near D D' ρ) (mosaicCaller x a) (mosaicCaller x' a)) (ε : ℚ) (r : ℕ),
      shape (match mosaicState x' a ((mosaicJump x' a P ε true r).elim 0 Prod.fst), mosaicJump x' a P ε true r with
        | some z, some e => facePanel x'.2.1 z e.2 | _, _ => emptyPanel _) =
      shape (match mosaicState x a ((mosaicJump x a P ε true r).elim 0 Prod.fst), mosaicJump x a P ε true r with
        | some z, some e => facePanel x.2.1 z e.2 | _, _ => emptyPanel _) := by
    intro a ha ε r
    rcases rel_cases (jump_lift ha P ε true r) with ⟨h1, h2⟩ | ⟨⟨j, e⟩, ⟨j', e'⟩, h1, h2, h3, h4⟩
    · rw [h1, h2]
      cases mosaicState x a (none.elim 0 Prod.fst) <;> cases mosaicState x' a (none.elim 0 Prod.fst) <;> rfl
    · obtain ⟨z, hz, h5⟩ := jump_shape h1
      obtain ⟨z', hz', h6⟩ := jump_shape h2
      rw [h1, h2]
      simp only [Option.elim, hz, hz']
      rw [h5, h6, h4.step]
  cases q with
  | fresh | sweep | terminal | bridge => cases hq
  | central t u => exact hc
  | face a ε =>
    refine Eq.trans ?_ ((jump a ha ε (m.2[i]?.getD 0)).trans ?_)
    · simp only [readMosaicPiece, MosaicPiece.panel, MosaicRequest.address]
      rcases mosaicJump x' a P ε true (m.2[i]?.getD 0) with _ | ⟨j, e⟩
      · cases mosaicState x' a (none.elim 0 Prod.fst) <;> rfl
      · simp only [Option.elim]
        cases mosaicState x' a j <;> rfl
    · simp only [readMosaicPiece, MosaicPiece.panel, MosaicRequest.address]
      rcases mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨j, e⟩
      · cases mosaicState x a (none.elim 0 Prod.fst) <;> rfl
      · simp only [Option.elim]
        cases mosaicState x a j <;> rfl
  | chunk a ε t u =>
    refine Eq.trans ?_ ((jump a ha ε (m.2[i]?.getD 0)).trans ?_)
    · simp only [readMosaicPiece, MosaicPiece.panel, MosaicRequest.address]
      rcases mosaicJump x' a P ε true (m.2[i]?.getD 0) with _ | ⟨j, e⟩
      · cases mosaicState x' a (none.elim 0 Prod.fst) <;> rfl
      · simp only [Option.elim]
        cases mosaicState x' a j <;> rfl
    · simp only [readMosaicPiece, MosaicPiece.panel, MosaicRequest.address]
      rcases mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨j, e⟩
      · cases mosaicState x a (none.elim 0 Prod.fst) <;> rfl
      · simp only [Option.elim]
        cases mosaicState x a j <;> rfl

/-! What a piece reads. -/

/-- Corresponding pieces, with the letters of their rings. -/
def Full (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (φ : Equiv.Perm ℕ) (p : MosaicPiece x) (p' : MosaicPiece x') : Prop :=
  PieceLift D D' ρ φ p p' ∧ (p.request.isChunk = true → shape p'.panel = shape p.panel)

section piece
variable {p : MosaicPiece x} {p' : MosaicPiece x'} (h : Full D D' ρ φ p p')
include h

theorem outer_eq : p'.outerCount = p.outerCount := by
  unfold MosaicPiece.outerCount; rw [h.1.outerStart, h.1.outerStop]

theorem head_eq : ((p'.events.head?).map (·.step) : Option F14.Step) = (p.events.head?).map (·.step) := by
  have h1 := h.1.events
  cases hp : p.events <;> cases hp' : p'.events <;> rw [hp, hp'] at h1 <;> cases h1
  · rfl
  · rename_i h1 _; exact congrArg some h1.step.symm

theorem change_eq : p'.sideChange = p.sideChange := by
  have h1 := rel_map_eq h.1.before (·.frame.lengths) (·.frame.lengths) fun _ _ h => h.lengths
  have h2 := rel_map_eq h.1.after (·.frame.lengths) (·.frame.lengths) fun _ _ h => h.lengths
  unfold MosaicPiece.sideChange
  simp only [h1, h2]

theorem inner_eq (hc : p.request.isChunk = true) : p'.innerCount = p.innerCount := by
  have h1 := h.2 hc
  have h2 := head_eq h
  have h3 := outer_eq h
  have hr := h.1.request
  unfold MosaicPiece.innerCount
  rw [hr, h2, h3, h.1.outerStart, h.1.outerStop]
  cases hq : p.request with
  | central t u =>
    have e1 : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hq]
    have e2 : p'.panel = centralPanel x' := by unfold MosaicPiece.panel; rw [hr, hq]
    rw [e1, e2] at h1
    have c1 := shape_count (centralPanel x) fun j => decide (p.outerStart ≤ j ∧ j < p.outerStop)
    have c2 := shape_count (centralPanel x') fun j => decide (p.outerStart ≤ j ∧ j < p.outerStop)
    rw [h1] at c2
    exact congrArg (· - p.outerCount) (c2.trans c1.symm)
  | _ => rfl

theorem runs_eq (hc : p.request.isChunk = true) :
    ((List.range p'.outerCount).map fun k => ((List.finRange p'.panel.length).filter
      (fun j => p'.panel.baseIndex j = p'.outerStart+k)).length - 1) =
    (List.range p.outerCount).map fun k => ((List.finRange p.panel.length).filter
      (fun j => p.panel.baseIndex j = p.outerStart+k)).length - 1 := by
  rw [outer_eq h, h.1.outerStart]
  refine List.map_congr_left fun k _ => ?_
  have c1 := shape_count p.panel fun j => decide (j = p.outerStart + k)
  have c2 := shape_count p'.panel fun j => decide (j = p.outerStart + k)
  rw [h.2 hc] at c2
  exact congrArg (· - 1) (c2.trans c1.symm)

end piece

section lists
variable {ps : List (MosaicPiece x)} {ps' : List (MosaicPiece x')} (h : List.Forall₂ (Full D D' ρ φ) ps ps')
include h

theorem chunk_lift (j : ℕ) : Option.Rel (fun p p' => Full D D' ρ φ p p' ∧ p.request.isChunk = true)
    (pieceWithChunk ps j) (pieceWithChunk ps' j) := by
  have h1 := P1616.forall₂_filter h (p := fun p => p.request.isChunk = true)
    (q := fun p => p.request.isChunk = true) fun a b hab => by rw [hab.1.request]
  simp only [Bool.decide_eq_true] at h1
  refine P659.option_rel_enrich (P659.forall₂_get h1 j) fun p p' hp _ hr => ⟨hr, ?_⟩
  simpa using (List.mem_filter.1 (List.mem_of_getElem? hp)).2

theorem sweep_lift (j : ℕ) : Option.Rel (Full D D' ρ φ) (pieceWithSweep ps j) (pieceWithSweep ps' j) := by
  have h1 := P1616.forall₂_filter h (p := fun p => p.request.isSweep = true)
    (q := fun p => p.request.isSweep = true) fun a b hab => by rw [hab.1.request]
  simp only [Bool.decide_eq_true] at h1
  exact P659.forall₂_get h1 j

end lists

end CriticalFK.P1619
