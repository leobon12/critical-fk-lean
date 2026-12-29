import CriticalFK.P1617Ring
import CriticalFK.P1118Pieces

/-! P1617: states and steps of corresponding mosaic callers. At every step the disk D stays in one piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1617
open I01 S03 P656 P659 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- D is apart from the state, or lies in one of the two pieces of the step. -/
def Whole (D : ED x) (z : PeelState (rep x)) (a : PeelEvent (rep x)) : Prop :=
  Disjoint (rg z.disk) (rg D) ∨ rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk

theorem state_in (fuel : ℕ) {z : PeelState (rep x)} {j : ℕ} {y}
    (hy : P874.stateAt z (peelTrace x.2.1 fuel z) j = some y) : rg y.disk ⊆ rg z.disk := by
  unfold P874.stateAt at hy
  split_ifs at hy
  · cases hy; exact subset_rfl
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact (P1615.trace_in fuel z a (List.mem_of_getElem? ha)).2.1

theorem hits_whole (fuel : ℕ) : ∀ {z : PeelState (rep x)}, P1615.Hits D fuel z → ∀ {j : ℕ} {a y},
    (peelTrace x.2.1 fuel z)[j]? = some a → P874.stateAt z (peelTrace x.2.1 fuel z) j = some y → Whole D y a := by
  induction fuel with
  | zero => intro z _ j a y ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z hh j a y ha hy
    cases hn : nextPeel x.2.1 z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      have hc := P1615.hits_some hn hh
      simp only [peelTrace, hn] at ha hy
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        exact .inr (hc.imp_right And.left)
      | succ j =>
        simp only [List.getElem?_cons_succ] at ha
        have hy' : P874.stateAt b.after (peelTrace x.2.1 fuel b.after) j = some y := by
          cases j with
          | zero => simpa [P874.stateAt] using hy
          | succ j => simpa [P874.stateAt] using hy
        rcases hc with hc | ⟨-, hc⟩
        · exact .inl (((P913.event_split (P656.nextPeel_some hn)).2.2.mono hc (state_in fuel hy')).symm)
        · exact ih hc ha hy'

/-- Corresponding callers at a chronological address. -/
structure At (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (b : S12.Address) (c : FC x) (c' : FC x') : Prop where
  fst : mosaicCaller x b = some c
  snd : mosaicCaller x' b = some c'
  pair : P1616.Pair D D' ρ c c'
  st : P1616.St D c
  trace : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')

section
variable {b : S12.Address} {c : FC x} {c' : FC x'} (A : At D D' ρ b c c')
include A

theorem At.whole {j : ℕ} {a y} (ha : (mosaicTrace x b)[j]? = some a) (hy : mosaicState x b j = some y) : Whole D y a := by
  rcases A.st with h | ⟨q, g, hg, he⟩
  · exact .inl (h.mono_left (P872.state_anti A.fst (Nat.zero_le j) (P874.requestState_zero A.fst) hy).2)
  · obtain ⟨t, ht, hh⟩ := P1615.cut_hits q c g A.pair.valid hg he
    rw [P874.requestState_eq A.fst] at hy
    rw [P874.requestTrace_eq A.fst] at hy ha
    have hs : P874.start x c = P1615.start c t := by simp [P874.start, P1615.start, ht]
    rw [hs] at hy
    rw [P1615.trace_start ht] at ha hy
    exact hits_whole _ hh ha hy

theorem At.traces : List.Forall₂ (EventLift D D' ρ) (mosaicTrace x b) (mosaicTrace x' b) := by
  rw [P874.requestTrace_eq A.fst, P874.requestTrace_eq A.snd]; exact A.trace

theorem At.steps (i : ℕ) : (((mosaicTrace x' b)[i]?).map (·.step) : Option F14.Step) = ((mosaicTrace x b)[i]?).map (·.step) :=
  P1616.palm_steps A.traces i

/-- What is known of two corresponding states. -/
structure StateLift (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (z : PeelState (rep x)) (z' : PeelState (rep x')) :
    Prop where
  disk : DiskLift D D' ρ z.disk z'.disk
  loc : Located z.disk
  loc' : Located z'.disk
  active : z.Valid → Lab ρ z.frame.active z'.frame.active

theorem At.event_loc {a} (ha : a ∈ mosaicTrace x b) : Located a.child ∧ Located a.after.disk := by
  rw [P874.requestTrace_eq A.fst] at ha
  obtain ⟨z, hz, hv, -⟩ := P1616.caller_state A.pair.loc ha
  exact event_located hz hv

theorem At.event_loc' {a} (ha : a ∈ mosaicTrace x' b) : Located a.child ∧ Located a.after.disk := by
  rw [P874.requestTrace_eq A.snd] at ha
  obtain ⟨z, hz, hv, -⟩ := P1616.caller_state A.pair.loc' ha
  exact event_located hz hv

theorem At.start (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) : StateLift D D' ρ (P874.start x c) (P874.start x' c') := by
  refine ⟨A.pair.lift.disk, A.pair.loc, A.pair.loc', fun hz => ?_⟩
  obtain ⟨φ, hφ⟩ := h.names
  have hp : 0 < c.disk.filling.1 := P874.valid_pos hz
  have hf : (P874.start x' c').frame = frameMap φ (P874.start x c).frame := by
    change frameAt _ _ _ = frameMap _ (frameAt _ _ _)
    have h1 : (c'.target x'.2.1).getD c'.active = φ ((c.target x.2.1).getD c.active) := by
      rw [A.pair.lift.target ht hφ A.pair.valid A.pair.valid', A.pair.lift.active hφ A.pair.valid hp]
      cases c.target x.2.1 <;> rfl
    rw [h1, lab_map hφ A.pair.lift.disk.boundary, A.pair.lift.source, idxOf_map_perm,
      frameAt_map (by rw [boundary_length]; exact hp)]
  exact (P1615.frame_lift hφ hz A.pair.lift.disk hf).2.1

theorem At.state (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (j : ℕ) :
    Option.Rel (StateLift D D' ρ) (mosaicState x b j) (mosaicState x' b j) := by
  rw [P874.requestState_eq A.fst, P874.requestState_eq A.snd]
  unfold P874.stateAt
  split_ifs
  · exact .some (A.start h ht)
  · have h1 := forall₂_get A.traces (j-1)
    cases h2 : (mosaicTrace x b)[j-1]? <;> cases h3 : (mosaicTrace x' b)[j-1]? <;> rw [h2, h3] at h1 <;> cases h1
    · exact .none
    · rename_i e e' he
      exact .some ⟨he.after, (A.event_loc (List.mem_of_getElem? h2)).2, (A.event_loc' (List.mem_of_getElem? h3)).2,
        fun _ => he.frame.2.1⟩

/-- Everything about a step in both maps. -/
structure StepLift (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (z : PeelState (rep x)) (a : PeelEvent (rep x))
    (z' : PeelState (rep x')) (a' : PeelEvent (rep x')) : Prop where
  ev : IsPeelEvent x.2.1 z a
  ev' : IsPeelEvent x'.2.1 z' a'
  state : StateLift D D' ρ z z'
  lift : EventLift D D' ρ a a'
  loc : Located a.child ∧ Located a.after.disk
  loc' : Located a'.child ∧ Located a'.after.disk
  whole : Whole D z a

theorem At.step (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {j : ℕ} {a} (ha : (mosaicTrace x b)[j]? = some a) :
    ∃ z z' a', mosaicState x b j = some z ∧ (mosaicTrace x' b)[j]? = some a' ∧ mosaicState x' b j = some z' ∧
      StepLift D D' ρ z a z' a' := by
  have h1 := forall₂_get A.traces j
  rw [ha] at h1
  cases h3 : (mosaicTrace x' b)[j]? with
  | none => rw [h3] at h1; cases h1
  | some a' =>
    rw [h3] at h1
    cases h1 with
    | some hl =>
    obtain ⟨z, hz, hv⟩ := P874.request_event A.fst ha
    obtain ⟨z', hz', hv'⟩ := P874.request_event A.snd h3
    have h2 := A.state h ht j
    rw [hz, hz'] at h2
    cases h2 with
    | some h2 =>
    exact ⟨z, z', a', hz, rfl, hz', hv, hv', h2, hl, A.event_loc (List.mem_of_getElem? ha),
      A.event_loc' (List.mem_of_getElem? h3), A.whole ha hz⟩

theorem At.step' (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {j : ℕ} {a'} (ha : (mosaicTrace x' b)[j]? = some a') :
    ∃ z z' a, mosaicState x b j = some z ∧ (mosaicTrace x b)[j]? = some a ∧ mosaicState x' b j = some z' ∧
      StepLift D D' ρ z a z' a' := by
  have h1 := forall₂_get A.traces j
  rw [ha] at h1
  cases h3 : (mosaicTrace x b)[j]? with
  | none => rw [h3] at h1; cases h1
  | some a =>
    obtain ⟨z, z', a'', h4, h5, h6, h7⟩ := A.step h ht h3
    obtain rfl := Option.some.inj (h5.symm.trans ha)
    exact ⟨z, z', a, h4, rfl, h6, h7⟩
end

theorem StepLift.panel (h : Outside x x' D D' ρ) {z z' a a'} (S : StepLift D D' ρ z a z' a') :
    PanelLift D ρ (facePanel x.2.1 z a) (facePanel x'.2.1 z' a') :=
  face_panel h S.ev S.ev' S.state.loc S.state.loc' (S.state.active S.ev.1) S.lift.step S.whole

/-- A disk which meets D' corresponds to a disk around D. -/
theorem around {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E') {d'} (h1 : d' ∈ rg D') (h2 : d' ∈ rg E') :
    rg D ⊆ rg E ∧ rg D' ⊆ rg E' := by
  rcases hE.cases with ⟨-, h3, -⟩ | ⟨h3, h4, -⟩
  · exact (disjoint_left.1 h3 h2 h1).elim
  · exact ⟨h3, h4⟩

theorem inside (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E') {d} (h1 : d ∈ rg D) (h2 : d ∈ rg E) :
    rg D ⊆ rg E ∧ rg D' ⊆ rg E' := by
  rcases hE.cases with ⟨h3, -⟩ | ⟨h3, h4, -⟩
  · exact (disjoint_left.1 h3 h2 h1).elim
  · exact ⟨h3, h4⟩

/-- Centres in the exposed operation: flags of the ring. -/
theorem centre_exposed (z : PeelState (rep x)) (a : PeelEvent (rep x)) {t} :
    ctr x t ∈ exposedOperation x.2.1 z a ↔ t ∈ (facePanel x.2.1 z a).sliceFlags 0 (facePanel x.2.1 z a).outer := by
  unfold exposedOperation
  cases hs : a.step with
  | bridge s j =>
    refine iff_of_false P874.edge_centre ?_
    rintro ⟨i, -⟩
    have : facePanel x.2.1 z a = emptyPanel _ := by simp [facePanel, hs]
    rw [this] at i
    exact i.elim0
  | face s runs =>
    exact (or_iff_left P874.edge_centre).trans centre_slice

theorem full_exposed (z : PeelState (rep x)) (a : PeelEvent (rep x)) {t} (h : ctr x t ∈ exposedOperation x.2.1 z a) :
    full x t ⊆ exposedOperation x.2.1 z a := by
  have h1 := full_slice (centre_slice.2 ((centre_exposed z a).1 h))
  have h2 : ∃ s runs, a.step = .face s runs := by
    cases hs : a.step with
    | bridge s j => unfold exposedOperation at h; rw [hs] at h; exact (P874.edge_centre h).elim
    | face s runs => exact ⟨s, runs, rfl⟩
  obtain ⟨s, runs, hs⟩ := h2
  unfold exposedOperation
  rw [hs]
  exact h1.trans subset_union_left

end CriticalFK.P1617
