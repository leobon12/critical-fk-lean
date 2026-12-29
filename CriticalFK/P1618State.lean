import CriticalFK.P1616Gap5
import CriticalFK.P1615
import CriticalFK.P1614Gap3
import CriticalFK.P874Trace

/-! P1618: the states of the callers which the requests of a chart read, in two maps with the same outside
of a disk. One permutation φ of the numbers of the sides carries all labels. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1618
open I01 P594 S03 S08 P656 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

/-- The disk D is not cut by the step a at the state y. -/
def Clear (D : ED x) (y : PeelState (ST1.representative x.2.1.1.1))
    (a : PeelEvent (ST1.representative x.2.1.1.1)) : Prop :=
  rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk ∨ Disjoint (rg y.disk) (rg D)

theorem trace_at (D : ED x) (fuel : ℕ) : ∀ z : PeelState (ST1.representative x.2.1.1.1), P659.Located z.disk →
    ∀ (i : ℕ) (a), (peelTrace x.2.1 fuel z)[i]? = some a →
      ∃ y, P874.stateAt z (peelTrace x.2.1 fuel z) i = some y ∧ IsPeelEvent x.2.1 y a ∧ P659.Located y.disk ∧
        ((Disjoint (rg z.disk) (rg D) ∨ P1615.Hits D fuel z) → Clear D y a) := by
  induction fuel with
  | zero => intro z _ i a h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z hz i a h
    cases hn : nextPeel x.2.1 z with
    | none => simp [peelTrace, hn] at h
    | some b =>
      have hb := nextPeel_some hn
      have hs := P913.event_split hb
      simp only [peelTrace, hn] at h ⊢
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        refine ⟨z, rfl, hb, hz, ?_⟩
        rintro (h | h)
        · exact .inr (.inr h)
        · rcases P1615.hits_some hn h with h | h
          · exact .inl h
          · exact .inr (.inl h.1)
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨y, hy, hp, hl, hc⟩ := ih b.after (P659.event_located hz hb).2 i a h
        refine ⟨y, ?_, hp, hl, fun h => hc ?_⟩
        · cases i with
          | zero => simpa [P874.stateAt] using hy
          | succ i => simpa [P874.stateAt] using hy
        · rcases h with h | h
          · exact .inl (h.mono_left hs.2.1)
          · rcases P1615.hits_some hn h with h | h
            · exact .inl (hs.2.2.mono_left h).symm
            · exact .inr h.2

/-- An event of the route of a caller, with the state before it. -/
theorem caller_at {c : FC x} (D : ED x) (hv : CallerValid (x := x.2.1) c) (hl : P659.Located c.disk) {i : ℕ} {a}
    (h : (callerTrace x.2.1 c)[i]? = some a) :
    ∃ y, P874.stateAt (P874.start x c) (callerTrace x.2.1 c) i = some y ∧ IsPeelEvent x.2.1 y a ∧
      P659.Located y.disk ∧ (P1616.St D c → Clear D y a) := by
  cases ht : c.target x.2.1 with
  | none => simp [callerTrace, ht] at h
  | some t =>
    have hs : P874.start x c = P1615.start c t := by simp [P874.start, P1615.start, ht]
    rw [P1615.trace_start ht] at h ⊢
    rw [hs]
    obtain ⟨y, h1, h2, h3, h4⟩ := trace_at D _ (P1615.start c t) hl i a h
    refine ⟨y, h1, h2, h3, fun hD => h4 ?_⟩
    rcases hD with hD | ⟨b, g, hg, he⟩
    · exact .inl hD
    · obtain ⟨u, hu, hh⟩ := P1615.cut_hits b c g hv hg he
      obtain rfl : t = u := Option.some.inj (ht.symm.trans hu)
      exact .inr hh

/-- Corresponding states: the disks correspond, φ carries the frame. -/
structure StateLift (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (φ : Equiv.Perm ℕ)
    (z : PeelState (ST1.representative x.2.1.1.1)) (z' : PeelState (ST1.representative x'.2.1.1.1)) : Prop where
  disk : DiskLift D D' ρ z.disk z'.disk
  frame : z'.frame = P659.frameMap φ z.frame

theorem after_lift (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {a a'} (h : EventLift D D' ρ a a') :
    StateLift D D' ρ φ a.after a'.after := by
  refine ⟨h.after, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.frame
  rcases a with ⟨s, i, C, ⟨E, ⟨t, u, l, r⟩⟩⟩
  rcases a' with ⟨s', i', C', ⟨E', ⟨t', u', l', r'⟩⟩⟩
  dsimp only at h1 h2 h3 h4 ⊢
  rw [hφ _ _ h1, hφ _ _ h2, lab_map hφ h3, lab_map hφ h4]; rfl

/-- What is known about the caller at a mosaic address which does not lie inside of D. -/
structure Ready (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (b : S12.Address) (e : FC x) (e' : FC x') :
    Prop where
  here : mosaicCaller x b = some e
  there : mosaicCaller x' b = some e'
  pair : P1616.Pair D D' ρ e e'
  st : P1616.St D e
  trace : List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 e) (callerTrace x'.2.1 e')
  pos : 0 < e.disk.filling.1

theorem pos_of_out {E : ED x} (h : ¬ rg E ⊆ rg D) : 0 < E.filling.1 := by
  obtain ⟨_, ⟨a, -⟩, -⟩ := not_subset.1 h
  exact P490.pos_of_dart a

theorem ready {l : S12.Address} (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hl : HoleDisk l x D) (hcut : Cut x l)
    {b : S12.Address} {e : FC x} (he : mosaicCaller x b = some e) (hn : ¬ rg e.disk ⊆ rg D) :
    ∃ e', Ready D D' ρ b e e' := by
  obtain ⟨c, u, H⟩ := P1616.cuts_exist x h.bit
  obtain ⟨c', u', H'⟩ := P1616.cuts_exist x' h.bit'
  obtain ⟨hP, hR⟩ := P1616.roots h ht H H' hl hcut
  obtain ⟨s, q, rfl⟩ := P1616.address_side b
  have he' := he
  rw [H.mosaic] at he'
  obtain ⟨e', h1, hp, hs⟩ := P1616.mosaic_pair P1615.Gap4_of h ht hP q (hR s).1 (.inl (hR s).2) e he' hn
  exact ⟨e', he, (H'.mosaic s q).trans h1, hp, hs, hp.trace P1615.Gap4_of h ht hs, pos_of_out hn⟩

theorem blue_eq {l : S12.Address} (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hl : HoleDisk l x D)
    (hcut : Cut x l) : palmBlue x' = palmBlue x := by
  obtain ⟨c, u, H⟩ := P1616.cuts_exist x h.bit
  obtain ⟨c', u', H'⟩ := P1616.cuts_exist x' h.bit'
  exact (P1616.roots h ht H H' hl hcut).1

section
variable {b : S12.Address} {e : FC x} {e' : FC x'}

theorem Ready.trace_eq (R : Ready D D' ρ b e e') : mosaicTrace x b = callerTrace x.2.1 e :=
  P874.requestTrace_eq R.here

theorem Ready.trace_eq' (R : Ready D D' ρ b e e') : mosaicTrace x' b = callerTrace x'.2.1 e' :=
  P874.requestTrace_eq R.there

theorem Ready.events (R : Ready D D' ρ b e e') :
    List.Forall₂ (EventLift D D' ρ) (mosaicTrace x b) (mosaicTrace x' b) := by
  rw [R.trace_eq, R.trace_eq']; exact R.trace

theorem Ready.start (R : Ready D D' ρ b e e') (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) :
    StateLift D D' ρ φ (P874.start x e) (P874.start x' e') := by
  refine ⟨R.pair.lift.disk, ?_⟩
  have h2 : (e'.target x'.2.1).getD e'.active = φ ((e.target x.2.1).getD e.active) := by
    rw [R.pair.lift.target ht hφ R.pair.valid R.pair.valid', R.pair.lift.active hφ R.pair.valid R.pos]
    cases e.target x.2.1 <;> rfl
  unfold P874.start
  dsimp only
  rw [h2, lab_map hφ R.pair.lift.disk.boundary, R.pair.lift.source, P659.idxOf_map_perm,
    P659.frameAt_map (by rw [boundary_length]; exact R.pos)]

theorem Ready.state (R : Ready D D' ρ b e e') (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (j : ℕ) :
    Option.Rel (StateLift D D' ρ φ) (mosaicState x b j) (mosaicState x' b j) := by
  rw [P874.requestState_eq R.here, P874.requestState_eq R.there]
  unfold P874.stateAt
  split_ifs with hj
  · exact .some (R.start ht hφ)
  · have := P659.forall₂_get R.events (j-1)
    cases h1 : (mosaicTrace x b)[j-1]? <;> cases h2 : (mosaicTrace x' b)[j-1]? <;> rw [h1, h2] at this <;> cases this
    · exact .none
    · rename_i h; exact .some (after_lift hφ h)

/-- Corresponding events, with everything which is known about them. -/
structure Step (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (φ : Equiv.Perm ℕ)
    (y : PeelState (ST1.representative x.2.1.1.1)) (y' : PeelState (ST1.representative x'.2.1.1.1)) (a a') : Prop where
  state : StateLift D D' ρ φ y y'
  event : EventLift D D' ρ a a'
  peel : IsPeelEvent x.2.1 y a
  peel' : IsPeelEvent x'.2.1 y' a'
  loc : P659.Located y.disk
  loc' : P659.Located y'.disk
  clear : Clear D y a

theorem Ready.step (R : Ready D D' ρ b e e') (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {j : ℕ} {a}
    (ha : (mosaicTrace x b)[j]? = some a) : ∃ a' y y', (mosaicTrace x' b)[j]? = some a' ∧
      mosaicState x b j = some y ∧ mosaicState x' b j = some y' ∧ Step D D' ρ φ y y' a a' := by
  have h1 := P659.forall₂_get R.events j
  rw [ha] at h1
  cases ha' : (mosaicTrace x' b)[j]? with
  | none => rw [ha'] at h1; cases h1
  | some a' =>
    rw [ha'] at h1
    have h1 : EventLift D D' ρ a a' := by cases h1; assumption
    have g1 := ha
    have g2 := ha'
    rw [R.trace_eq] at g1
    rw [R.trace_eq'] at g2
    obtain ⟨y, h2, h3, h4, h5⟩ := caller_at D R.pair.valid R.pair.loc g1
    obtain ⟨y', k2, k3, k4, -⟩ := caller_at D' R.pair.valid' R.pair.loc' g2
    have e1 : mosaicState x b j = some y := by rw [P874.requestState_eq R.here, R.trace_eq]; exact h2
    have e2 : mosaicState x' b j = some y' := by rw [P874.requestState_eq R.there, R.trace_eq']; exact k2
    have h6 := R.state ht hφ j
    rw [e1, e2] at h6
    refine ⟨a', y, y', rfl, e1, e2, ⟨?_, h1, h3, k3, h4, k4, h5 R.st⟩⟩
    cases h6; assumption

theorem Ready.jumps (R : Ready D D' ρ b e e') (P : ℝ) (ε : ℚ) (f : Bool) :
    mosaicJumpIndices x' b P ε f = mosaicJumpIndices x b P ε f := by
  unfold mosaicJumpIndices
  rw [R.events.length_eq]
  refine List.filter_congr fun i _ => ?_
  rw [P1616.palm_steps R.events]

theorem Ready.requestStep (R : Ready D D' ρ b e e') (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (t : MosaicTime) :
    requestStep x' P q m b t = requestStep x P q m b t := by
  have h : ∀ i, designatedStep x' P q m b i = designatedStep x P q m b i := by
    intro i
    unfold designatedStep
    dsimp only
    split
    · split_ifs with hb
      · subst hb; rw [R.jumps]
      · rfl
    · split_ifs with hb
      · subst hb; rw [R.jumps]
      · rfl
    · split_ifs with hb
      · subst hb; rw [R.jumps]
      · rfl
    · rfl
  unfold I01.requestStep
  cases t <;> simp only [h, R.events.length_eq]
end

end CriticalFK.P1618
