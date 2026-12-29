import CriticalFK.P1175Plan
import CriticalFK.P874Split

/-! P1350: two finite traces with the same steps and corresponding start frames correspond state by state.
No agreement of the coins is needed, since the steps are already equal. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1350
open I01 S03 S08 S48 ST1 P656 P1175 P660

section Pieces
variable {n m : ℕ+} {M : Decorated n} {N : Decorated m} {R : TutteSide M → TutteSide N → Prop}

theorem pieces {T : Filling} {D : EmbeddedDisk M} {E : EmbeddedDisk N}
    {f : DiskDart D.filling.2 → DiskDart T.2} {g : DiskDart E.filling.2 → DiskDart T.2}
    (hp : (⟨D.filling, f⟩ : Piece T) = ⟨E.filling, g⟩)
    {F : DiskDart T.2 → TutteSide M} {G : DiskDart T.2 → TutteSide N} (hFG : ∀ a, R (F a) (G a))
    (hD : ∀ a, F (f a) = D.dart a) (hE : ∀ a, G (g a) = E.dart a) : P659.DiskRel R D E := by
  rcases D with ⟨D, d, t, b⟩; rcases E with ⟨E, e, u, c⟩
  dsimp only at hp hD hE
  have hDE : D = E := congrArg Piece.filling hp
  subst E
  have hfg : f = g := by cases hp; rfl
  refine ⟨rfl, fun a => ?_⟩
  change R (d a) (e a)
  rw [← hD, ← hE, ← hfg]
  exact hFG _

end Pieces

section Events
variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}
  {R : TutteSide (representative x.1.1) → TutteSide (representative y.1.1) → Prop} {φ : Equiv.Perm ℕ}

/-- One step: equal steps at corresponding states have corresponding pieces. -/
theorem event_match (hn : ∀ s s', R s s' → sideNumber s' = φ (sideNumber s))
    {z z'} (h : StateMatch R φ z z') {a a'} (ha : IsPeelEvent x z a) (ha' : IsPeelEvent y z' a')
    (hs : a.step = a'.step) :
    P659.DiskRel R a.child a'.child ∧ StateMatch R φ a.after a'.after := by
  obtain ⟨D, r, hr⟩ := valid_rooted ha.1
  obtain ⟨hf, hd⟩ := h.1
  obtain ⟨r', hr', he⟩ := P659.rooted_transfer hf (P659.DiskRel.boundary hn ⟨hf, hd⟩) hr
  have hr2 : Rooted z' D r' := by
    change Rooted ⟨z'.disk, z'.frame⟩ D r'
    rw [h.2]; exact hr'
  have hrr : ∀ b, R (z.disk.dart (r b)) (z'.disk.dart (r' b)) := fun b => by rw [he]; exact hd (r b)
  obtain ⟨f, g, hraw, h1, h2⟩ := P659.event_raw hr ha
  obtain ⟨f', g', hraw', h1', h2'⟩ := P659.event_raw hr2 ha'
  rw [← hs] at hraw'
  obtain ⟨hc, hR⟩ := hraw.unique hraw'
  have hrest := pieces hR hrr h2 h2'
  refine ⟨pieces hc hrr h1 h1', hrest, ?_⟩
  apply P659.valid_frame_transport ha.2.1 ha'.2.1 φ (hrest.boundary hn)
  · rw [applySlot_target ha'.2.2.1, applySlot_target ha.2.2.1, h.2]; rfl
  · have e1 := ha.2.2.2.1
    have e2 := ha'.2.2.2.1
    rw [h.2, P659.frameMap_lengths, ← hs, e1] at e2
    exact (Option.some.inj e2).symm

theorem state_succ {c : FanCaller (representative x.1.1)} (i : ℕ) :
    stateOf x c (i + 1) = ((callerTrace x c)[i]?).map (·.after) := by simp [stateOf]

theorem state_exists {c : FanCaller (representative x.1.1)} {i : ℕ} {e}
    (h : (callerTrace x c)[i]? = some e) : ∃ z, stateOf x c i = some z := by
  cases i with
  | zero => exact ⟨_, rfl⟩
  | succ i =>
    have hi := (List.getElem?_eq_some_iff.mp h).1
    rw [state_succ, List.getElem?_eq_getElem (by omega)]
    exact ⟨_, rfl⟩

/-- The induction along the two traces. -/
theorem trace_match (hn : ∀ s s', R s s' → sideNumber s' = φ (sideNumber s))
    {c : FanCaller (representative x.1.1)} {c' : FanCaller (representative y.1.1)}
    (hc : P872.Exact c.disk) (hc' : P872.Exact c'.disk) (hp : 0 < c.disk.filling.1)
    (h0 : StateMatch R φ (P872.start x c) (P872.start y c'))
    (hs : callerSteps x c = callerSteps y c') : TraceMatch x y R φ c c' := by
  refine ⟨fun i e h => state_exists h, ?_⟩
  -- the event part, for one index, from the match of the two states
  have key : ∀ i z z', stateOf x c i = some z → stateOf y c' i = some z' → StateMatch R φ z z' →
      ∀ e, (callerTrace x c)[i]? = some e → ∃ e', (callerTrace y c')[i]? = some e' ∧
        IsPeelEvent x z e ∧ IsPeelEvent y z' e' ∧ P872.Exact z.disk ∧ e.step = e'.step ∧
        P659.DiskRel R e.child e'.child ∧ StateMatch R φ e.after e'.after := by
    intro i z z' hz hz' hm e he
    have h1 : (callerSteps y c')[i]? = some e.step := by
      rw [← hs]; simp [callerSteps, he]
    obtain ⟨e', he', hstep⟩ : ∃ e', (callerTrace y c')[i]? = some e' ∧ e'.step = e.step := by
      simpa [callerSteps, List.getElem?_map] using h1
    obtain ⟨p1, p2⟩ := P872.callerTrace_step hc he hz
    obtain ⟨q1, -⟩ := P872.callerTrace_step hc' he' hz'
    obtain ⟨r1, r2⟩ := event_match hn hm p1 q1 hstep.symm
    exact ⟨e', he', p1, q1, p2, hstep.symm, r1, r2⟩
  have main : ∀ i z, stateOf x c i = some z → ∃ z', stateOf y c' i = some z' ∧
      0 < z.disk.filling.1 ∧ StateMatch R φ z z' := by
    intro i
    induction i with
    | zero =>
      intro z hz
      obtain rfl : P872.start x c = z := Option.some.inj hz
      exact ⟨P872.start y c', rfl, hp, h0⟩
    | succ i ih =>
      intro z hz
      rw [state_succ, Option.map_eq_some_iff] at hz
      obtain ⟨e, he, rfl⟩ := hz
      obtain ⟨w, hw⟩ := state_exists he
      obtain ⟨w', hw', -, hm⟩ := ih w hw
      obtain ⟨e', he', h1, -, -, -, -, h2⟩ := key i w w' hw hw' hm e he
      exact ⟨e'.after, by rw [state_succ, he']; rfl, P874.valid_pos h1.2.1, h2⟩
  intro i z hz
  obtain ⟨z', hz', h1, h2⟩ := main i z hz
  refine ⟨z', hz', h1, h2, fun e he => ?_⟩
  obtain ⟨e', a1, a2, a3, a4, a5, a6, a7⟩ := key i z z' hz hz' h2 e he
  exact ⟨e', a1, a2, a3, a4, a5, a6, a7.1⟩

end Events
end CriticalFK.P1350
