import CriticalFK.P2132Plan
import CriticalFK.P2129Slice

/-! P2226: `P2132.Gap3` (whose loop). A flag on the rim of a sweep is used up by one step of the sweep. Its base is still a dart of the disk after the sweep, so the flag does not lie in
the child of this step, but on its ring (`rim_ring`). A ring is closed under the steps of the loop (`stay`), and the sweep uses up the whole ring (`ring_used`); so every flag of the
loop has a place in the sweep (`loop_in`). A flag has places in one piece only (`P2129.held_apart`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2226
open I01 S03 P1856 P2051 P872 P2045 P2129
open P865 (request_eq)

section ring
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {φ : Fin r.length → Bool → ST1.Flag n}

/-- One step of the loop goes over the seam or over the link. -/
theorem step_cases {t u : ST1.Flag n} (h : (ST1.interfaceGraph M.1.val M.2).Adj t u) : u = ST1.across M.1.val 1 t ∨ u = seam M t := by
  rcases h.2 with (h | h) | (h | h)
  · exact .inl h.symm
  · exact .inr h.symm
  · exact .inl (by rw [← h, P70.across_involutive])
  · exact .inr (by rw [show t = seam M u from h.symm, P70.seam_involutive])

/-- **A ring is a whole loop**: the loop of a flag of the ring stays in the ring. -/
theorem stay (R : Ringed r φ) {t u : ST1.Flag n} (h : (ST1.interfaceGraph M.1.val M.2).Reachable t u) : (∃ i b, t = φ i b) → ∃ i b, u = φ i b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact id
  | cons h w ih =>
    rintro ⟨i, b, rfl⟩
    refine ih ?_
    rcases step_cases h with rfl | rfl
    · cases b
      · exact ⟨_, _, R.prev i⟩
      · exact ⟨_, _, R.next i⟩
    · exact ⟨i, !b, (R.half i b).symm⟩
end ring

section step
variable {x : PalmSample} {n : S12.Address} {l : ℕ} {z : PeelState (mp x)} {e : Ev x}

/-- A step uses up all flags of its ring. -/
theorem ring_used (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) {s runs} (hs : e.step = .face s runs)
    {φ} (R : Ringed (facePanel x.2.1 z e) φ) (i b) : .inl (φ i b) ∈ P872.At x n l := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨z', hz', -, -, sp, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨b', hb'⟩ := R.flag i
  have ht : triangleOf (mp x) (φ i b) = triangleOf (mp x) (φ i b') := by
    rcases Bool.eq_or_eq_not b b' with rfl | rfl
    · rfl
    · rw [R.half]; exact P70.triangleOf_seam _ _
  have h1 : range (ST1.flagInclusion (mp x).1.val (φ i b)) ⊆ exposedOperation x.2.1 z e := by
    unfold exposedOperation; rw [hs]
    exact (P1312.slice_flag (Nat.zero_le _) (panel_bound hs i) hb' ht).trans subset_union_left
  obtain ⟨h2, h3⟩ := sp.ring _ (h1 ⟨P874.centre, rfl⟩)
  exact ⟨z, e, hz, he, h2, fun h => h3 (.inr h)⟩

/-- A flag which a step uses up, with a base which is there after the step, lies on the ring of the step. -/
theorem rim_ring {t} (h : .inl t ∈ P872.At x n l) (hb : ∀ e : Ev x, (mosaicTrace x n)[l]? = some e → bs (mp x) t ∈ range e.after.disk.dart) :
    ∃ z e s runs φ, mosaicState x n l = some z ∧ (mosaicTrace x n)[l]? = some e ∧ e.step = .face s runs ∧ Ringed (facePanel x.2.1 z e) φ ∧ ∃ i b, t = φ i b := by
  obtain ⟨z, e, hz, he, h1, h2⟩ := h
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨z', hz', hv, hx, sp, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, -, g⟩ := P874.event_cover hx.good hv
  rcases g t h1 with h3 | h3 | ⟨⟨s, runs, hs⟩, h3⟩
  · exact absurd (hb e he) (disjoint_left.1 sp.disj (base_mem (child_exact he) h3))
  · exact absurd h3 h2
  · obtain ⟨φ, R⟩ := face_ringed hx hv hs
    obtain ⟨i, u, hu, ht⟩ := P874.slice_flag (h3 ⟨P874.centre, rfl⟩)
    obtain ⟨b, hb⟩ := R.flag i
    cases hu.symm.trans hb
    exact ⟨z, e, s, runs, φ, hz, he, hs, R, i, R.twin (triangle_pair ht.symm)⟩
end step

section scene
variable {S : Scene}

/-- **The loop of a flag on the rim of a sweep stays in the sweep.** -/
theorem loop_in (hF : S.Fit) {q : ℕ × ℕ} {p : ℕ} {t u : Fl S} (hs : P2132.IsSweep S q.1) (h : P2132.At S q p t) (hu : P2132.Same S t u) :
    ∃ a : Spot, a.1 = q.1 ∧ S.flag a = some u := by
  obtain ⟨n, a, b, hr⟩ := hs
  obtain ⟨i, H⟩ := num_of_request hr
  obtain ⟨z, w, W⟩ := H.swept hF
  obtain ⟨h1, h2⟩ := h
  -- the base is on the boundary after the sweep
  have h3 : (label S t,p) ∈ port S q.1 true q.2 := by
    rw [H.ports, ite_eq_left rfl]
    unfold P2051.rim at h2
    simpa only [H.piece, Option.map_some, Option.getD_some, request_eq] using h2
  have hw : bs S.map t ∈ range w.disk.dart := by
    obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (label_on W.after W.alive ((W.out _ _ _).1 h3).2.1)
    exact ⟨d, P656.sideNumber_injective hd⟩
  -- the step which uses up t
  obtain ⟨l, l1, l2, h4⟩ := H.side_cons hF (by simp) ((H.place t).1 h1)
  obtain ⟨y, e, s, runs, φ, hy, he, hs, R, hi⟩ := rim_ring h4 fun e he => by
    obtain ⟨c, hc⟩ := P1118.caller_of_trace he
    obtain ⟨-, -, -, -, -, h5⟩ := step_data hc he
    exact (state_anti hc l2 h5 W.after).2 hw
  obtain ⟨j, b', rfl⟩ := stay R hu hi
  exact (H.place _).2 (H.cons_side hF (.inl ⟨n, a, b, rfl⟩) ⟨l, l1, l2, ring_used hy he hs R j b'⟩)

/-- A sweep has no loop in common with the rim of another piece. -/
theorem sweep_alone (hF : S.Fit) {q q' : ℕ × ℕ} {p p' : ℕ} {t t' : Fl S} (hs : P2132.IsSweep S q.1) (h : P2132.At S q p t) (h' : P2132.At S q' p' t')
    (hu : P2132.Same S t t') : q.1 = q'.1 := by
  obtain ⟨a, ha, h1⟩ := loop_in hF hs h hu
  obtain ⟨c, hc, h2⟩ := h'.1
  rw [← ha, ← hc]; exact held_apart hF a c t' h1 h2

/-- `P2132.Owners` for every scene which fits. -/
theorem owners (hF : S.Fit) : P2132.Owners S := by
  intro q q' p p' t t' h h' hu hne
  exact ⟨(P2132.kind_of h).resolve_right fun hs => hne (sweep_alone hF hs h h' hu),
    (P2132.kind_of h').resolve_right fun hs => hne (sweep_alone hF hs h' h hu.symm).symm⟩
end scene

/-- **`P2132.Gap3`.** -/
theorem Gap3_of : CriticalFK.P2132.Gap3 := fun _ _ hF _ => owners hF

end CriticalFK.P2226
#print axioms CriticalFK.P2226.Gap3_of
