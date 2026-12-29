import CriticalFK.P1894Spot
import CriticalFK.P1915Walls
import CriticalFK.P209NoArc

/-! P1894: a frame seen from a shell and a frame at the prototype which are alike show the same directed loops. The two parities are separated by the added field J:
its loops of parity false move to loops of parity false, and a loop of parity true never has the same points. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open I01 P557 P701 P1602 P1759
open S10 (Occurs walls ValidSystem AuxiliaryField WallSystem auxiliaryLaw SameSystem)
open S15 (GridCode)
open P1018 (mapSystem mapWall)

/-- Walls of different parity have different points. -/
theorem parities_differ (hb : S10.U6_1b) (hh : S10.U6_1h) : ∀ᵐ J ∂auxiliaryLaw, ∀ W V, Occurs (walls false J) W → Occurs (walls true J) V →
    W.loop.trace ≠ V.loop.trace := by
  filter_upwards [P209.walls_limit hb hh false, P209.walls_limit hb hh true, (hh false).1.2.2, (hh true).1.2.2] with J L0 L1 v0 v1 W V hW hV e
  obtain ⟨hWv, hWp, -⟩ := v0.1 W hW
  obtain ⟨-, hVp, -⟩ := v1.1 V hV
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ W.loop.trace, x ≠ pole := (P209.simple_trace_nontrivial hWv.1).exists_ne pole
  induction x using OnePoint.rec with
  | infty => exact hxp rfl
  | coe z =>
    have ht : P39.planeTrace W.loop = P39.planeTrace V.loop := congrArg (fun A : Set Sph => pt ⁻¹' A) e
    obtain ⟨s, t, hst⟩ := P209.data_eq hWv (L0 W hW) (L1 V hV) one_pos (show z ∈ P39.planeTrace W.loop from hx) (by rw [ht])
    exact P209.data_ne (by simpa [S10.WallParity] using hWp) (by simpa [S10.WallParity] using hVp) s t hst

/-- What is used of a frame. -/
structure Good (u : P1759.Frame) : Prop where
  added : ValidSystem false (walls false u.1.1.2)
  signed : ValidSystem false (walls false u.2.1)
  fwd : ∀ W, Occurs (walls false u.1.1.2) W → ∃ W', Occurs (walls false u.2.1) W' ∧ W'.loop.trace = W.loop.trace
  back : ∀ W', Occurs (walls false u.2.1) W' → ∃ W, Occurs (walls false u.1.1.2) W ∧ W'.loop.trace = W.loop.trace
  parity : ∀ W V, Occurs (walls false u.2.1) W → Occurs (walls true u.2.1) V → W.loop.trace ≠ V.loop.trace
  moved : ∀ c : GridCode, SameSystem (mapSystem (aff c).symm (walls false u.1.1.2)) (walls false (P1915.pull (shellShift c) ((ringAt c).radius : ℂ) u.1.1.2))

theorem comparison_cases {J : AuxiliaryField} {W : S10.Wall} (h : Occurs (S11.comparisonWalls J) W) : Occurs (walls true J) W ∨ Occurs (walls false J) W := by
  obtain ⟨n, hn⟩ := h
  unfold S11.comparisonWalls at hn
  split_ifs at hn
  · exact .inl ⟨_, hn⟩
  · exact .inr ⟨_, hn⟩

theorem comparison_of {J : AuxiliaryField} {W : S10.Wall} (h : Occurs (walls false J) W) : Occurs (S11.comparisonWalls J) W := by
  obtain ⟨n, hn⟩ := h
  refine ⟨2 * n + 1, ?_⟩
  have h1 : ¬ (2 * n + 1) % 2 = 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [S11.comparisonWalls, h1, ite_false, h2, hn]

variable {c : GridCode} {i : ℕ} {u u' : P1759.Frame}

theorem field_moved (h : FrameAlike c i u u') : u'.1.1.2 = P1915.pull (shellShift c) ((ringAt c).radius : ℂ) u.1.1.2 := h.1.2.1

/-- A loop near the shell goes to a loop at the prototype, with its direction. -/
theorem forward (g : Good u) (g' : Good u') (h : FrameAlike c i u u') {W : S10.Wall} (hW : Occurs (walls false u.2.1) W) :
    ∃ X, Occurs (walls false u'.2.1) X ∧ X.loop.trace = (aff c).symm '' W.loop.trace ∧ (pole ∈ X.left ↔ pole ∈ W.left) := by
  obtain ⟨Y, hY, e⟩ := g.back W hW
  obtain ⟨Z, hZ, e2⟩ := (g.moved c).1 _ ((P1206.occurs_map _).2 ⟨Y, hY, rfl⟩)
  rw [← field_moved h] at hZ
  obtain ⟨X, hX, e3⟩ := g'.fwd Z hZ
  have e4 : X.loop.trace = (aff c).symm '' W.loop.trace := by rw [e3, ← congrArg ST3.Loop.trace e2.1, map_trace, e]
  refine ⟨X, hX, e4, ?_⟩
  obtain ⟨V, hV, t1, t2⟩ := h.2.1 W (comparison_of hW)
  rw [← aff_eq] at t1 t2
  have e5 : V.loop.trace = (aff c).symm '' W.loop.trace := by
    rw [← t1, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have hVX : V = X := by
    rcases comparison_cases hV with h1 | h1
    · exact absurd (e4.trans e5.symm) (g'.parity X V hX h1)
    · exact wall_unique g'.signed h1 hX (e5.trans e4.symm)
  subst hVX
  rw [← t2]
  exact ⟨fun h1 => ⟨pole, h1, rfl⟩, fun ⟨x, hx, h1⟩ => (show x = pole from (aff c).injective (h1.trans (show pole = aff c pole from rfl))) ▸ hx⟩

theorem backward (g : Good u) (g' : Good u') (h : FrameAlike c i u u') {X : S10.Wall} (hX : Occurs (walls false u'.2.1) X) :
    ∃ W, Occurs (walls false u.2.1) W ∧ X.loop.trace = (aff c).symm '' W.loop.trace := by
  obtain ⟨Z, hZ, e⟩ := g'.back X hX
  rw [field_moved h] at hZ
  obtain ⟨_, hY, e2⟩ := (g.moved c).2 Z hZ
  obtain ⟨Y, hY', rfl⟩ := (P1206.occurs_map _).1 hY
  obtain ⟨W, hW, e3⟩ := g.fwd Y hY'
  exact ⟨W, hW, by rw [e, ← congrArg ST3.Loop.trace e2.1, map_trace, e3]⟩

/-- **Frames which are alike show the same directed loops.** -/
theorem alike_directed (g : Good u) (g' : Good u') (h : FrameAlike c i u u') : Directed protoWindow (sys (.shell c) u.2.1) (sys .proto u'.2.1) := by
  have tr : ∀ X : S10.Wall, (mapWall (seen .proto) X).loop.trace = X.loop.trace := fun X => by rw [map_trace]; exact image_id _
  refine ⟨⟨fun A hA _ => ?_, fun B hB _ => ?_⟩, fun A B hA hB e _ => ?_⟩
  · obtain ⟨W, hW, rfl⟩ := (P1206.occurs_map _).1 hA
    obtain ⟨X, hX, e, -⟩ := forward g g' h hW
    exact ⟨_, (P1206.occurs_map _).2 ⟨X, hX, rfl⟩, by rw [tr, map_trace, e]; rfl⟩
  · obtain ⟨X, hX, rfl⟩ := (P1206.occurs_map _).1 hB
    obtain ⟨W, hW, e⟩ := backward g g' h hX
    exact ⟨_, (P1206.occurs_map _).2 ⟨W, hW, rfl⟩, by rw [tr, map_trace, e]; rfl⟩
  · obtain ⟨W, hW, rfl⟩ := (P1206.occurs_map _).1 hA
    obtain ⟨X, hX, rfl⟩ := (P1206.occurs_map _).1 hB
    obtain ⟨X', hX', e', hp⟩ := forward g g' h hW
    rw [tr, map_trace] at e
    obtain rfl : X = X' := wall_unique g'.signed hX hX' (e.symm.trans e'.symm)
    rw [map_left _ (g.signed.1 W hW).1, map_left _ (g'.signed.1 X hX).1, hp]

end CriticalFK.P1894
