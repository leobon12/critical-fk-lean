import CriticalFK.P209Sides
import CriticalFK.P205Chart
import CriticalFK.S10DefsObservations
import IGBlueprint.Lib.N23_1Postcompose
import IGBlueprint.Lib.N46_1Band
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N74_1Full

/-! P205: the chosen charts of the sides of a valid wall and of the complement of a simple
arc have their specifications. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half holoAt_T mem_H_ne extended_comp isRegion_half')
open scoped Classical
namespace CriticalFK.P205

/-- Each designated side of a valid wall is one of the two sides of its loop. -/
theorem side_twoSides {W : Wall} (hW : W.Valid) (s : Side) :
    ∃ B, P209.TwoSides W.loop.trace (W.side s) B := by
  obtain ⟨A, B, h⟩ := P209.exists_twoSides hW.1 hW.2
  have key : ∀ {A B}, P209.TwoSides W.loop.trace A B → W.leftPoint ∈ A →
      ∃ B, P209.TwoSides W.loop.trace (W.side s) B := by
    intro A B h hA
    have h1 : W.left = A := h.compA hA
    have h2 : W.right = B := by
      unfold S10.Wall.right
      rw [h1, ← h.union, union_sdiff_left]
      exact h.disj.symm.sdiff_eq_left
    cases s
    · exact ⟨B, by show P209.TwoSides _ W.left B; rwa [h1]⟩
    · exact ⟨A, by show P209.TwoSides _ W.right A; rw [h2]; exact h.symm⟩
  rcases (h.union ▸ hW.2 : W.leftPoint ∈ A ∪ B) with h1 | h1
  · exact key h h1
  · exact key h.symm h1

/-- A side of a simple loop is a Jordan disk. -/
theorem jordan_side {a : ST3.Loop} (ha : a.IsSimple) {A B : Set Sph}
    (h : P209.TwoSides a.trace A B) : JordanDisk A := by
  obtain ⟨x, hx⟩ := h.connB.nonempty
  obtain ⟨f, hf, hfh⟩ : ∃ f : Sph ≃ₜ Sph, f x = pole ∧
      ∀ z : ℂ, f.symm (pt z) ≠ pole → Lib.SphereRiemann.HoloAt f.symm z := by
    cases x using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl, fun z _ => differentiableAt_id⟩
    | coe z => exact ⟨Lib.N23_1.observerMob z, Lib.N23_1.observerMob_pole z,
        Lib.N23_1.observerMob_symm_holo z⟩
  have hb : (a.map f).IsSimple := P38.loop_map_simple f ha
  have hbt : (a.map f).trace = f '' a.trace := P38.loop_map_trace f a
  have h2 := h.image f
  rw [← hbt] at h2
  have hpB : pole ∈ f '' B := ⟨x, hx, hf⟩
  have hp : OnePoint.infty ∉ (a.map f).trace := fun h' => h2.symm.disjA.le_bot ⟨hpB, h'⟩
  have hJ := P39.planeTrace_jordan hb hp
  have h1 := P209.twoSides_plane hJ
  have e : pt '' P39.planeTrace (a.map f) = (a.map f).trace := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      cases y using OnePoint.rec with
      | infty => exact (hp hy).elim
      | coe z => exact ⟨z, hy, rfl⟩
  rw [e] at h1
  have hBB : f '' B = insert pole (pt '' InteractingSLE.WangWu.jordanOut (P39.planeTrace (a.map f))) := by
    rw [← h2.symm.compA hpB, ← h1.symm.compA (mem_insert _ _)]
  have hAA : f '' A = pt '' InteractingSLE.WangWu.jordanIn (P39.planeTrace (a.map f)) := by
    have k : ∀ {A B}, P209.TwoSides (a.map f).trace A B → A = (a.map f).traceᶜ \ B := fun h => by
      rw [← h.union, union_sdiff_right]
      exact h.disj.sdiff_eq_left.symm
    rw [k h2, k h1, hBB]
  obtain ⟨o1, c1, b1, n1, -⟩ := InteractingSLE.WangWu.JordanSides hJ
  obtain ⟨g, hg, hgi⟩ := Lib.N46_1.jordanDisk_pt o1 ⟨n1, c1⟩ b1
    ((InteractingSLE.WangWu.frontier_jordanIn hJ).symm ▸ hJ)
  rw [← hAA] at hg
  have h3 := Lib.N23_1.extended_postcompose hg hfh
  refine ⟨_, ?_, f.symm.injective.comp_injOn hgi⟩
  rwa [← image_comp, show (f.symm : Sph → Sph) ∘ f = id from funext f.symm_apply_apply,
    image_id] at h3

theorem sideChart_spec {W : Wall} (hW : W.Valid) (s : Side) :
    Extended (sideChart W s) disc (W.side s) ∧ InjOn (sideChart W s) (closure disc) := by
  obtain ⟨B, h⟩ := side_twoSides hW s
  exact Classical.epsilon_spec (jordan_side hW.1 h)

theorem trace_closed (a : Curve) : IsClosed a.trace := Lib.N74_1Full.isCompact_trace.isClosed

theorem slitChart_spec {a : Curve} (ha : a.Simple) (hne : a.start ≠ a.finish) :
    ChordChart (slitChart a) a.traceᶜ a.finish a.start := by
  refine Classical.epsilon_spec (p := fun f => ChordChart f a.traceᶜ a.finish a.start) ?_
  have hcl : closure a.traceᶜ \ a.traceᶜ = a.trace := by
    rw [Lib.N74_1Full.closure_compl_trace ha, sdiff_compl, univ_inter]
  obtain ⟨z, hz⟩ := (Lib.N74_1Full.isConnected_compl_trace ha).nonempty
  have := Lib.N74_1Full.locallyConnectedSpace_trace ha
  refine Lib.N77_3Fin.exists_chordChart Lib.N74_1Full.isCompact_trace
    Lib.N74_1Full.isConnected_trace (Lib.N74_1Full.trace_nontrivial ha)
    (Lib.SphereRiemann.locConn_of_locallyConnectedSpace a.trace)
    ⟨z, hz, ((Lib.N74_1Full.isConnected_compl_trace ha).isPreconnected.connectedComponentIn hz).symm⟩
    ?_ ?_ hne.symm
  · rw [hcl]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · rw [hcl]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The round chart with the right value at the point `1` of the circle too. -/
def roundChart (a : Curve) : SphereMap := slitChart a ∘ T.symm

theorem T_symm_pt {z : ℂ} (hz : z ≠ 1) :
    T.symm (pt z) = pt (Complex.I * (1 + z) / (1 - z)) := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have h2 : Complex.I * (1 + z) / (1 - z) + Complex.I ≠ 0 := by
    have : Complex.I * (1 + z) / (1 - z) + Complex.I = 2 * Complex.I / (1 - z) := by
      field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h1
  rw [Homeomorph.symm_apply_eq, T_pt h2]
  congr 1
  show z = (Complex.I * (1 + z) / (1 - z) - Complex.I) / (Complex.I * (1 + z) / (1 - z) + Complex.I)
  rw [eq_div_iff h2]
  field_simp
  ring

theorem roundChart_spec {a : Curve} (ha : a.Simple) (hne : a.start ≠ a.finish) :
    Extended (roundChart a) disc a.traceᶜ := by
  refine extended_comp (slitChart_spec ha hne).1 (S := T.symm) ?_ Lib.SphereRiemann.isRegion_disc ?_
  · rw [← T_image_half, ← image_comp]
    simp
  · rintro z ⟨w, hw, hw'⟩
    have hzD : ‖z‖ < 1 := by
      rw [← OnePoint.coe_injective hw']; exact mem_ball_zero_iff.1 hw
    have hz1 : z ≠ 1 := fun h => by rw [h, norm_one] at hzD; exact lt_irrefl _ hzD
    refine ⟨_, T_symm_pt hz1, ?_⟩
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.I * (1 + z) / (1 - z)) z :=
      ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
        ((differentiableAt_const _).sub differentiableAt_id) h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz1] with y hy
    simp only [Function.comp_apply, T_symm_pt hy]; rfl

/-- The two round charts agree in the open disk. -/
theorem round_eq (a : Curve) : EqOn (slitRoundChart a) (roundChart a) disc := by
  rintro _ ⟨z, hz, rfl⟩
  have hzD : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hz1 : z ≠ 1 := fun h => by rw [h, norm_one] at hzD; exact lt_irrefl _ hzD
  unfold roundChart slitRoundChart
  rw [Function.comp_apply, Function.comp_apply, T_symm_pt hz1]
  rfl

/-- A transported sleeve only sees the chart in the open disk. -/
theorem transported_congr {f g : SphereMap} (h : EqOn f g disc) (U : Window) (θ : ℝ) (n : ℕ)
    (ψ : ℝ → ℝ) : transportedSleeve U f θ n ψ = transportedSleeve U g θ n ψ := by
  have h1 : InverseOn f disc = InverseOn g disc := by
    funext y
    unfold InverseOn
    congr 1
    funext x
    exact propext ⟨fun hx => ⟨hx.1, by rw [← h hx.1]; exact hx.2⟩,
      fun hx => ⟨hx.1, by rw [h hx.1]; exact hx.2⟩⟩
  unfold transportedSleeve
  rw [h1, h.image_eq]

end CriticalFK.P205
