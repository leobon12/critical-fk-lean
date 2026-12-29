import CriticalFK.P205Level
import CriticalFK.P209Half
import CriticalFK.P209Markov

/-! P209: the lift normalised at a wall is read near the wall. If two fields agree in an open set which
contains the wall, the two lifts agree there. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ContDiff Classical

namespace CriticalFK.P209
open S10 P205

/-- The transported sleeves lie near the boundary. -/
theorem sleeve_near {f : SphereMap} {V : Region} (hf : Extended f disc V) {U : Window}
    (hU : closure V \ V ⊆ onSphere U) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, tsupport (transportedSleeve ⊤ f θ n ψ) ⊆ points U := by
  -- the points of the disk which go outside `U` stay away from the circle
  obtain ⟨ρ₁, hρ₁, hin⟩ : ∃ ρ < (1 : ℝ), ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < 1 → f (pt w) ∈ onSphere U := by
    let C : Set ℂ := closedBall 0 1 ∩ (fun z => f (pt z)) ⁻¹' (onSphere U)ᶜ
    have hC : IsCompact C := (isCompact_closedBall 0 1).of_isClosed_subset
      ((chart_cont hf).preimage_isClosed_of_isClosed isClosed_closedBall (isOpen_onSphere U).isClosed_compl)
      inter_subset_left
    by_cases hne : C.Nonempty
    · obtain ⟨w₀, hw₀, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
      have hcl : f (pt w₀) ∈ closure V := by
        have h1 : w₀ ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hw₀.1
        have h2 := (((chart_cont hf) w₀ hw₀.1).mono ball_subset_closedBall).mem_closure_image h1
        refine closure_mono ?_ h2
        rintro _ ⟨z, hz, rfl⟩
        exact disc_in hf (mem_ball_zero_iff.1 hz)
      have hlt : ‖w₀‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw₀.1) fun h1 =>
        hw₀.2 (hU ⟨hcl, disc_out hf h1⟩)
      refine ⟨‖w₀‖, hlt, fun w h1 h2 => ?_⟩
      · by_contra hn
        exact absurd (hmax ⟨mem_closedBall_zero_iff.2 h2.le, hn⟩ : ‖w‖ ≤ ‖w₀‖) (not_le.2 h1)
    · refine ⟨0, one_pos, fun w _ h2 => ?_⟩
      by_contra hn
      exact hne ⟨w, mem_closedBall_zero_iff.2 h2.le, hn⟩
  obtain ⟨ρ, -, hρ, hfin⟩ := exists_collar hf
  have hlt : max ρ ρ₁ < 1 := max_lt hρ hρ₁
  filter_upwards [width_eventually hlt] with n hn
  let W : Window := ⟨flat V, flat_open hf.1.2.1.1⟩
  have hd : DifferentiableOn ℂ (coord f) (points W) := coord_diff hf
  have hi : InjOn (coord f) (points W) := coord_inj hf
  set χ : ℂ → ℝ := fun w => sleeveDensity n ψ (cis (-θ) * w) with hχ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := (density_smooth n hψ).comp (contDiff_const.mul contDiff_id)
  have h0 : ∀ w ∉ sleeve n, χ w = 0 := fun w hw => density_off fun h => hw (by
    simpa only [sleeve, mem_ofPred_eq, norm_cis_mul] using h)
  have hsl : ∀ w ∈ sleeve n, max ρ ρ₁ < ‖w‖ ∧ ‖w‖ < 1 := fun w hw =>
    ⟨by linarith [hw.1], by linarith [hw.2, width_pos n]⟩
  have hS : sleeve n ⊆ coord f '' points W := by
    show _ ⊆ coord f '' flat V
    rw [coord_image hf]
    intro w hw
    exact ⟨(hsl w hw).2, hfin w ((le_max_left _ _).trans_lt (hsl w hw).1) (hsl w hw).2⟩
  have hform : (fun z => if pt z ∈ f '' disc then
      sleeveDensity n ψ (cis (-θ) * coord f z) * ‖deriv (coord f) z‖ ^ 2 else 0) =
      Lib.N79_1Cmn.pull W (coord f) χ := by
    funext z
    rw [image_disc hf]
    unfold Lib.N79_1Cmn.pull
    by_cases hz : pt z ∈ V
    · rw [indicator_of_mem (show z ∈ points W from hz), ite_eq_left hz]
    · rw [indicator_of_notMem (show z ∉ points W from hz), ite_eq_right hz]
  obtain ⟨h1, h2, h3⟩ := Lib.N79_1Cmn.pull_test hd hi hχs (sleeve_compact n) h0 hS
  have h4 : ∀ z, transportedSleeve ⊤ f θ n ψ z = Lib.N79_1Cmn.pull W (coord f) χ z := by
    intro z
    rw [← hform] at h1 h2 ⊢
    exact Lib.N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun x _ => mem_univ x) z
  rw [show ⇑(transportedSleeve ⊤ f θ n ψ) = Lib.N79_1Cmn.pull W (coord f) χ from funext h4]
  refine h3.trans ?_
  rintro _ ⟨w, hw, rfl⟩
  have h5 := Lib.N79_1Cmn.back_mem (hS hw)
  have h6 := Lib.N79_1Cmn.chart_back (hS hw)
  have h7 := (coord_spec hf (show pt (Lib.N79_1Cmn.back W (coord f) w) ∈ V from h5)).2
  rw [h6] at h7
  have h8 := hin w ((le_max_right _ _).trans_lt (hsl w hw).1) (hsl w hw).2
  rw [h7] at h8
  exact (hcoe.injective.mem_set_image).1 h8

/-- **Locality of the normalised lift.** -/
theorem lift_local {J J' : AuxiliaryField} {W : Wall} (hW : W.Valid) {h k : PlaneField}
    (hh : LiftAtWall J W h) (hk : LiftAtWall J' W k) {U : Window} (hU : W.loop.trace ⊆ onSphere U)
    (hJ : localField U J = localField U J') :
    ∀ χ : PlaneTest, tsupport χ ⊆ points U → h χ = k χ := by
  have hr : 0 < commonPeriod := commonPeriod_pos
  have hne : (points U).Nonempty := by
    obtain ⟨x, hx⟩ := (simple_trace_nontrivial hW.1).nonempty
    obtain ⟨z, hz, -⟩ := hU hx
    exact ⟨z, hz⟩
  obtain ⟨ρ, hρ, -⟩ := exists_unit_test hne
  -- the two lifts differ on `U` by a constant
  have h1 : reduceField commonPeriod (restrictField U h) = reduceField commonPeriod (restrictField U k) := by
    rw [← Lib.N21_2.part_reduce hr le_top hρ, ← Lib.N21_2.part_reduce hr le_top hρ,
      show reduceField commonPeriod h = J from hh.1, show reduceField commonPeriod k = J' from hk.1]
    exact hJ
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff_window.1 h1
  have h2 : ∀ χ : PlaneTest, tsupport χ ⊆ points U → k χ = h χ + j * commonPeriod * mass χ := by
    intro χ hχ
    let χ' : Test U := testIn U χ hχ
    have e : ∀ g : PlaneField, restrictField U g χ' = g χ := fun g => by
      rw [Lib.N2_3R.restrictField_apply le_top]
      exact congrArg g (Lib.N2_3.asTest_self (U := ⊤) χ)
    have h3 := congrArg (fun T : Fld U => T χ') hj
    simp only [Lib.N21_2.shift_apply_window, e] at h3
    exact h3
  obtain ⟨hf, -⟩ := sideChart_spec hW .left
  have hcl : closure (W.side .left) \ W.side .left ⊆ onSphere U := fun x hx => by
    rw [(sides hW .left).closureA] at hx
    exact hU (hx.1.resolve_left hx.2)
  obtain ⟨ψ, hψ, hψ0⟩ := exists_angular
  have h3 := hh.2 .left 0 ψ hψ
  have h4 := hk.2 .left 0 ψ hψ
  have h5 := h3.add_const (j * commonPeriod * ∫ t, ψ t)
  have h6 := tendsto_nhds_unique (h5.congr' (by
    filter_upwards [sleeve_near hf hcl 0 hψ, mass_sleeve hf 0 hψ] with n hn hm
    rw [h2 _ hn, hm])) h4
  have h7 : (j : ℝ) * commonPeriod = 0 := by
    have : (j : ℝ) * commonPeriod * ∫ t, ψ t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hψ0
  intro χ hχ
  rw [h2 χ hχ, h7, zero_mul, add_zero]

end CriticalFK.P209
