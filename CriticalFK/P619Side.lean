import CriticalFK.P619Core
import CriticalFK.P619Area

/-! P619: the two sides of a cut, read from the field, the log-radius and the shape. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08
open ST3 (LoopCollection Loop loopInterior)
open S04 (boundaryCircle)

/-- `r` is a valid cut. -/
abbrev Hole (r : Rec deletedPlane) : Prop := LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core

theorem ring_closed : ring 0 ∪ boundaryCircle ⊆ closedBall (0 : ℂ) 1 := fun u hu => by
  rcases hu with hu | hu
  · exact ball_subset_closedBall (ring_ball hu)
  · rw [mem_closedBall_zero_iff]; exact (show ‖u‖ = 1 from hu).le

/-- The Riemann map with its boundary values is a chart of the inside. -/
theorem loop_ring {L : Loop} (h : Fine L) : ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedBall 0 1) ∧ InjOn ψ (closedBall 0 1) ∧
    DifferentiableOn ℂ ψ (ball 0 1) ∧ ψ 0 = 0 ∧ ψ '' sphere 0 1 = flat L.trace ∧ RingChart 0 (inside L) (flat L.trace) (ψ 1) ψ ∧
    ∀ a : ChainShape, a.1 = normalizedMap L → EqOn (S49.seamChart (logRadius L) a) ψ (ring 0) := by
  obtain ⟨ψ, hc, hi, hd, hz, hb, hS, he, hr⟩ := loop_chart h
  refine ⟨ψ, hc, hi, hd, hz, hS, ⟨by norm_num, hd.mono ring_ball, hc.mono ring_closed, hi.mono ring_closed, ?_, ?_, rfl⟩, fun a ha u hu => ?_⟩
  · rw [P615.ring_zero, (hi.mono ball_subset_closedBall).image_diff_subset (by simp), hb, image_singleton, hz]; rfl
  · rw [P615.circle_eq, hS]
  · rw [seam_eq hr ha, he (ring_ball hu)]

variable {r : Rec deletedPlane}

theorem inside_sub (L : Loop) : inside L ⊆ points deletedPlane := fun _ hz => MoT.S08K.mem_del.2 hz.2

/-- The chart of a cut is a turned Riemann map. -/
theorem core_chart (H : Hole r) : ∃ (ψ b : ℂ → ℂ) (c : ℂ), ContinuousOn ψ (closedBall 0 1) ∧ InjOn ψ (closedBall 0 1) ∧
    DifferentiableOn ℂ ψ (ball 0 1) ∧ ψ 0 = 0 ∧ ψ '' sphere 0 1 = flat r.1.2.trace ∧
    ‖c‖ = 1 ∧ RingChart 0 (inside r.1.2) (flat r.1.2.trace) r.2.1 b ∧ EqOn b (fun z => ψ (c * z)) (ring 0) ∧
    (S41.area 2 r.core.1).map b = (S41.area 2 r.1.1.1).restrict (inside r.1.2) ∧
    r.core.1 = chg 2 pWin (fun z => c * z) (chg 2 pWin (S49.seamChart (logRadius r.1.2) (readCut r.1).2.2) r.1.1.1) := by
  have hF := hole_fine H
  obtain ⟨ψ, hc, hi, hd, hz, hS, hR, he⟩ := loop_ring hF
  obtain ⟨b, hb, hI, -, hA⟩ := H.inner
  obtain ⟨c, hcn, hcb⟩ := P612.inner_chart_rotation hF.1 hF.2.2 hF.2.1 hR hb
  refine ⟨ψ, b, c, hc, hi, hd, hz, hS, hcn, hb, hcb.mono subset_union_left, hA, ?_⟩
  rw [hI, P612.inner_field_rotation (h := r.1.1.1) (p' := r.2.1) hR (inside_sub _) hcn hcb]
  congr 1
  refine S03S2.chg_congr' 2 ?_ _
  rw [P625.points_ring]
  exact fun u hu => (he (readCut r.1).2.2 rfl hu).symm

/-- **The perimeter of the inside.** -/
theorem core_perim (H : Hole r) (hT : Turns r.core.1) : perim 2 r.core.1 = ell (logRadius r.1.2) (readCut r.1).2.2 r.1.1.1 := by
  obtain ⟨ψ, b, c, -, -, -, -, -, hcn, -, -, -, he⟩ := core_chart H
  have h0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hcn]; norm_num)
  have hcn' : ‖c⁻¹‖ = 1 := by rw [norm_inv, hcn, inv_one]
  rw [← hT c⁻¹ hcn', ell]
  congr 1
  conv_lhs => rw [he]
  rw [chg_comp 2 (P612.rotation_conf hcn) (P612.rotation_conf hcn')]
  have h1 : (fun u : ℂ => c * (c⁻¹ * u)) = id := by funext u; exact mul_inv_cancel_left₀ h0 u
  have h2 := S03S2.chg_incl 2 (le_refl pWin) (chg 2 pWin (S49.seamChart (logRadius r.1.2) (readCut r.1).2.2) r.1.1.1)
  have h3 : (fun u : ℂ => c * u) ∘ (fun u => c⁻¹ * u) = id := h1
  first
    | rw [h3, h2]
    | (show chg 2 pWin (fun u : ℂ => c * (c⁻¹ * u)) _ = _; rw [h1, h2])
  refine S03S2.fext fun φ => ?_
  rw [MoT.S03F1.restrict_eval le_rfl]
  exact congrArg _ (DFunLike.ext _ _ fun z => MoT.S03F1.asTest_apply le_rfl φ z)

/-- A conformal map of the disk is at least linear, with the smallest modulus on the circle. -/
theorem lower_modulus {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (closedBall 0 1)) (hi : InjOn ψ (closedBall 0 1)) (hd : DifferentiableOn ℂ ψ (ball 0 1))
    (hz : ψ 0 = 0) {m : ℝ} (hm : 0 < m) (hS : ∀ u ∈ sphere (0 : ℂ) 1, m ≤ ‖ψ u‖) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) : m * ‖u‖ ≤ ‖ψ u‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds _ one_pos
  have hda : DifferentiableAt ℂ ψ 0 := hd.differentiableAt (isOpen_ball.mem_nhds h0)
  have q1 : ContinuousOn (dslope ψ 0) (closedBall 0 1) := (continuousOn_dslope hn).2 ⟨hc, hda⟩
  have q2 : DifferentiableOn ℂ (dslope ψ 0) (ball 0 1) := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd
  have qe : ∀ v : ℂ, v ≠ 0 → dslope ψ 0 v = v⁻¹ * ψ v := fun v hv => by
    rw [dslope_of_ne _ hv, slope_def_field, hz, sub_zero, sub_zero, div_eq_inv_mul]
  have q0 : ∀ v ∈ closedBall (0 : ℂ) 1, dslope ψ 0 v ≠ 0 := fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [dslope_same]
      exact IGBlueprint.Lib.Koebe.deriv_ne_zero hd (hi.mono ball_subset_closedBall) h0
    · rw [qe v hv0]
      refine mul_ne_zero (inv_ne_zero hv0) fun h => hv0 (hi hv (mem_closedBall_self zero_le_one) (h.trans hz.symm))
  have hD : DiffContOnCl ℂ (fun v => (dslope ψ 0 v)⁻¹) (ball 0 1) := by
    refine ⟨q2.inv fun v hv => q0 v (ball_subset_closedBall hv), ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact q1.inv₀ q0
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (C := m⁻¹) (fun v hv => by
    rw [frontier_ball _ one_ne_zero] at hv
    have hv1 : ‖v‖ = 1 := by simpa using hv
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; norm_num)
    rw [norm_inv, qe v hv0, norm_mul, norm_inv, hv1, inv_one, one_mul]
    exact inv_anti₀ hm (hS v hv)) (z := u) (by rwa [closure_ball _ one_ne_zero])
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · rw [norm_inv, qe u hu0, norm_mul, norm_inv] at hb
    have hp : 0 < ‖ψ u‖ := norm_pos_iff.2 fun h => hu0 (hi hu (mem_closedBall_self zero_le_one) (h.trans hz.symm))
    have hup : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have h3 := (inv_le_inv₀ (by positivity) hm).1 hb
    rw [inv_mul_eq_div, le_div_iff₀ hup] at h3
    exact h3

/-- **The area near the loop** lies in a slab around the log-radius. -/
theorem core_annulus (H : Hole r) {ρ : ℝ} (hρ : 0 < ρ) :
    annulus ρ r.core.1 ≤ S41.area 2 r.1.1.1 (S01.cylinderSlab (logRadius r.1.2 - loopSpan r.1.2 + Real.log ρ) (logRadius r.1.2 + loopSpan r.1.2)) := by
  have hF := hole_fine H
  obtain ⟨ψ, b, c, hc, hi, hd, hz, hS, hcn, hb, hcb, hA, -⟩ := core_chart H
  set t := logRadius r.1.2
  set w := loopSpan r.1.2
  have hmS : MeasurableSet (S01.cylinderSlab (t - w + Real.log ρ) (t + w)) := P44.measurableSet_slab _ _
  have hbm : AEMeasurable b (S41.area 2 r.core.1) := P617.area_aemeasurable _ (by rw [P625.points_ring]; exact hb.cont.mono subset_union_left)
  have h1 : annulus ρ r.core.1 ≤ S41.area 2 r.core.1 (b ⁻¹' S01.cylinderSlab (t - w + Real.log ρ) (t + w)) := by
    have h0 : ∀ᵐ u ∂S41.area 2 r.core.1, u ∈ points pWin := ae_iff.2 (P617.area_supported _)
    refine measure_mono_ae ?_
    filter_upwards [h0] with u hu hρu
    rw [P625.points_ring] at hu
    have hρu : ρ < ‖u‖ := hρu
    have hin : b u ∈ inside r.1.2 := hb.image ▸ mem_image_of_mem b hu
    have hb0 : b u ≠ 0 := hin.2
    have hbp : 0 < ‖b u‖ := norm_pos_iff.2 hb0
    refine ⟨hb0, ?_, ?_⟩
    · have hS' : ∀ v ∈ sphere (0 : ℂ) 1, Real.exp (t - w) ≤ ‖ψ v‖ := fun v hv => by
        have h3 : ψ v ∈ flat r.1.2.trace := hS ▸ mem_image_of_mem ψ hv
        obtain ⟨h4, h5⟩ := P170.span_bound hF.2.1 hF.2.2 h3
        rw [← Real.le_log_iff_exp_le (norm_pos_iff.2 h4)]
        linarith [(abs_le.1 h5).1]
      have hcu : c * u ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, norm_mul, hcn, one_mul]; exact hu.2.le
      have h6 := lower_modulus hc hi hd hz (Real.exp_pos _) hS' hcu
      have h9 : b u = ψ (c * u) := hcb hu
      rw [norm_mul, hcn, one_mul, ← h9] at h6
      have h7 : Real.exp (t - w + Real.log ρ) ≤ ‖b u‖ := by
        rw [Real.exp_add, Real.exp_log hρ]
        exact (mul_le_mul_of_nonneg_left hρu.le (Real.exp_pos _).le).trans h6
      exact (Real.le_log_iff_exp_le hbp).2 h7
    · refine le_of_forall_gt_imp_ge_of_dense fun v hv => ?_
      have h8 := P170.inner_subset_disc hF.2.1 hF.2.2 hv hin.1
      exact ((Real.log_lt_iff_lt_exp hbp).2 (P170.mem_disc.1 h8)).le
  refine h1.trans ?_
  rw [← Measure.map_apply_of_aemeasurable hbm hmS, hA]
  exact Measure.restrict_apply_le _ _

/-- The inside contains the disk below the span. -/
theorem core_mass (H : Hole r) {S : Set ℂ} (hS : ∀ z ∈ S, z ≠ 0 ∧ ‖z‖ < Real.exp (logRadius r.1.2 - loopSpan r.1.2)) :
    S41.area 2 r.1.1.1 S ≤ mass 2 r.core.1 := by
  have hF := hole_fine H
  rw [(P617.sphere_side_masses H).2]
  exact measure_mono fun z hz => ⟨P170.disc_subset_inner hF.2.1 hF.2.2 (P170.mem_disc.2 (hS z hz).2), (hS z hz).1⟩

/-- The outside contains the plane above the span. -/
theorem rim_mass (H : Hole r) {S : Set ℂ} (hS : ∀ z ∈ S, z ≠ 0 ∧ Real.exp (logRadius r.1.2 + loopSpan r.1.2) < ‖z‖) :
    S41.area 2 r.1.1.1 S ≤ mass 2 r.rim.core.1 := by
  have hF := hole_fine H
  rw [(P617.sphere_side_masses H).1]
  exact measure_mono fun z hz => ⟨MoT.S08K.mem_del.2 (hS z hz).1, P170.compl_outer_subset hF.2.1 hF.2.2 (hS z hz).2⟩

theorem sides_le (H : Hole r) : mass 2 r.core.1 ≤ mass 2 r.1.1.1 ∧ mass 2 r.rim.core.1 ≤ mass 2 r.1.1.1 := by
  rw [(P617.sphere_side_masses H).1, (P617.sphere_side_masses H).2]
  exact ⟨measure_mono (subset_univ _), measure_mono (subset_univ _)⟩

end CriticalFK.P619
