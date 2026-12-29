import CriticalFK.P1746Geometry
import CriticalFK.P548Metric
import CriticalFK.P1437
import CriticalFK.P213Field

/-! P1746: the metric of an ordinary extraction inside a shell is the weight of the label times the metric of the fields
which the trial reads (restriction, similarity with charge two, height). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1746
open I01 P546 P02

/-- The chart of the shell c, as it stands in `zoomPair`. -/
def chart (c : S15.GridCode) (w : ℂ) : ℂ := (actualShell c).center + (actualShell c).radius * w

theorem chart_sub (c : S15.GridCode) (w : ℂ) :
    (chart c w - (actualShell c).center) / ((actualShell c).radius : ℂ) = w := by
  have h : ((actualShell c).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos c).ne'
  unfold chart; field_simp; ring

theorem chart_back (c : S15.GridCode) (z : ℂ) :
    chart c ((z - (actualShell c).center) / ((actualShell c).radius : ℂ)) = z := by
  have h : ((actualShell c).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos c).ne'
  unfold chart; field_simp; ring

theorem chart_dist (c : S15.GridCode) (u v : ℂ) : dist (chart c u) (chart c v) = (actualShell c).radius * dist u v := by
  have h : chart c u - chart c v = ((actualShell c).radius : ℂ) * (u - v) := by unfold chart; ring
  rw [dist_eq_norm, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radius_pos c).le, dist_eq_norm]

theorem chart_center (c : S15.GridCode) (u : ℂ) :
    dist (chart c u) (actualShell c).center = (actualShell c).radius * ‖u‖ := by
  have h : (actualShell c).center = chart c 0 := by simp [chart]
  rw [h, chart_dist, dist_zero_right]

/-- The window U in the place of the shell c. -/
def placed (c : S15.GridCode) (U : Window) : Window :=
  ⟨(fun z => (z - (actualShell c).center) / ((actualShell c).radius : ℂ)) ⁻¹' (U : Set ℂ),
    U.isOpen.preimage (by fun_prop)⟩

theorem mem_placed {c : S15.GridCode} {U : Window} {w : ℂ} : chart c w ∈ (placed c U : Set ℂ) ↔ w ∈ (U : Set ℂ) := by
  change (chart c w - _) / _ ∈ (U : Set ℂ) ↔ _
  rw [chart_sub]

theorem chart_onto (c : S15.GridCode) (U : Window) :
    SupercriticalConformalCovariance.IsConformalBijection (chart c) U (placed c U) :=
  ⟨by unfold chart; fun_prop, fun _ hw => mem_placed.2 hw,
    fun u _ v _ h => by rw [← chart_sub c u, h, chart_sub], fun z hz => ⟨_, hz, chart_back c z⟩⟩

theorem chart_conf (c : S15.GridCode) (U V : Window) (h : ∀ w ∈ (U : Set ℂ), chart c w ∈ (V : Set ℂ)) :
    MoT.Conf (chart c) U V :=
  ⟨by unfold chart; fun_prop, fun u _ v _ h => by rw [← chart_sub c u, h, chart_sub], h⟩

theorem chg_chart (c : S15.GridCode) (U : Window) (h : Fld (placed c U)) :
    MoT.chg 2 U (chart c) h = shift (MoT.S03F1.comp U (chart c) h) (2 * Real.log (actualShell c).radius) := by
  have hd (z : ℂ) : deriv (chart c) z = ((actualShell c).radius : ℂ) := by
    have h := ((hasDerivAt_id z).const_mul ((actualShell c).radius : ℂ)).const_add (actualShell c).center
    rw [mul_one] at h
    exact h.deriv
  have e : MoT.corr 2 (chart c) = fun _ => 2 * Real.log (actualShell c).radius := by
    funext z
    rw [MoT.corr, hd, Complex.norm_real, Real.norm_of_nonneg (radius_pos c).le]
    norm_num [MoT.Q, QuantumZipper.Qc]
  rw [MoT.chg, e]
  exact P213.pullAdd_const (chart_onto c U) _ h

theorem shift_shift' {U : Window} (h : Fld U) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  apply DFunLike.ext
  intro φ
  simp only [shift_apply]; ring

/-- What the trial reads in the smaller window U. -/
theorem trial_field (c : S15.GridCode) {U : Window} (hU : U ≤ trialWindow) (H : PlaneField) (t : ℝ)
    (J : S10.AuxiliaryField) :
    restrictField U (trialPair c (shift H t, J)).1 =
      shift (MoT.chg 2 U (chart c) (restrictField (placed c U) H)) (t + (actualShell c).label * Real.log 2) := by
  have hT : MoT.Conf (chart c) trialWindow ⊤ := chart_conf c _ _ fun _ _ => trivial
  have hUT : MoT.Conf (chart c) U ⊤ := chart_conf c _ _ fun _ _ => trivial
  have h1 : (trialPair c (shift H t, J)).1 = shift (MoT.S03F1.comp trialWindow (chart c) (shift H t))
      (2 * Real.log (actualShell c).radius + (actualShell c).label * Real.log 2) := rfl
  rw [h1, restrictField_shift_general hU, P53.rest_comp hT hU, P53.comp_shift hUT, chg_chart,
    MoT.S03S2.comp_rest (MoT.ConfOnto.conf (chart_onto c U)) le_top, shift_shift', shift_shift']
  congr 1; ring

theorem weight_eq (ξ : ℝ) (i : ℤ) : S18.weight ξ i * Real.exp (ξ * (i * Real.log 2)) = 1 := by
  rw [S18.weight, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  convert Real.exp_zero using 2; ring

theorem weight_pos (ξ : ℝ) (i : ℤ) : 0 < S18.weight ξ i := by unfold S18.weight; positivity

/-- The metric of the extraction inside the shell c. -/
theorem shell_metric {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (c : S15.GridCode) {U : Window} (hU : U ≤ trialWindow)
    (hO : (placed c U : Set ℂ) ⊆ prototypeChart.1) :
    ∀ᵐ ω ∂x.law, ∀ (J : S10.AuxiliaryField) (u v : U),
      internalDistance (x.metric ξ D ω) {z | z.1 ∈ (placed c U : Set ℂ)}
          ⟨chart c u, hO (mem_placed.2 u.2)⟩ ⟨chart c v, hO (mem_placed.2 v.2)⟩ =
        ENNReal.ofReal (S18.weight ξ.val (actualShell c).label) *
          S02.localMetric ξ D U (restrictField U (trialPair c (x.field ω, J)).1) (u, v) := by
  have hL := P02.L2_10_of.2 ξ D hD
  have hac := locallyAC_restrict (ST2.Pcrit : Measure ST2.State) _
    (P46.sampledPlane_locallyAC P02.L2_10_of P1437.sphere_area_input) (V := placed c U) hO
  have hcov := proposition_2_14 ξ D hD _ hL.1 U (placed c U) (chart c) (chart_onto c U) _ _ hac
  filter_upwards [state_ae hx hcov, P548.ordinary_metric P1437.sphere_area_input hD hx hO] with ω h1 h2 J u v
  have hO' : placed c U ≤ S01.sampledPlaneWindow := hO
  have h3 := h1 u v
  rw [confPullbackField_eq_chg, restrictField_restrict hO' le_top] at h3
  refine (h2.2 ⟨chart c u, mem_placed.2 u.2⟩ ⟨chart c v, mem_placed.2 v.2⟩).trans ?_
  rw [OrdinaryData.field, trial_field c hU, restrictField_shift_general le_top, hL.1.homogeneous, hL.1.homogeneous, h3,
    ← mul_assoc, ← ENNReal.ofReal_mul (weight_pos _ _).le]
  congr 2
  rw [mul_add, Real.exp_add, mul_comm (Real.exp _), ← mul_assoc, weight_eq, one_mul]

end CriticalFK.P1746
