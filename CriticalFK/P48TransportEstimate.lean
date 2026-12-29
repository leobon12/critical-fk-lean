import CriticalFK.P48ChartStretch
import CriticalFK.P48RoundChangeVariables
import CriticalFK.P48HOneSmoothLinear

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem sphereHOne_norm_sq (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    ‖sphereHOne g‖ ^ 2 = ∫ z, ‖sphereFunctionJet g z‖ ^ 2 := by
  rw [← Submodule.norm_coe, sphereHOne_coe hg, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sphereFunctionJetLp_coe g hg] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

theorem sphereFunctionJet_sq_integrable (g : Sphere → ℝ) (hg : SmoothSphereFunction g) :
    Integrable (fun z => ‖sphereFunctionJet g z‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm
    (sphereFunctionJet_continuous g hg).aestronglyMeasurable).mp
    (smoothSphereFunction_jet_memLp g hg)

theorem composed_gradient_le {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    {g : Sphere → ℝ} (hg : SmoothSphereFunction g) {z : ℂ}
    (hz : f (pt z) ≠ pole) :
    ‖fderiv ℝ (fun w => g (f (pt w))) z‖ ≤
      ‖fderiv ℝ (fun w => g (pt w)) (chartRead f false false z)‖ *
        ‖fderiv ℝ (chartRead f false false) z‖ := by
  have he : (fun w => g (f (pt w))) =ᶠ[𝓝 z]
      fun w => g (pt (chartRead f false false w)) := by
    filter_upwards [(chartDomain_isOpen hf.1 false false).mem_nhds hz] with w hw
    exact congrArg g (chartPoint_coordinate false hw).symm
  have hD := ((hg.2 false).differentiable (by simp) (chartRead f false false z)).hasFDerivAt.comp z
    ((smoothMap_chartAt hf false false hz).differentiableAt (by simp)).hasFDerivAt
  rw [(hD.congr_of_eventuallyEq he).fderiv]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem weighted_composition_jet_bound {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    {a : Sphere → ℝ} (ha : SmoothSphereFunction a)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (haA : ∀ x, |a x| ≤ A)
    (haB : ∀ z, ‖fderiv ℝ (fun w => a (pt w)) z‖ ^ 2 ≤ B * ground z)
    (hfC : ∀ z, f (pt z) ≠ pole → ground (chartRead f false false z) *
      ‖fderiv ℝ (chartRead f false false) z‖ ^ 2 ≤ C * ground z)
    {g : Sphere → ℝ} (hg : SmoothSphereFunction g) {z : ℂ} (hz : f (pt z) ≠ pole) :
    ‖sphereFunctionJet (fun x => g (f x) * a x) z‖ ^ 2 ≤
      (A ^ 2 + 2 * B + 2 * A ^ 2 * C) * ground z *
        (‖sphereFunctionJet g (chartRead f false false z)‖ ^ 2 /
          ground (chartRead f false false z)) := by
  let w := chartRead f false false z
  let D := ‖fderiv ℝ (fun w => g (pt w)) w‖
  let P := ‖fderiv ℝ (chartRead f false false) z‖
  let E := ‖fderiv ℝ (fun w => a (pt w)) z‖
  have hw : pt w = f (pt z) := chartPoint_coordinate false hz
  have hcomp := composed_gradient_le hf hg hz
  have hDa := (ha.2 false).differentiable (by simp) z
  have hDg := ((smoothSphereFunction_comp hg hf).2 false).differentiable (by simp) z
  change DifferentiableAt ℝ (fun w => a (pt w)) z at hDa
  change DifferentiableAt ℝ (fun w => g (f (pt w))) z at hDg
  have hprod : ‖fderiv ℝ (fun w => g (f (pt w)) * a (pt w)) z‖ ≤
      |g (pt w)| * E + A * (D * P) := by
    rw [fderiv_fun_mul hDg hDa]
    calc
      _ ≤ ‖g (f (pt z)) • fderiv ℝ (fun w => a (pt w)) z‖ +
          ‖a (pt z) • fderiv ℝ (fun w => g (f (pt w))) z‖ := norm_add_le _ _
      _ = |g (pt w)| * E + |a (pt z)| * ‖fderiv ℝ (fun w => g (f (pt w))) z‖ := by
        rw [norm_smul, norm_smul, ← hw]; rfl
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul (haA _) hcomp (norm_nonneg _) hA)
  have hprod2 := (sq_le_sq₀ (norm_nonneg _) (by dsimp [D, P, E]; positivity)).mpr hprod
  have hsplit : (|g (pt w)| * E + A * (D * P)) ^ 2 ≤
      2 * g (pt w) ^ 2 * E ^ 2 + 2 * A ^ 2 * D ^ 2 * P ^ 2 := by
    nlinarith [sq_nonneg (|g (pt w)| * E - A * (D * P)), sq_abs (g (pt w))]
  have hEsq := haB z
  have hPsq : P ^ 2 ≤ C * ground z / ground w :=
    (le_div_iff₀ (ground_pos w)).mpr (by simpa only [mul_comm] using hfC z hz)
  have ha2 : a (pt z) ^ 2 ≤ A ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA).mpr (haA (pt z))
  have hb1 := mul_le_mul_of_nonneg_left hEsq (show 0 ≤ 2 * g (pt w) ^ 2 by positivity)
  have hb2 := mul_le_mul_of_nonneg_left hPsq (show 0 ≤ 2 * A ^ 2 * D ^ 2 by positivity)
  have hb0 := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ ground z * g (pt w) ^ 2 from
    mul_nonneg (ground_pos z).le (sq_nonneg _))
  rw [sphereFunctionJet_norm_sq, sphereFunctionJet_norm_sq, ← hw, mul_pow]
  change ground z * (g (pt w) ^ 2 * a (pt z) ^ 2) + _ ≤
    (A ^ 2 + 2 * B + 2 * A ^ 2 * C) * ground z * ((ground w * g (pt w) ^ 2 + D ^ 2) / ground w)
  have hg0 := ground_pos z
  have hw0 := ground_pos w
  have he0 : 0 ≤ (A ^ 2 + 2 * B) * D ^ 2 := by positivity
  have he1 : 0 ≤ 2 * A ^ 2 * C * g (pt w) ^ 2 := by positivity
  dsimp [E] at hsplit
  calc
    _ ≤ ground z * g (pt w) ^ 2 * A ^ 2 +
        2 * g (pt w) ^ 2 * (B * ground z) +
          2 * A ^ 2 * D ^ 2 * (C * ground z / ground w) := by
      nlinarith [hprod2.trans hsplit, hb1, hb2, hb0]
    _ ≤ ground z * g (pt w) ^ 2 * A ^ 2 +
        2 * g (pt w) ^ 2 * (B * ground z) +
          2 * A ^ 2 * D ^ 2 * (C * ground z / ground w) +
          ground z * (2 * A ^ 2 * C * g (pt w) ^ 2) +
          (ground z / ground w) * ((A ^ 2 + 2 * B) * D ^ 2) := by
      linarith [mul_nonneg hg0.le he1, mul_nonneg (div_nonneg hg0.le hw0.le) he0]
    _ = _ := by field_simp; ring

end CriticalFK.P48
