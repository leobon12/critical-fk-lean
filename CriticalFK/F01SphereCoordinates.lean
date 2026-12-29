import CriticalFK.F01Postcompose

/-! Elementary calculus in the two standard spherical coordinates. -/
noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole value invert)
open IGBlueprint.Lib.SphereTopology (invert_pt_of_ne invert_pt_zero)
open QLE.StatementC

namespace CriticalFK.F01

theorem pointNear_eq_switch (p : Sph) (z : ℂ) : pointNear p z = chartSwitch p (pt z) := by
  by_cases hp : p = pole <;> simp [pointNear, chartSwitch, hp, IGBlueprint.Lib.SphereTopology.invertHomeo]

theorem pointNear_continuous (p : Sph) : Continuous (pointNear p) := by
  have h : Continuous (fun z : ℂ => chartSwitch p (pt z)) :=
    (chartSwitch p).continuous.comp OnePoint.continuous_coe
  exact h.congr (fun z => (pointNear_eq_switch p z).symm)

theorem pointNear_injective (p : Sph) : Function.Injective (pointNear p) := by
  intro z w he
  simp only [pointNear_eq_switch] at he
  exact OnePoint.coe_injective ((chartSwitch p).injective he)

theorem pointNear_self (p : Sph) : pointNear p (coordNear p p) = p := by
  rw [pointNear_eq_switch, coordNear_self_pt]
  exact chartSwitch_involutive p p

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty => simp [invert, value, pole, pt]
  | coe z =>
    by_cases hz : z = 0 <;> simp [invert, value, pole, pt, hz]

def finitePointNear (p : Sph) (z : ℂ) : ℂ := by
  classical
  exact if p = pole then z⁻¹ else z

theorem pointNear_finite (p : Sph) {z : ℂ} (hz : z ≠ 0) :
    pointNear p z = pt (finitePointNear p z) := by
  by_cases hp : p = pole
  · simp only [pointNear, finitePointNear, if_pos hp]
    exact invert_pt_of_ne hz
  · simp only [pointNear, finitePointNear, if_neg hp]

theorem finitePointNear_differentiable (p : Sph) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (finitePointNear p) z := by
  classical
  change DifferentiableAt ℂ (fun w : ℂ => if p = pole then w⁻¹ else w) z
  by_cases hp : p = pole
  · simp only [if_pos hp]
    exact differentiableAt_inv hz
  · simp only [if_neg hp]
    exact differentiableAt_id

theorem finitePointNear_norm_ne_one (p : Sph) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    ‖finitePointNear p z‖ ≠ 1 := by
  by_cases hp : p = pole
  · simp only [finitePointNear, if_pos hp, norm_inv]
    intro he
    apply hz
    simpa only [inv_inv, inv_one] using congrArg (fun r : ℝ => r⁻¹) he
  · simpa only [finitePointNear, if_neg hp] using hz

theorem differentiable_coordNear_pointNear {f : Sph → Sph} (p q : Sph) {z : ℂ}
    (hz : z ≠ 0) (hfin : f (pointNear p z) ≠ pole)
    (htarget : chartSwitch q (f (pointNear p z)) ≠ pole)
    (hd : DifferentiableAt ℂ (fun w => value (f (pt w))) (finitePointNear p z)) :
    DifferentiableAt ℂ (fun w => coordNear q (f (pointNear p w))) z := by
  have hbase : DifferentiableAt ℂ (fun w => value (f (pointNear p w))) z := by
    apply (hd.comp z (finitePointNear_differentiable p hz)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz] with w hw
    rw [pointNear_finite p hw]
    rfl
  by_cases hq : q = pole
  · have hzero : value (f (pointNear p z)) ≠ 0 := by
      intro he
      have hp0 : f (pointNear p z) = pt 0 :=
        (MoT.S16C7.pt_value hfin).symm.trans (congrArg pt he)
      apply htarget
      rw [hp0, chartSwitch, if_pos hq]
      exact invert_pt_zero
    simp only [coordNear, if_pos hq, value_invert]
    exact hbase.inv hzero
  · simpa only [coordNear, if_neg hq] using hbase

end CriticalFK.F01
