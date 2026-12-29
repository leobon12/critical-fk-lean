import CriticalFK.P650Class
import CriticalFK.P769Root
import CriticalFK.P494Scale
import CriticalFK.P469Perimeter

/-! P1717, part 1: the test "the class of the disk, scaled to length 1, lies in `t`" does not depend on the chart, and its integral over the
critical disks of length `s` does not depend on `s`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1717
open S04 (DiskState)
open S08 (scaleDisk)
open P475 (per)
open P650 (clsLaw)

/-- The disk scaled to length 1. -/
def unitD (d : S05.D) : S05.D := (scaleDisk ((per d ^ 2)⁻¹) d.1, d.2)

theorem measurable_unitD : Measurable unitD :=
  (P494.measurable_scaleDisk.comp (((P475.measurable_per.pow_const 2).inv).prodMk measurable_fst)).prodMk measurable_snd

theorem scale_resc {A : ℝ} (hA : 0 < A) (d : DiskState) : scaleDisk A d = P230.resc (Real.log A / 2) d := by
  rw [P494.scaleDisk_eq hA]
  unfold P230.resc P230.fac
  rw [show 2 * (Real.log A / 2) = Real.log A by ring, Real.exp_log hA, ← Real.log_sqrt hA.le, Real.exp_log (Real.sqrt_pos.2 hA)]

/-- The value of `root` at the disks which are not good. -/
def bad : S05.D := ((0, 0, 0), 1)

theorem root_zero {d : S05.D} (h : per d = 0) : P107.root 2 (unitD d) = bad := by
  have h0 : ((unitD d).1.2.1 : Measure ℂ) = 0 := by
    show (S04.finiteVersion (ENNReal.ofReal ((per d ^ 2)⁻¹) • (d.1.2.1 : Measure ℂ)) : Measure ℂ) = 0
    rw [h, show ((0 : ℝ) ^ 2)⁻¹ = 0 by norm_num, ENNReal.ofReal_zero, zero_smul]
    exact P99.finiteVersion_coe (0 : Measure ℂ)
  exact ite_eq_right fun hk => hk.1.2.2 h0

/-- The test for the set `t` of classes. -/
def tst (t : Set S05.D) (d : S05.D) : ℝ≥0∞ := t.indicator 1 (P107.root 2 (unitD d))

theorem tst_le (t : Set S05.D) (d : S05.D) : tst t d ≤ 1 := indicator_le_self' (fun _ _ => zero_le) _

theorem measurable_tst {t : Set S05.D} (mt : MeasurableSet t) : Measurable (tst t) :=
  (measurable_one.indicator mt).comp ((P107.measurable_root 2).comp measurable_unitD)

theorem tst_inv (t : Set S05.D) : S05.RootInvariant 2 (tst t) := by
  intro d d' g h1 h2 hg hc hs ha hl
  have e : per d = per d' := congrArg ENNReal.toReal (P469.boundaryMass_invariant 2 d d' g h1 h2 hg hc hs ha hl)
  by_cases h0 : per d = 0
  · unfold tst; rw [root_zero h0, root_zero (e ▸ h0)]
  · have hA : 0 < (per d ^ 2)⁻¹ := by positivity
    have hf : S05.RootInvariant 2 fun d : S05.D => t.indicator (1 : S05.D → ℝ≥0∞) (P107.root 2 d) := fun d d' f a1 a2 a3 a4 a5 a6 a7 =>
      congrArg (t.indicator (1 : S05.D → ℝ≥0∞)) (P107.root_inv 2 d d' f a1 a2 a3 a4 a5 a6 a7)
    have h := P769.resc_inv (Real.log ((per d ^ 2)⁻¹) / 2) hf d d' g h1 h2 hg hc hs ha hl
    simp only [← scale_resc hA] at h
    unfold tst unitD
    rw [← e]; exact h

theorem per_one : ∀ᵐ d ∂S05.K 2 1, per d = 1 := by
  rw [show S05.K 2 1 = S04.sampledRootLaw 2 1 from rfl, P91.sampled_eq]
  refine P91.ae_graph _ (measurableSet_eq_fun P475.measurable_per measurable_const) ?_
  filter_upwards [P101.disk_good P158.l44 (Or.inr rfl) one_pos] with d hd
  refine ae_of_all _ fun x => ?_
  show ((d.2.2 : Measure ℂ) univ).toReal = 1
  rw [hd.2.1]; simp

theorem per_resc (a : ℝ) (d : S05.D) : per (P230.resc a d.1, d.2) = Real.exp a * per d := by
  show (((P230.resc a d.1).2.2 : Measure ℂ) univ).toReal = _
  rw [P467.resc_len, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, P230.fac_coe]; rfl

/-- **The integral of the test** over the critical disks of length `s`. -/
theorem tst_int {t : Set S05.D} (mt : MeasurableSet t) {s : ℝ} (hs : 0 < s) : ∫⁻ d, tst t d ∂S05.K 2 s = clsLaw t := by
  have h := P769.resc_K hs one_pos (measurable_tst mt)
  rw [mul_one] at h
  rw [← h]
  have e : ∀ᵐ d ∂S05.K 2 1, tst t (P230.resc (Real.log s) d.1, d.2) = (P107.root 2 ⁻¹' t).indicator 1 d := by
    filter_upwards [per_one] with d hd
    have e1 : unitD (P230.resc (Real.log s) d.1, d.2) = d := by
      unfold unitD
      rw [per_resc, hd, mul_one, Real.exp_log hs]
      have h2 : 0 < s ^ 2 := by positivity
      have e2 : P230.resc (Real.log s) d.1 = scaleDisk (s ^ 2) d.1 := by
        rw [scale_resc h2, Real.log_pow]; congr 1; push_cast; ring
      show (scaleDisk ((s ^ 2)⁻¹) (P230.resc (Real.log s) d.1), d.2) = d
      rw [e2, P494.scale_back h2]
    unfold tst; rw [e1]; rfl
  rw [lintegral_congr_ae e, lintegral_indicator_one ((P107.measurable_root 2) mt)]
  exact (Measure.map_apply (P107.measurable_root 2) mt).symm

end CriticalFK.P1717
