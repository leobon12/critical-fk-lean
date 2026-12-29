import CriticalFK.S01DefsCylinder
import MoT.S06O2V
import MoT.S13WA

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P49
open S01

/-- The radial approximation is deterministic on the original product space. -/
theorem radialDeficit_sub_zero_le (a : ℝ) (ω : ShapeSample) (t : ℝ) :
    |radialDeficit a ω t - radialDeficit 0 ω t| ≤ |a| * |t| := by
  unfold radialDeficit
  split_ifs with ht
  · simpa only [Real.coe_toNNReal _ ht, abs_of_nonneg ht] using
      MoT.S13W.abs_condPos_sub (v := 1) zero_le_one a ω.1 t.toNNReal
  · have ht' : 0 ≤ -t := by linarith
    simpa only [Real.coe_toNNReal _ ht', abs_of_neg (lt_of_not_ge ht)] using
      MoT.S13W.abs_condPos_sub (v := 1) zero_le_one a ω.2.1 (-t).toNNReal

/-- A single full-measure event gives cubic growth and continuity for every drift. -/
theorem radialDeficit_good :
    ∀ᵐ ω ∂shapeLaw, ∀ a, MoT.S06O2.GoodPath (radialDeficit a ω) := by
  have hv : ∀ᵐ b ∂vectorWiener, ∀ i, MoT.S06O2.GoodHalf (b i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => MoT.wiener) i).ae
        MoT.S06O2.ae_goodHalf
  have hp := (Measure.quasiMeasurePreserving_fst
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae hv
  have hn := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
      (Measure.quasiMeasurePreserving_fst.ae hv)
  filter_upwards [hp, hn] with ω hpos hneg
  intro a
  have hp' := MoT.S06O2.condPos_good (d := a) zero_le_one hpos
  have hn' := MoT.S06O2.condPos_good (d := a) zero_le_one hneg
  exact MoT.S06O2.glue_good (MoT.continuous_condPos 1 a ω.1)
    (MoT.continuous_condPos 1 a ω.2.1) hp'.1 hn'.1 hp'.2 hn'.2

/-- The flat-cylinder charge followed by round-background subtraction has the
plus sign in U2.4, with no additive constant. -/
theorem round_correction (q : ℝ) {z : ℂ} (hz : z ≠ 0) :
    -q * Real.log ‖z‖ - (q / 2) * Real.log (ST2.ground z) =
      q * Real.log (Real.cosh (Real.log ‖z‖)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hd : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hc : Real.cosh (Real.log ‖z‖) = (1 + ‖z‖ ^ 2) / (2 * ‖z‖) := by
    rw [Real.cosh_eq, Real.exp_log hr, Real.exp_neg, Real.exp_log hr]
    field_simp
    ring
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using
      (Real.log_pow (2 : ℝ) 2)
  rw [hc, Real.log_div (ne_of_gt hd) (by positivity),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne',
    ST2.ground, Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by positivity),
    Real.log_pow, h4]
  ring

end CriticalFK.P49
