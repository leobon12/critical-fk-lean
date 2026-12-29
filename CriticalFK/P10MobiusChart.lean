import CriticalFK.P10Mobius
import CriticalFK.P10RoundWeights

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2

def mobiusWindow (c d : ℂ) : Window :=
  ⟨{z | c * z + d ≠ 0}, isOpen_ne.preimage (by fun_prop)⟩

def mobiusLocal (a b c d : ℂ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

theorem frac_finite {a b c d z y : ℂ} (he : frac a b c d (pt z) = pt y) :
    c * z + d ≠ 0 ∧ mobiusLocal a b c d z = y := by
  rw [frac_pt] at he
  by_cases hz : c * z + d = 0
  · simp [hz, pt, pole] at he
  · rw [if_neg hz] at he
    exact ⟨hz, OnePoint.coe_injective he⟩

theorem mobiusLocal_deriv (a b c d z : ℂ) (hz : c * z + d ≠ 0) :
    HasDerivAt (mobiusLocal a b c d) ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have h := (((hasDerivAt_id z).const_mul a).add_const b).div
    (((hasDerivAt_id z).const_mul c).add_const d) hz
  have he : a * d - b * c = a * (c * z + d) - (a * z + b) * c := by ring
  simpa only [id_eq, mul_one, ← he] using! h

theorem mobiusLocal_conf (a b c d : ℂ) (hd : a * d - b * c ≠ 0) :
    MoT.Conf (mobiusLocal a b c d) (mobiusWindow c d) ⊤ := by
  refine ⟨fun z hz => (mobiusLocal_deriv a b c d z hz).differentiableAt.differentiableWithinAt,
    ?_, fun _ _ => trivial⟩
  intro z hz w hw he
  have he' := (div_eq_div_iff hz hw).mp he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a * d - b * c) * (z - w) = 0 from by linear_combination he')).resolve_left hd

theorem mobius_round_jacobian (a b c d z : ℂ) (hd : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) :
    ground (mobiusLocal a b c d z) * ‖deriv (mobiusLocal a b c d) z‖ ^ 2 *
      roundInverseJacobian a b c d z = ground z := by
  rw [(mobiusLocal_deriv a b c d z hz).deriv]
  unfold ground mobiusLocal roundInverseJacobian sphericalQuad
  simp only [norm_div, norm_pow, div_pow]
  have hδ : ‖a * d - b * c‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hden : ‖c * z + d‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hsum : ‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2 ≠ 0 := by
    have hp := sq_pos_of_ne_zero hden
    positivity
  have hbase : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  generalize ‖a * z + b‖ = x, ‖c * z + d‖ = y, ‖a * d - b * c‖ = t, ‖z‖ = r at *
  field_simp [hδ, hden, hsum, hbase]
  <;> ring

def mobiusCorrection (q : ℝ) (a b c d : ℂ) (z : ℂ) : ℝ :=
  -(q / 2) * Real.log (roundInverseJacobian a b c d z)

theorem mobiusCorrection_continuous (q : ℝ) (a b c d : ℂ) (hd : a * d - b * c ≠ 0) :
    Continuous (mobiusCorrection q a b c d) := by
  obtain ⟨m, M, N, hm, _, _, hl, _, _⟩ := roundInverseJacobian_bounds a b c d hd
  exact continuous_const.mul ((roundInverseJacobian_smooth a b c d).continuous.log
    (fun z => ne_of_gt (hm.trans_le (hl z))))

theorem mobiusCorrection_bounded (q : ℝ) (a b c d : ℂ) (hd : a * d - b * c ≠ 0) :
    ∃ C : ℝ, ∀ z, |mobiusCorrection q a b c d z| ≤ C := by
  obtain ⟨m, M, N, hm, hM, _, hl, hu, _⟩ := roundInverseJacobian_bounds a b c d hd
  have hMp : 0 < M := (hm.trans_le (hl 0)).trans_le ((le_abs_self _).trans (hu 0))
  refine ⟨|q / 2| * max |Real.log m| |Real.log M|, fun z => ?_⟩
  have hwp := hm.trans_le (hl z)
  have hlo := Real.log_le_log hm (hl z)
  have hup := Real.log_le_log hwp ((le_abs_self _).trans (hu z))
  have hb : |Real.log (roundInverseJacobian a b c d z)| ≤ max |Real.log m| |Real.log M| := by
    apply abs_le.mpr
    constructor
    · have h := neg_abs_le (Real.log m)
      have h' := le_max_left |Real.log m| |Real.log M|
      linarith
    · exact hup.trans ((le_abs_self _).trans (le_max_right _ _))
  simpa only [mobiusCorrection, abs_mul, abs_neg] using
    mul_le_mul_of_nonneg_left hb (abs_nonneg (q / 2))

theorem mobiusCorrection_eq (q : ℝ) (a b c d z : ℂ) (hd : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) :
    mobiusCorrection q a b c d z + (q / 2) * Real.log (ground z) =
      (q / 2) * Real.log (ground (mobiusLocal a b c d z)) +
        q * Real.log ‖deriv (mobiusLocal a b c d) z‖ := by
  have hJ := mobius_round_jacobian a b c d z hd hz
  have hder : deriv (mobiusLocal a b c d) z ≠ 0 := by
    rw [(mobiusLocal_deriv a b c d z hz).deriv]
    exact div_ne_zero hd (pow_ne_zero _ hz)
  obtain ⟨m, M, N, hm, _, _, hl, _, _⟩ := roundInverseJacobian_bounds a b c d hd
  have hw : roundInverseJacobian a b c d z ≠ 0 := ne_of_gt (hm.trans_le (hl z))
  have hg : ground (mobiusLocal a b c d z) ≠ 0 := ne_of_gt (ground_pos _)
  have hn : ‖deriv (mobiusLocal a b c d) z‖ ≠ 0 := norm_ne_zero_iff.mpr hder
  have he := congrArg Real.log hJ
  rw [Real.log_mul (mul_ne_zero hg (pow_ne_zero _ hn)) hw,
    Real.log_mul hg (pow_ne_zero _ hn), Real.log_pow] at he
  unfold mobiusCorrection
  linear_combination -(q / 2) * he

end CriticalFK.P10
