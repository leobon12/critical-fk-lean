import CriticalFK.P49RoundSelector
import CriticalFK.P49InMeasure

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P49
open ST2 S01 MoT.S06O2

theorem regular_sub {U : Window} {f g : ℂ → ℝ}
    (hf : LocallyIntegrableOn f (points U)) (hg : LocallyIntegrableOn g (points U)) :
    regular U (fun z => f z - g z) = regular U f - regular U g := by
  simp only [sub_eq_add_neg]
  rw [MoT.S03S2.reg_add (f := f) (g := fun z => -g z) hf hg.neg,
    MoT.S03S2.reg_neg hg]

def roundProfile (ω : ShapeSample) (a q c : ℝ) (t : ℝ) : ℝ :=
  -radialDeficit a ω t + c + q * Real.log (Real.cosh t)

theorem roundProfile_good {ω : ShapeSample} (hω : ∀ a, GoodPath (radialDeficit a ω))
    (a q c : ℝ) : GoodPath (roundProfile ω a q c) :=
  goodPath_add (goodPath_add (goodPath_neg (hω a)) (goodPath_const c)) (goodPath_logcosh q)

theorem roundProfile_rep {ω : ShapeSample} (hω : ∀ a, GoodPath (radialDeficit a ω))
    (a q c : ℝ) {H : HMinusOne} (hH : RoundCylinderRep q (shift (cylinderShape a ω) c) H) :
    restrictField deletedPlane (scalarPlane H) =
      lateralField ω + regular deletedPlane (fun z => roundProfile ω a q c (Real.log ‖z‖)) := by
  rw [hH]
  have hr := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := deletedPlane) (hω a))
  have hc := (locallyIntegrable_const (μ := (volume : Measure ℂ)) c).locallyIntegrableOn
    (points deletedPlane)
  have hq := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := deletedPlane) (goodPath_logcosh q))
  unfold roundProfile
  rw [MoT.S03S2.reg_add
    (f := fun z => -radialDeficit a ω (Real.log ‖z‖) + c)
    (g := fun z => q * Real.log (Real.cosh (Real.log ‖z‖))) (hr.neg.add hc) hq,
    MoT.S03S2.reg_add (f := fun z => -radialDeficit a ω (Real.log ‖z‖))
      (g := fun _ => c) hr.neg hc, MoT.S03S2.reg_neg hr]
  unfold shift cylinderShape
  abel

theorem scalarPlane_sub (H K : HMinusOne) :
    scalarPlane (H - K) = scalarPlane H - scalarPlane K := by
  ext φ
  change scalarPlane (H - K) φ = scalarPlane H φ - scalarPlane K φ
  rw [P49.scalarPlane_spec (H - K) φ, P49.scalarPlane_spec H φ,
    P49.scalarPlane_spec K φ]
  rfl

theorem round_difference_bound {ω : ShapeSample}
    (hω : ∀ a, GoodPath (radialDeficit a ω)) (a q c d : ℝ) {H K : HMinusOne}
    (hH : RoundCylinderRep q (shift (cylinderShape a ω) c) H)
    (hK : RoundCylinderRep 2 (shift (cylinderShape 0 ω) d) K) :
    ‖H - K‖ ^ 2 ≤ ∫ z : ℂ, ground z *
      (roundProfile ω a q c (Real.log ‖z‖) - roundProfile ω 0 2 d (Real.log ‖z‖)) ^ 2 := by
  let X := fun t => roundProfile ω a q c t - roundProfile ω 0 2 d t
  have hX : GoodPath X := by
    simpa only [X, sub_eq_add_neg] using goodPath_add (roundProfile_good hω a q c)
      (goodPath_neg (roundProfile_good hω 0 2 d))
  obtain ⟨R, hR, hb⟩ := round_regular_exists_bound (fun z => X (Real.log ‖z‖))
    (hX.1.measurable.comp (Real.measurable_log.comp measurable_norm))
    (goodPath_round_integrable hX) (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path hX))
  have he : H - K = R := by
    apply restricted_scalar_injective
    change restrictField deletedPlane (scalarPlane (H - K)) = restrictField deletedPlane (scalarPlane R)
    rw [scalarPlane_sub, Lib.N4_1.restrictField_sub le_top,
      roundProfile_rep hω a q c hH, roundProfile_rep hω 0 2 d hK, hR,
      Lib.N4_1.restrictField_regular le_top (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path hX))]
    change _ = regular deletedPlane (fun z =>
      roundProfile ω a q c (Real.log ‖z‖) - roundProfile ω 0 2 d (Real.log ‖z‖))
    rw [regular_sub
      (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (roundProfile_good hω a q c)))
      (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (roundProfile_good hω 0 2 d)))]
    abel
  simpa only [he] using hb

theorem logcosh_abs_le (t : ℝ) : |Real.log (Real.cosh t)| ≤ |t| := by
  have hc : Real.cosh t ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh t))]
  simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos t) hc

theorem roundProfile_sub_bound (ω : ShapeSample) (a q c d t : ℝ) :
    |roundProfile ω a q c t - roundProfile ω 0 2 d t| ≤
      (|a| + |c - d| + |q - 2|) * (1 + |t|) := by
  have he : roundProfile ω a q c t - roundProfile ω 0 2 d t =
      -(radialDeficit a ω t - radialDeficit 0 ω t) + (c - d) +
        (q - 2) * Real.log (Real.cosh t) := by unfold roundProfile; ring
  rw [he]
  calc
    _ ≤ |radialDeficit a ω t - radialDeficit 0 ω t| + |c - d| +
        |q - 2| * |Real.log (Real.cosh t)| := by
      have h1 := abs_add_le (-(radialDeficit a ω t - radialDeficit 0 ω t) + (c - d))
        ((q - 2) * Real.log (Real.cosh t))
      have h2 := abs_add_le (-(radialDeficit a ω t - radialDeficit 0 ω t)) (c - d)
      rw [abs_neg] at h2
      rw [abs_mul] at h1
      linarith
    _ ≤ |a| * |t| + |c - d| + |q - 2| * |t| :=
      add_le_add (add_le_add (radialDeficit_sub_zero_le a ω t) (le_refl |c - d|))
        (mul_le_mul_of_nonneg_left (logcosh_abs_le t) (abs_nonneg _))
    _ ≤ _ := by nlinarith [abs_nonneg a, abs_nonneg (c-d), abs_nonneg (q-2),
      mul_nonneg (abs_nonneg (c-d)) (abs_nonneg t)]

theorem goodPath_one_add_abs : GoodPath (fun t : ℝ => 1 + |t|) := by
  refine ⟨continuous_const.add continuous_abs, 1, zero_le_one, fun t => ?_⟩
  rw [abs_of_nonneg (by positivity), one_mul]
  nlinarith [abs_nonneg t, sq_nonneg |t|, pow_nonneg (abs_nonneg t) 3]

def roundEnvelope : ℝ := ∫ z : ℂ, ground z * (1 + |Real.log ‖z‖|) ^ 2

theorem round_norm_bound {ω : ShapeSample}
    (hω : ∀ a, GoodPath (radialDeficit a ω)) (a q c d : ℝ) {H K : HMinusOne}
    (hH : RoundCylinderRep q (shift (cylinderShape a ω) c) H)
    (hK : RoundCylinderRep 2 (shift (cylinderShape 0 ω) d) K) :
    ‖H - K‖ ^ 2 ≤ (|a| + |c - d| + |q - 2|) ^ 2 * roundEnvelope := by
  apply (round_difference_bound hω a q c d hH hK).trans
  rw [roundEnvelope, ← integral_const_mul]
  apply integral_mono
  · apply goodPath_round_integrable (X := fun t => roundProfile ω a q c t - roundProfile ω 0 2 d t)
    simpa only [sub_eq_add_neg] using goodPath_add (roundProfile_good hω a q c)
      (goodPath_neg (roundProfile_good hω 0 2 d))
  · exact (goodPath_round_integrable goodPath_one_add_abs).const_mul _
  · intro z
    have hb := pow_le_pow_left₀ (abs_nonneg _) (roundProfile_sub_bound ω a q c d (Real.log ‖z‖)) 2
    rw [sq_abs, mul_pow] at hb
    have hc := mul_le_mul_of_nonneg_left hb (ground_pos z).le
    nlinarith only [hc]

end CriticalFK.P49
