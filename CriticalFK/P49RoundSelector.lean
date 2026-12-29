import CriticalFK.P49RoundL2
import CriticalFK.P49Radial
import CriticalFK.P11MeasurableScalar
import CriticalFK.P10WindowUniqueness
import CriticalFK.P47Measurability
import MoT.S03S2F

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P49
open ST2 S01 MoT.S06O2

theorem restricted_scalar_injective :
    Function.Injective (fun H : HMinusOne => restrictField deletedPlane (scalarPlane H)) := by
  intro H K he
  apply P10.scalar_eq_off_point H K 0
  intro φ hφ
  refine P10.scalar_pair_of_restrict_eq 0 H K deletedPlane ?_ φ ?_
  · simpa only [P10.localField_zero] using he
  · simpa [points, deletedPlane, win, isOpen_compl_singleton.interior_eq,
      subset_compl_singleton_iff] using hφ

theorem roundCylinderScalar_unique (q : ℝ) (h : CylinderField) {H K : HMinusOne}
    (hH : RoundCylinderRep q h H) (hK : RoundCylinderRep q h K) : H = K :=
  restricted_scalar_injective (hH.trans hK.symm)

theorem roundCylinderScalar_spec (q : ℝ) (h : CylinderField)
    (hex : ∃ H, RoundCylinderRep q h H) :
    RoundCylinderRep q h (roundCylinderScalar q h) := Classical.epsilon_spec hex

theorem measurable_roundCylinderScalar (q : ℝ) : Measurable (roundCylinderScalar q) := by
  have hm := P11.measurable_epsilon_inverse
    (fun H : HMinusOne => restrictField deletedPlane (scalarPlane H))
    ((Lib.N2_3R.measurable_restrictField le_top).comp ST2.measurable_scalarPlane)
    restricted_scalar_injective
  exact hm.comp (Lib.N25_2.measurable_add_fld _)

theorem goodPath_neg {X : ℝ → ℝ} (h : GoodPath X) : GoodPath (fun t => -X t) := by
  obtain ⟨hc, C, hC, hb⟩ := h
  exact ⟨hc.neg, C, hC, fun t => by simpa only [abs_neg] using hb t⟩

theorem goodPath_add {X Y : ℝ → ℝ} (hX : GoodPath X) (hY : GoodPath Y) :
    GoodPath (fun t => X t + Y t) := by
  obtain ⟨hc, C, hC, hb⟩ := hX
  obtain ⟨hd, D, hD, he⟩ := hY
  refine ⟨hc.add hd, C + D, add_nonneg hC hD, fun t => ?_⟩
  calc
    |X t + Y t| ≤ |X t| + |Y t| := abs_add_le _ _
    _ ≤ C * (1 + |t|) ^ 3 + D * (1 + |t|) ^ 3 := add_le_add (hb t) (he t)
    _ = _ := by ring

theorem goodPath_const (c : ℝ) : GoodPath (fun _ => c) := by
  refine ⟨continuous_const, |c|, abs_nonneg c, fun t => ?_⟩
  have ht : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
  simpa using mul_le_mul_of_nonneg_left ht (abs_nonneg c)

theorem goodPath_logcosh (q : ℝ) : GoodPath (fun t => q * Real.log (Real.cosh t)) := by
  refine ⟨continuous_const.mul (Real.continuous_cosh.log (fun t => (Real.cosh_pos t).ne')),
    |q|, abs_nonneg q, fun t => ?_⟩
  have hc : Real.cosh t ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]
  have hl : Real.log (Real.cosh t) ≤ |t| := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos t) hc
  have hp : 0 ≤ Real.log (Real.cosh t) := Real.log_nonneg (Real.one_le_cosh t)
  have ht : |t| ≤ (1 + |t|) ^ 3 := by
    nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg t) 2, pow_nonneg (abs_nonneg t) 3]
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (hl.trans ht) (abs_nonneg q)

theorem goodPath_scalar {X : ℝ → ℝ} (hX : GoodPath X) :
    ∃ H : HMinusOne, scalarPlane H = regular ⊤ (fun z => X (Real.log ‖z‖)) :=
  round_regular_exists _
    (hX.1.measurable.comp (Real.measurable_log.comp measurable_norm))
    (goodPath_round_integrable hX) (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path hX))

theorem round_rep_exists {ω : ShapeSample} (hω : ∀ a, GoodPath (radialDeficit a ω))
    (hlat : RepresentsScalar (scalarize 0 ω.2.2) ω.2.2) (a q c : ℝ) :
    ∃ H, RoundCylinderRep q (shift (cylinderShape a ω) c) H := by
  let X := fun t => -radialDeficit a ω t + c + q * Real.log (Real.cosh t)
  have hX : GoodPath X := goodPath_add (goodPath_add (goodPath_neg (hω a))
    (goodPath_const c)) (goodPath_logcosh q)
  obtain ⟨R, hR⟩ := goodPath_scalar hX
  have hL : scalarPlane (scalarize 0 ω.2.2) = ω.2.2 := by
    ext φ
    exact (ST2.scalarPlane_spec _ φ).trans (hlat φ).symm
  refine ⟨scalarize 0 ω.2.2 + R, ?_⟩
  unfold RoundCylinderRep
  rw [P10.scalarPlane_add, hL, hR, Lib.N4_1.restrictField_add le_top,
    Lib.N4_1.restrictField_regular le_top (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path hX))]
  have hr := (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := deletedPlane) (hω a)))
  have hc := (locallyIntegrable_const (μ := (volume : Measure ℂ)) c).locallyIntegrableOn
    (points deletedPlane)
  have hq := MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := deletedPlane) (goodPath_logcosh q))
  change lateralField ω + regular deletedPlane
    (fun z => -radialDeficit a ω (Real.log ‖z‖) + c + q * Real.log (Real.cosh (Real.log ‖z‖))) = _
  rw [MoT.S03S2.reg_add
    (f := fun z => -radialDeficit a ω (Real.log ‖z‖) + c)
    (g := fun z => q * Real.log (Real.cosh (Real.log ‖z‖))) (hr.neg.add hc) hq,
    MoT.S03S2.reg_add (f := fun z => -radialDeficit a ω (Real.log ‖z‖))
      (g := fun _ => c) hr.neg hc, MoT.S03S2.reg_neg hr]
  unfold shift cylinderShape
  abel

theorem round_rep_exists_ae (h : S01.U2_1_Lateral) :
    ∀ᵐ ω ∂shapeLaw, ∀ a q c, ∃ H, RoundCylinderRep q (shift (cylinderShape a ω) c) H := by
  have hlat := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    ((Measure.quasiMeasurePreserving_snd (μ := vectorWiener) (ν := lateralLaw)).ae h.2.2.2.1)
  filter_upwards [radialDeficit_good, hlat] with ω hr hl
  exact round_rep_exists hr hl

theorem critical_round_rep_of (h : S01.U2_1_Lateral) :
    ∀ᵐ ω ∂shapeLaw, RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1 := by
  filter_upwards [round_rep_exists_ae h] with ω hω
  exact roundCylinderScalar_spec _ _ (hω 0 2 _)

theorem subcritical_round_rep_of (h : S01.U2_1_Lateral) (γ : ℝ) :
    ∀ᵐ ω ∂shapeLaw, RoundCylinderRep (QGamma γ) (cylinderField γ ω)
      (subcriticalCylinderState γ ω).1 := by
  filter_upwards [round_rep_exists_ae h] with ω hω
  exact roundCylinderScalar_spec _ _ (hω (drift γ) (QGamma γ) _)

end CriticalFK.P49
