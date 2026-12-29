import CriticalFK.P49RoundNorm
import CriticalFK.P49StateMeasurable

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P49
open ST2 S01 MoT.S06O2

theorem round_seq_tendsto {ω : ShapeSample}
    (hω : ∀ a, GoodPath (radialDeficit a ω))
    {a q c : ℕ → ℝ} {d : ℝ} {H : ℕ → HMinusOne} {K : HMinusOne}
    (ha : Tendsto a atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 2))
    (hc : Tendsto c atTop (𝓝 d))
    (hH : ∀ n, RoundCylinderRep (q n) (shift (cylinderShape (a n) ω) (c n)) (H n))
    (hK : RoundCylinderRep 2 (shift (cylinderShape 0 ω) d) K) :
    Tendsto H atTop (𝓝 K) := by
  have hA : Tendsto (fun n => |a n| + |c n - d| + |q n - 2|) atTop (𝓝 0) := by
    simpa using (ha.abs.add (hc.sub_const d).abs).add (hq.sub_const 2).abs
  have hb : Tendsto (fun n => Real.sqrt
      ((|a n| + |c n - d| + |q n - 2|) ^ 2 * roundEnvelope)) atTop (𝓝 0) := by
    simpa using ((hA.pow 2).mul_const roundEnvelope).sqrt
  apply (tendsto_iff_norm_sub_tendsto_zero (f := H)).mpr
  refine squeeze_zero (fun n => norm_nonneg (H n - K)) ?_ hb
  intro n
  simpa only [Real.sqrt_sq (norm_nonneg (H n - K))] using
    Real.sqrt_le_sqrt (round_norm_bound hω (a n) (q n) (c n) d (hH n) hK)

theorem subcritical_field_seq_tendsto {ω : ShapeSample}
    (hω : ∀ a, GoodPath (radialDeficit a ω))
    (hex : ∀ a q c, ∃ H, RoundCylinderRep q (shift (cylinderShape a ω) c) H)
    (hpos : positiveFinite (criticalTotal ω)) {γ : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝 (2 : ℝ)))
    (hmass : Tendsto (fun n => (L_gamma (γ n) ω).toReal) atTop
      (𝓝 (criticalTotal ω).toReal)) :
    Tendsto (fun n => (subcriticalCylinderState (γ n) ω).1) atTop
      (𝓝 (criticalCylinderState ω).1) := by
  have ha : Tendsto (fun n => drift (γ n)) atTop (𝓝 0) := by
    simpa [drift] using ((tendsto_const_nhds (x := (2 : ℝ))).div hγ (by norm_num : (2 : ℝ) ≠ 0)).sub
      (hγ.div_const 2)
  have hq : Tendsto (fun n => QGamma (γ n)) atTop (𝓝 2) := by
    simpa [QGamma, show (1 : ℝ) + 1 = 2 from by norm_num] using ((tendsto_const_nhds (x := (2 : ℝ))).div hγ (by norm_num : (2 : ℝ) ≠ 0)).add
      (hγ.div_const 2)
  have hc : Tendsto (fun n => -Real.log (L_gamma (γ n) ω).toReal / γ n) atTop
      (𝓝 (-Real.log (criticalTotal ω).toReal / 2)) :=
    (hmass.log (ENNReal.toReal_pos hpos.1.ne' hpos.2.ne).ne').neg.div hγ (by norm_num)
  exact round_seq_tendsto hω ha hq hc
    (fun n => roundCylinderScalar_spec _ _ (hex (drift (γ n)) (QGamma (γ n)) _))
    (roundCylinderScalar_spec _ _ (hex 0 2 _))

theorem subcritical_field_inMeasure (hL : S01.U2_1_Lateral) (h25 : S01.L2_5) :
    TendstoInMeasure shapeLaw (fun γ ω => (subcriticalCylinderState γ ω).1)
      (𝓝[<] (2 : ℝ)) (fun ω => (criticalCylinderState ω).1) := by
  apply inMeasure_transform h25.2.2.2.2.2.2.1
  · intro γ
    exact (((measurable_roundCylinderScalar (QGamma γ)).comp
      (measurable_cylinderField γ)).aemeasurable).aestronglyMeasurable
  · filter_upwards [radialDeficit_good, round_rep_exists_ae hL, h25.2.1] with ω hg hr hp
    intro ns hns hm
    exact subcritical_field_seq_tendsto hg hr hp.2.2.1
      (hns.mono_right nhdsWithin_le_nhds) hm

end CriticalFK.P49
