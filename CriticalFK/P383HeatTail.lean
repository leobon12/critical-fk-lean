import AlmostSureLFPP.ExqSup

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace CriticalFK.P383
open PositiveQMetric AlmostSureLFPP.Exq
open HigherDimLQGMetric (normLGFLaw sphereAvg)
open LQGMetric (heatMollify)

/-- The large-scale part has the sharp coefficient one in its logarithmic variance. -/
theorem sphere_tail {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {z : Space 2} (hz : ‖z‖ ≤ 4) {A : ℝ} (hA : 0 ≤ A) :
    normLGFLaw 2 {g | A < |sphereAvg g ε z|} ≤
      ENNReal.ofReal (2 * Real.exp (-A ^ 2 /
        (2 * (-Real.log ε + ConformalDimension.Chaos.sphVarConst 2 4 + 1)))) := by
  have hV := ConformalDimension.Chaos.sphVarConst_nonneg (d := 2) (by norm_num : (0 : ℝ) ≤ 4)
  have hv : 0 < -Real.log ε + ConformalDimension.Chaos.sphVarConst 2 4 + 1 := by
    have := Real.log_nonpos hε.le hε1
    linarith
  have hvar := ConformalDimension.Chaos.variance_sphereAvg_le le_rfl
    isNormalizedLGF_id hε hε1 hz
  have hlaw := ConformalDimension.Chaos.hasLaw_sphereAvg le_rfl isNormalizedLGF_id hε z
  have ht := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw hv
    ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le (hvar.trans (by linarith))) hA
  refine (measure_mono fun g hg => le_of_lt (show A < _ from hg)).trans ?_
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal ht)

/-- Rescaling makes the local heat part have a fixed Gaussian supremum tail.
No independence between this part and the sphere average is required. -/
theorem heat_ball_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 4 →
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    normLGFLaw 2 {g | ∃ w : ℂ, ‖w - z‖ ≤ 2 * ε ∧
      A + B < |heatMollify ε (toC g) w|} ≤
      ENNReal.ofReal (2 * Real.exp (-A ^ 2 /
        (2 * (-Real.log ε + ConformalDimension.Chaos.sphVarConst 2 4 + 1)))) +
      ENNReal.ofReal (C * Real.exp (-c * B ^ 2)) := by
  obtain ⟨c, C, hc, hC, htail⟩ := tail_heat 2
  refine ⟨c, C, hc, hC, fun ε hε hε1 z hz A B hA hB => ?_⟩
  have hsub : ∀ᵐ g ∂normLGFLaw 2,
      (∃ w : ℂ, ‖w - z‖ ≤ 2 * ε ∧ A + B < |heatMollify ε (toC g) w|) →
      A < |sphereAvg g ε (iso z)| ∨
        ∃ w : ℂ, ‖w‖ ≤ 2 ∧ B < |heatMollify 1 (toC (resc ε (iso z) g)) w| := by
    filter_upwards [heat_resc hε hε (iso z)] with g hg
    rintro ⟨w, hw, hlt⟩
    by_contra hn
    simp only [not_or, not_lt, not_exists, not_and] at hn
    let v : ℂ := (w - z) / (ε : ℂ)
    have hv : ‖v‖ ≤ 2 := by
      dsimp [v]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ hε]
      exact hw
    have he : z + (ε : ℂ) * v = w := by
      dsimp [v]
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
      <;> ring
    have hh := hg v
    rw [iso.symm_apply_apply, he, div_self hε.ne'] at hh
    rw [hh] at hlt
    exact (not_lt_of_ge ((abs_add_le _ _).trans (add_le_add (hn.2 v hv) hn.1)))
      (by simpa [add_comm] using hlt)
  have hs := (measure_mono_ae hsub).trans (measure_union_le _ _)
  exact hs.trans (add_le_add (sphere_tail hε hε1 (by simpa using hz) hA)
    ((prob_resc_le hε (iso z) _).trans (htail B hB)))

end CriticalFK.P383
