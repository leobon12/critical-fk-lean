import CriticalFK.P421ScalarPaths
import CriticalFK.P34MomentFinal
import CriticalFK.F04PairMarkov
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

theorem cauchy_scalarMax_moment {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (c t : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ),
      MoT.Lev.IsLevy X μ → (∀ s, μ.map (X s) = cauchyMeasure 0 (c*s)) →
      (∫⁻ ω, ENNReal.ofReal (1+(scalarMax (fun s => X s ω) t)^θ) ∂μ) ≤
        ENNReal.ofReal K := by
  let G : ℝ := 2^θ/(1-2^(θ-1))
  have hG : 0 < G := div_pos (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  refine ⟨2+16*c*(t+1)*G, by positivity, fun Ω _ μ _ X hX hlaw => ?_⟩
  obtain ⟨Y, hm, hc, h0, hY, he⟩ := P34.exists_regular hX
  have hYlaw s : μ.map (Y s) = cauchyMeasure 0 (c*s) := by
    rw [← hlaw s]
    exact Measure.map_congr (he.mono fun ω h => (h s).symm)
  have he' : (∫⁻ ω, ENNReal.ofReal (1+(scalarMax (fun s => X s ω) t)^θ) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (1+(scalarMax (fun s => Y s ω) t)^θ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [he] with ω hω
    rw [show (fun s => X s ω) = fun s => Y s ω from funext hω]
  rw [he']
  have hMm : Measurable (fun ω => scalarMax (fun s => Y s ω) t) :=
    (measurable_scalarMax t).comp (measurable_pi_iff.mpr hm)
  have htail (z : ℝ) (hz : 0 < z) :
      μ {ω | z < scalarMax (fun s => Y s ω) t} ≤
        ENNReal.ofReal (16*c*(t+1)/z) := by
    refine (measure_mono ?_).trans (P34.maximal hm h0 hY hYlaw (t+1) hz)
    intro ω hω
    by_contra hne
    have hle : P34.dsup (fun s => |Y s ω|) (t+1) ≤ z :=
      P34.dsup_le fun s hs hst => le_of_not_gt (fun h => hne ⟨s, hs, hst, h⟩)
    have hp := P34.sup_le_dsup ((hc ω).continuous_comp continuous_abs)
      (show t < t+1 by simp)
    change z < scalarMax (fun s => Y s ω) t at hω
    rw [scalarMax_eq (hc ω)] at hω
    exact not_lt.mpr (hp.trans hle) hω
  have H := P34.moment_of_tail (μ := μ) hMm (fun ω => scalarMax_nonneg _ t)
    (A := univ) (a := 1) (K := 16*c*(t+1)) (by positivity) zero_le_one
    hθ hθ1 (by simp) (fun k => by simpa using htail (2^k) (by positivity))
  simpa only [Measure.restrict_univ, mul_one, G] using H

theorem cauchy_same_horizon_moment {l θ U : ℝ} {c s : ℝ≥0}
    (hl : 0 < l) (hl1 : l < 1/2) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hU : 0 < U) (hc : 0 < c) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ),
      (∀ ω, IsCadlag (fun t => X t ω)) → MoT.Lev.IsLevy X μ →
      (∀ t, μ.map (X t) = cauchyMeasure 0 (c*t)) →
      ∀ u, 0 < u → u ≤ U →
      (∫⁻ ω in {ω | scalarSurvives (fun t => X t ω) s u},
        ENNReal.ofReal (1+(scalarMax (fun t => X t ω) s)^θ) ∂μ) ≤
          ENNReal.ofReal (K*u^l) := by
  obtain ⟨K, hK, H⟩ := P34.cauchy_survival_moment l θ U (c*s)
    hl hl1 hθ hθ1 hU (mul_pos hc hs)
  refine ⟨K, hK, fun Ω _ μ _ X hcad hX hlaw u hu huU => ?_⟩
  have hlaw' t : μ.map (fun ω => X (s*t) ω) = cauchyMeasure 0 ((c*s)*t) := by
    rw [hlaw, mul_assoc]
  have H' := (H Ω μ inferInstance (fun t ω => X (s*t) ω)
    (P34.levy_time hX s) hlaw' u hu huU).2
  have he : {ω | S22.pathSurvives (fun t => X (s*t) ω) 1 u} =
      {ω | scalarSurvives (fun t => X t ω) s u} := by
    ext ω
    exact scalarSurvives_time (hcad ω) hs u
  simp_rw [scalarMax_time (hcad _) hs] at H'
  rwa [he] at H'

end CriticalFK.P421
