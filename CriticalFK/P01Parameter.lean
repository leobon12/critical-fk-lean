import GeodesicThickness.LnkCC
import ThickPoints.JnMain
import ThickPoints.QqTrace
import ChargeContinuity.B7
import SupercriticalLQGUniqueness.Frozen.Exists_strongLQGMetric_lfppLimit

/-! The critical parameter exists, and its strong metric hypotheses are inhabited.
The intermediate value argument uses the continuous canonical charge and its
small- and large-parameter bounds; no critical metric regularity is used. -/
set_option autoImplicit false
open SupercriticalLQGUniqueness
open LQGMetric (DistC)

namespace CriticalFK.P01

private theorem planar_charge {t : ℝ} (ht : 0 < t) :
    IsLFPPExponent ⟨t, ht⟩ (GeodesicThickness.qD 2 t) := by
  obtain ⟨q, hq⟩ := GeodesicThickness.Exm.exists_isLibCharge (d := 2) le_rfl ht
  rw [GeodesicThickness.Exm.qD_eq hq (GeodesicThickness.Lnk.isExponent hq)]
  rcases hq with ⟨_, ⟨hd, _⟩ | ⟨_, h⟩⟩
  · omega
  · exact h

private theorem charge_lower {t : ℝ} (ht : 0 < t) :
    1 / t - 2 ≤ GeodesicThickness.qD 2 t := by
  obtain ⟨K⟩ := ChargeContinuity.SkelS.exists_noiseKernel (d := 2)
  have key : ∀ ψ : ℝ, ∃ D : PositiveQMetric.Distribution 2 →
      PositiveQMetric.LSCMetric (PositiveQMetric.Space 2),
      0 < ψ → ChargeContinuity.IsMetricAssignment K ψ
        (ψ * GeodesicThickness.qD 2 ψ) D := fun ψ => by
    by_cases hψ : 0 < ψ
    · obtain ⟨D, hD, -⟩ :=
        (GeodesicThickness.Skel.joinA0 GeodesicThickness.Lnk.a6b le_rfl ψ hψ).2
      exact ⟨D, fun _ => ChargeContinuity.Proofs.canonical_isMetricAssignment K
        (GeodesicThickness.Lnk.canonical
          (GeodesicThickness.Skel.CC.canonical_of le_rfl
            GeodesicThickness.Lnk.a6b hψ hD))⟩
    · exact ⟨fun _ =>
        (GeodesicThickness.Exm.exists_isStrongMetric
          (GeodesicThickness.Exm.exists_isLibCharge (d := 2) le_rfl one_pos).choose_spec).choose 0,
        fun h => absurd h hψ⟩
  choose D hD using key
  have h := ChargeContinuity.B7.charge_lower (d := 2) le_rfl (K := K)
    (χ := fun ψ => ψ * GeodesicThickness.qD 2 ψ) (D := D) hD ht
  simpa [ChargeContinuity.Skel.chg, mul_div_cancel_left₀ _ ht.ne'] using h

private theorem charge_upper {t : ℝ} (ht : 0 < t) :
    GeodesicThickness.qD 2 t ≤ 2 / t := by
  obtain ⟨q, hq⟩ := GeodesicThickness.Exm.exists_isLibCharge (d := 2) le_rfl ht
  rw [GeodesicThickness.Exm.qD_eq hq (GeodesicThickness.Lnk.isExponent hq)]
  have hK := ThickPoints.ST.isBandKernel_ballKernel (d := 2)
  have hu := ThickPoints.Nk.charge_le ThickPoints.Nk.main_S1 le_rfl hK
    (ThickPoints.Qq.bandSlope_alphaC le_rfl hK) hq
  simpa [ThickPoints.Jn.alphaC_two] using hu

/-- There is a positive critical LFPP parameter. -/
theorem exists_critical_parameter :
    ∃ ξ : Set.Ioi (0 : ℝ), IsLFPPExponent ξ 2 := by
  have hlo : (2 : ℝ) ≤ GeodesicThickness.qD 2 (1 / 8) := by
    linarith [charge_lower (t := 1 / 8) (by norm_num)]
  have hhi : GeodesicThickness.qD 2 2 ≤ 2 := by
    linarith [charge_upper (t := 2) (by norm_num)]
  obtain ⟨t, ht, he⟩ := (convex_Ioi (0 : ℝ)).isPreconnected.intermediate_value
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 / 8 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (GeodesicThickness.Lnk.charge_continuousOn (d := 2) le_rfl) ⟨hhi, hlo⟩
  refine ⟨⟨t, ht⟩, ?_⟩
  have h : IsLFPPExponent ⟨t, ht⟩ (GeodesicThickness.qD 2 t) := planar_charge ht
  rw [he] at h
  exact @h

/-- The hypotheses of the topology theorem have a metric witness. -/
theorem exists_critical_metric :
    ∃ (ξ : Set.Ioi (0 : ℝ)) (D : DistC → LSCMetric),
      IsLFPPExponent ξ 2 ∧ IsStrongLQGMetric ξ 2 D := by
  obtain ⟨ξ, hQ⟩ := exists_critical_parameter
  obtain ⟨D, hD, -⟩ := exists_strongLQGMetric_lfppLimit ξ 2 hQ
  exact ⟨ξ, D, hQ, hD⟩

end CriticalFK.P01

#print axioms CriticalFK.P01.exists_critical_parameter
#print axioms CriticalFK.P01.exists_critical_metric
