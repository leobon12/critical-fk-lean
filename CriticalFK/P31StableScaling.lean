import CriticalFK.P31ScaledAtoms
import CriticalFK.P31ScalingCentering
import CriticalFK.P31ScalingLimits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma compensatedSum_scale (c r : ℝ) (skew : Bool) (ν : Measure JumpSpace)
    {t : ℝ≥0} (ht : 0 < t) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (he : a ^ r * (t : ℝ) = 1) :
    compensatedSum c r skew (scaleAtoms t a ν) δ 1 =
      a * compensatedSum c r skew ν (δ / a) t := by
  unfold compensatedSum
  rw [cutoffSum_scale ν ht ha, cutoffDrift_scale c r skew ha hδ he]
  simp only [NNReal.coe_one, one_mul]
  ring

theorem path_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N)
    {Y : Ω → Path} (hmY : Measurable Y)
    (heY : ∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (N ω))
    {t : ℝ≥0} (ht : 0 < t) :
    IdentDistrib (fun ω => (t : ℝ) ^ (-1 / (r : ℝ)) * eval (Y ω) t)
      (fun ω => eval (Y ω) 1) P P := by
  have := MoT.POIA.isProbabilityMeasure hN
  let a := (t : ℝ) ^ (-1 / (r : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (show (0 : ℝ) < t from ht) _
  have har : a ^ (r : ℝ) = (t : ℝ)⁻¹ :=
    stable_scale_power (lt_of_lt_of_le zero_lt_one r.property.1) ht
  have hat : a ^ (r : ℝ) * (t : ℝ) = 1 := by rw [har, inv_mul_cancel₀ (by exact_mod_cast ht.ne')]
  let Ns := fun ω => scaleAtoms t a (N ω)
  have hNs := scale_poisson hc.le r skew hN ht ha har
  have hms : Measurable Ns := (measurable_scaleAtoms t a).comp hm
  obtain ⟨Z, hmZ, heZ, hlevZ, huZ, hmaxZ, hpZ⟩ :=
    quantitative_path_construction hNs hms hc
  have hmaxY := path_small_maximal hc r skew hN hm heY
  have hA := inMeasure_const_mul
    (cutoff_point_in_measure hc r skew hmaxY (cutoff_scaled_tendsto ha) t) a
  have hB : TendstoInMeasure P
      (fun n ω => compensatedSum c r skew (Ns ω) (cutoff n) 1)
      atTop (fun ω => eval (Z ω) 1) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun n => ((measurable_compensatedSum c r (cutoff n) skew 1).comp hms).aestronglyMeasurable)
    exact huZ.mono fun ω h => (h 1).tendsto_at (mem_Iic.mpr le_rfl)
  have heAB : (fun ω => a * eval (Y ω) t) =ᵐ[P] (fun ω => eval (Z ω) 1) := by
    apply tendstoInMeasure_ae_unique hA
    convert hB using 1
    funext n ω
    exact (compensatedSum_scale c r skew (N ω) ht ha (cutoff_pos n) hat).symm
  have hread := (MoT.POIA.identDistrib hNs hN hms.aemeasurable hm.aemeasurable).comp
    (measurable_signedLimit c r skew 1)
  have hYm : ∀ s, Measurable (fun ω => eval (Y ω) s) := fun s =>
    (measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp
      ((GMCTilings.CadlagPath.measurable_eval s).comp hmY))
  have hZm : Measurable (fun ω => eval (Z ω) 1) :=
    (measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp
      ((GMCTilings.CadlagPath.measurable_eval 1).comp hmZ))
  exact (IdentDistrib.of_ae_eq ((hYm t).const_mul a).aemeasurable heAB).trans
    ((IdentDistrib.of_ae_eq hZm.aemeasurable (heZ.mono fun ω h => congrFun h 1)).trans
      (hread.trans (IdentDistrib.of_ae_eq (hYm 1).aemeasurable
        (heY.mono fun ω h => congrFun h 1)).symm))

theorem path_stable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N)
    {Y : Ω → Path} (hmY : Measurable Y)
    (heY : ∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (N ω)) :
    MoT.Lev.IsStable r (fun t ω => eval (Y ω) t) P where
  toIsLevy := levy_congr (signed_levy hN hm hc.le)
    (heY.mono fun ω h t => (congrFun h t).symm)
  scale _ ht := path_scale hc r skew hN hm hmY heY ht

end CriticalFK.P31
