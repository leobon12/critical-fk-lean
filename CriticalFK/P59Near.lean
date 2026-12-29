import CriticalFK.P59Remainder
import CriticalFK.P59Iterated

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59
open S31

lemma localized_subcritical_limit (hR : S31.A3_Regularity) (hA : S31.A3_Masses)
    (hD : S31.D4_SubcriticalRemainder) (hS : S01.U2_1_Subcritical)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ b δ : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun T => (ceiling K t₀ b).indicator (yMass b δ T f)) atTop
      ((ceiling K t₀ b).indicator (fun h => (∫ x, f x ∂MoT.qArea (2 - δ) h) / δ)) := by
  have ht := (inMeasure_const_mul
    (inMeasure_sub (addMass_subcritical_limit hS ha hδ f hf)
      (remMass_limit hR hA hD ha hb hδ f hf)) δ⁻¹).indicator (ceiling K t₀ b)
  simp only [sub_zero] at ht
  apply TendstoInMeasure.congr' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop t₀] with T hT
    filter_upwards [subcritical_identity hA ha hb hT hδ f hf] with h hh
    by_cases hm : h ∈ ceiling K t₀ b
    · simp only [indicator_of_mem hm]
      rw [hh hm]; ring
    · simp only [indicator_of_notMem hm]
  · exact ae_of_all _ fun h => by
      by_cases hm : h ∈ ceiling K t₀ b
      · simp only [indicator_of_mem hm]; ring
      · simp only [indicator_of_notMem hm]

lemma near_parameter_eventually : ∀ᶠ γ : ℝ in 𝓝[<] (2 : ℝ), γ ∈ Ioo (1 : ℝ) 2 := by
  have h1 : ∀ᶠ γ : ℝ in 𝓝 (2 : ℝ), 1 < γ := lt_mem_nhds (by norm_num)
  exact (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

lemma near_parameter_tendsto :
    Tendsto (fun γ : ℝ => 2 - γ) (𝓝[<] (2 : ℝ)) (𝓝[Icc 0 1] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hc : Continuous (fun γ : ℝ => 2 - γ) := continuous_const.sub continuous_id
    have ht : Tendsto (fun γ : ℝ => 2 - γ) (𝓝[<] (2 : ℝ)) (𝓝 (2 - 2)) :=
      (hc.continuousAt (x := 2)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using ht
  · filter_upwards [near_parameter_eventually] with γ hγ
    constructor <;> linarith [hγ.1, hγ.2]

lemma near_limit_of_derivative (hR : S31.A3_Regularity) (hA : S31.A3_Masses)
    (hC : S31.C4_L2Cauchy) (hD1 : S31.D1_Ceilings) (hD2 : S31.D2_BadMass)
    (hE0 : S31.E0_JointAdditiveZero) (hD4 : S31.D4_SubcriticalRemainder)
    (hS : S01.U2_1_Subcritical) {z : ℂ} {r : ℝ} (hr : 0 < r)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ Metric.ball z r)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) {L : Fld (S01.diskWindow z r) → ℝ}
    (hL : TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop L) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun γ h => (∫ x, f x ∂MoT.qArea γ h) / (2 * (2 - γ))) (𝓝[<] (2 : ℝ)) L := by
  letI := diskLaw_probability z r
  obtain ⟨t₀, ha, hceil⟩ := hD1 z r hr K hK hKD
  have hz := (hE0 z r hr K hK hKD f hf).comp critical_time_tendsto
  apply inMeasure_localize
  intro η hη
  have hcompl : Tendsto (fun b => 1 - S01.diskLaw z r (ceiling K t₀ b)) atTop (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ≥0∞)) atTop (𝓝 1)) hceil
      (Or.inl (by simp))
  obtain ⟨b, hb, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hcompl.eventually (gt_mem_nhds hη))).exists
  let A := ceiling (U := S01.diskWindow z r) K t₀ b
  have hj : TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => A.indicator (yMass b (2 - p.1) p.2 f))
      ((𝓝[<] (2 : ℝ)) ×ˢ atTop) (A.indicator (fun h => 2 * L h)) :=
    (localized_joint_limit hA hC hD2 ha hb f hf hL hz).comp
      (ns := fun p : ℝ × ℝ => (2 - p.1, p.2))
      ((near_parameter_tendsto.comp tendsto_fst).prodMk tendsto_snd)
  have hiter : TendstoInMeasure (S01.diskLaw z r)
      (fun γ => A.indicator (fun h => (∫ x, f x ∂MoT.qArea γ h) / (2 - γ)))
      (𝓝[<] (2 : ℝ)) (A.indicator (fun h => 2 * L h)) := by
    apply inMeasure_iterated (X := fun γ T : ℝ => A.indicator
      (yMass (U := S01.diskWindow z r) b (2 - γ) T f)) hj
    filter_upwards [near_parameter_eventually] with γ hγ
    simpa only [sub_sub_cancel] using localized_subcritical_limit hR hA hD4 hS ha hb
      (show 2 - γ ∈ Ioc (0 : ℝ) 1 by constructor <;> linarith [hγ.1, hγ.2]) f hf
  have hn : TendstoInMeasure (S01.diskLaw z r)
      (fun γ => A.indicator (fun h => (∫ x, f x ∂MoT.qArea γ h) / (2 * (2 - γ))))
      (𝓝[<] (2 : ℝ)) (A.indicator L) := by
    have ht := inMeasure_const_mul hiter (1 / 2)
    convert ht using 1
    · funext γ h
      by_cases hh : h ∈ A
      · simp only [indicator_of_mem hh, div_eq_mul_inv, mul_inv_rev]; ring
      · simp only [indicator_of_notMem hh, mul_zero]
    · funext h
      by_cases hh : h ∈ A
      · simp only [indicator_of_mem hh, div_eq_mul_inv, mul_inv_rev]; ring
      · simp only [indicator_of_notMem hh, mul_zero]
  refine ⟨A, fun γ h => A.indicator (fun h => (∫ x, f x ∂MoT.qArea γ h) / (2 * (2 - γ))) h +
    Aᶜ.indicator L h, ?_, ?_, ?_⟩
  · rw [measure_compl₀ (hA z r K t₀ ha b hb).1 (measure_ne_top _ _), measure_univ]
    exact hsmall.le
  · simpa only [indicator_add_compl_apply] using inMeasure_add hn
      (inMeasure_const (l := 𝓝[<] (2 : ℝ)) (Aᶜ.indicator L))
  · exact Eventually.of_forall fun γ => ae_of_all _ fun h hh => by
      simp only [indicator_of_mem hh, indicator_of_notMem (notMem_compl_iff.2 hh), add_zero]

end CriticalFK.P59
