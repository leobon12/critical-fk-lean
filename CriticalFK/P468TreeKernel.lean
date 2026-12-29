import CriticalFK.P468TreeMean

/-! Gaussian kernels for stopped cutting trees and their finite-depth records. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr

/-- Finite laws of pairs with the same weighted characters agree. -/
theorem record_pair_ext {X : Type} [MeasurableSpace X] {μ ν : Measure (X × HField)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ S : Set X, MeasurableSet S → ∀ Φ : HTest,
      ∫ q in S ×ˢ (univ : Set HField), Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂μ =
        ∫ q in S ×ˢ (univ : Set HField), Complex.exp (Complex.I * (q.2 Φ : ℂ)) ∂ν) : μ = ν := by
  refine Measure.ext_prod fun {S K} hS hK => ?_
  have hm : ∀ ρ : Measure (X × HField), (ρ.restrict (S ×ˢ univ)).map Prod.snd K = ρ (S ×ˢ K) := fun ρ => by
    rw [Measure.map_apply measurable_snd hK, Measure.restrict_apply (measurable_snd hK)]
    congr 1; ext q; simp [and_comm]
  rw [← hm μ, ← hm ν]
  have hc : ∀ Φ : HTest, Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) := fun Φ =>
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (LQGMetric.measurable_distOn_apply Φ)))
  have e : (μ.restrict (S ×ˢ univ)).map Prod.snd = (ν.restrict (S ×ˢ univ)).map Prod.snd := by
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun k => ?_
    rw [integral_map measurable_snd.aemeasurable (hc _).aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable (hc _).aestronglyMeasurable]
    exact h S hS _
  rw [e]

/-- The Gaussian field law for any stopped tree, including nonconstant data
on the two banks of a boundary cell. -/
theorem cut_kernel {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) :
    ∃ K : Kernel Om HField, IsMarkovKernel K ∧ ∀ ω (Φ : HTest),
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
        Complex.exp (∑' ν, T.term Φ A ω ν) := by
  obtain ⟨K, hK, hc⟩ := exists_kernel (D := T.rg A) (m := cutMean T A)
    (fun ω => ⟨h.rg_open A ω, h.rg_sub A ω⟩)
    (fun ω => (measurable_cutMean h A).comp measurable_prodMk_left)
    (cutMean_le h A) (fun Φ => by
      simp only [← cutMean_sum h Φ]
      exact Complex.measurable_exp.comp (Measurable.tsum fun ν => h.mterm Φ A ν))
  exact ⟨K, hK, fun ω Φ => (hc ω Φ).trans (cutMean_sum h Φ).symm⟩

/-- Retain all curves at depth at most `d`. -/
def cutRecord (d : ℕ) (ω : Om) : Om := fun ν => if ν.length ≤ d then ω ν else default

theorem measurable_cutRecord (d : ℕ) : Measurable (cutRecord d) := by
  apply measurable_pi_iff.2
  intro ν
  by_cases hn : ν.length ≤ d
  · simpa only [cutRecord, if_pos hn] using (measurable_pi_apply ν : Measurable fun ω : Om => ω ν)
  · simp only [cutRecord, if_neg hn]
    exact measurable_const

theorem cutRecord_update (d : ℕ) {μ : Nd} (hμ : d < μ.length) (ω : Om) (c : Curve) :
    cutRecord d (Function.update ω μ c) = cutRecord d ω := by
  funext ν
  unfold cutRecord
  split_ifs with hν
  · exact Function.update_of_ne (fun he => by subst ν; omega) _ _
  · rfl

theorem record_char_map {X : Type} [MeasurableSpace X] {P : Measure Om}
    [IsProbabilityMeasure P] (K : Kernel Om HField) [IsMarkovKernel K]
    {f : Om → X} (mf : Measurable f) {S : Set X} (hS : MeasurableSet S) (Φ : HTest) :
    ∫ q in S ×ˢ (univ : Set HField), Complex.exp (Complex.I * (q.2 Φ : ℂ))
      ∂((P ⊗ₘ K).map fun q => (f q.1, q.2)) =
      ∫ ω, (S.indicator (fun _ => (1 : ℂ)) (f ω)) *
        (∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω) ∂P := by
  have hf : Measurable fun q : Om × HField => (f q.1, q.2) :=
    (mf.comp measurable_fst).prodMk measurable_snd
  have hc : Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (LQGMetric.measurable_distOn_apply Φ)))
  have hb : ∀ u : HField, ‖Complex.exp (Complex.I * (u Φ : ℂ))‖ ≤ 1 := fun u => by
    rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  have hc1 : Measurable fun q : X × HField => Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    hc.comp measurable_snd
  have hc2 : Measurable fun q : Om × HField => Complex.exp (Complex.I * (q.2 Φ : ℂ)) :=
    hc.comp measurable_snd
  rw [setIntegral_map (hS.prod MeasurableSet.univ) hc1.aestronglyMeasurable hf.aemeasurable]
  have he : (fun q : Om × HField => (f q.1, q.2)) ⁻¹' (S ×ˢ univ) =
      (f ⁻¹' S) ×ˢ (univ : Set HField) := by ext q; simp
  rw [he]
  rw [show (∫ q in (f ⁻¹' S) ×ˢ (univ : Set HField),
      Complex.exp (Complex.I * (((f q.1, q.2) : X × HField).2 Φ : ℂ)) ∂(P ⊗ₘ K)) = _ from
    Measure.setIntegral_compProd (mf hS) MeasurableSet.univ
      (Integrable.of_bound hc2.aestronglyMeasurable 1
        (ae_of_all _ fun q => hb q.2)).integrableOn, ← integral_indicator (mf hS)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : f ω ∈ S
  · simp only [indicator_of_mem (show ω ∈ f ⁻¹' S from hω), indicator_of_mem hω,
      one_mul, Measure.restrict_univ]
  · simp only [indicator_of_notMem (show ω ∉ f ⁻¹' S from hω), indicator_of_notMem hω, zero_mul]

/-- Completing a stopped tree does not change its finite-depth curve-field law. -/
theorem kernel_record_eq {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) (d : ℕ)
    (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0)
    (K L : Kernel Om HField) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' ν, T.term Φ A ω ν))
    (hL : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂L ω =
      Complex.exp (∑' ν, T.term Φ (A ∩ {ν | ν.length ≤ d}) ω ν)) :
    (T.P ⊗ₘ K).map (fun q => (cutRecord d q.1, q.2)) =
      (T.P ⊗ₘ L).map (fun q => (cutRecord d q.1, q.2)) := by
  have hP := h.prob
  apply record_pair_ext
  intro S hS Φ
  rw [record_char_map K (measurable_cutRecord d) hS Φ,
    record_char_map L (measurable_cutRecord d) hS Φ]
  simp only [hK, hL]
  apply limit_weight h Φ ((measurable_const.indicator hS).comp (measurable_cutRecord d))
  · intro ω
    simp only [Function.comp_apply]
    by_cases hω : cutRecord d ω ∈ S
    · rw [indicator_of_mem hω]; simp
    · rw [indicator_of_notMem hω]; simp
  · intro μ hμ ω c
    simp only [Function.comp_apply]
    rw [cutRecord_update d hμ]
  · exact hfull

end CriticalFK.P468

#print axioms CriticalFK.P468.cut_kernel
#print axioms CriticalFK.P468.kernel_record_eq
