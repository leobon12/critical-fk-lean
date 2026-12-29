import CriticalFK.P202SideLaw

/-! HF7: the joint, rather than just marginal, Gaussian character on the
two sides of a retained wall. This is the independence clause needed when
the complementary arm is integrated out. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P204
open S10 P202

/-- `SideGaussian` identifies the joint conditional character of both
side restrictions. The finite window is on the retained wall only. -/
theorem side_pair_character (hb : U6_1b) (p : Bool) {E : Set Wall}
    (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' E) < ∞)
    [IsFiniteMeasure (jl p E)] (φ ψ : PlaneTest) :
    ∀ᵐ W ∂(jl p E).fst,
      tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) →
      tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W) →
      (∫ h, cis (h φ + h ψ) ∂lk p E W) =
        charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
          (greenCov (points (sw .left W)) φ φ +
            greenCov (points (sw .right W)) ψ ψ) := by
  let A : Set Wall := {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) ∧
    tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W)}
  have hA : MeasurableSet A :=
    (measurableSet_sub_sw .left φ.hasCompactSupport.isCompact).inter
      (measurableSet_sub_sw .right ψ.hasCompactSupport.isCompact)
  have hcm : Measurable fun T : PlaneField => cis (T φ + T ψ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp
      ((measurable_distOn_apply φ).add (measurable_distOn_apply ψ))
  let G : Wall → ℂ := fun W =>
    charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
      (greenCov (points (sw .left W)) φ φ + greenCov (points (sw .right W)) ψ ψ)
  let f : Wall → ℂ := fun W => ∫ h, cis (h φ + h ψ) ∂lk p E W
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian
    fun_prop
  have hG : Measurable G := hcc.measurable.comp
    ((((measurable_datum .left).mul_const _).add
      ((measurable_datum .right).mul_const _)).prodMk
      ((measurable_green_sw .left φ).add (measurable_green_sw .right ψ)))
  have hGi : Integrable G ((jl p E).fst.restrict A) := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 ((ae_restrict_iff' hA).2 ?_)
    filter_upwards [ae_fst_valid hb p E] with W hW hWA
    apply norm_charGaussian_le
    have hl : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W .left) := by
      simpa only [sw_eq hW] using hWA.1
    have hr : tsupport (ψ : ℂ → ℝ) ⊆ points (sideWindow W .right) := by
      simpa only [sw_eq hW] using hWA.2
    rw [sw_eq hW, sw_eq hW]
    exact add_nonneg (P209.var_nonneg (s := .left) hW hl)
      (P209.var_nonneg (s := .right) hW hr)
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := Wall))).stronglyMeasurable.integral_kernel_prod_right'
      (κ := lk p E)
  have hfi : Integrable f ((jl p E).fst.restrict A) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun W => by
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  have heq : f =ᵐ[(jl p E).fst.restrict A] G := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun B hB _ => ?_
    have hBA := hB.inter hA
    have hi : Integrable (fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ))
        ((jl p E).fst ⊗ₘ lk p E) :=
      Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
    have h1 : ∫ W in B ∩ A, f W ∂(jl p E).fst =
        ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ) ∂((jl p E).fst ⊗ₘ lk p E) := by
      rw [Measure.setIntegral_compProd hBA MeasurableSet.univ hi.integrableOn]
      simp only [Measure.restrict_univ]
      rfl
    have hpre : Prod.snd ⁻¹' (B ∩ A) ∩ Prod.snd ⁻¹' E =
        (Prod.snd ⁻¹' (B ∩ A ∩ E) : Set PalmSample) := rfl
    have h2 : ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ)
        ∂((jl p E).fst ⊗ₘ lk p E) =
        ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E),
          cis (liftAtWall x.1.1 x.2 φ + liftAtWall x.1.1 x.2 ψ) ∂cam p := by
      rw [lk_joint, jl, setIntegral_map (f := fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ))
        (hBA.prod MeasurableSet.univ) (hcm.comp measurable_snd).aestronglyMeasurable
        (aem_pair hb p).restrict]
      have e : (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) ⁻¹'
          ((B ∩ A) ×ˢ univ) = Prod.snd ⁻¹' (B ∩ A) := by ext x; simp
      rw [e, Measure.restrict_restrict (measurable_snd hBA), hpre]
    have hE' : MeasurableSet (B ∩ A ∩ E) := hBA.inter hE
    have h3 := (hb p).1.2.2.2.2.2.2.2.1 (B ∩ A ∩ E) hE'
      ((measure_mono (preimage_mono inter_subset_right)).trans_lt hfin) φ ψ
      (fun W hW => ⟨hW.1.2.1.trans (sw_le .left W), hW.1.2.2.trans (sw_le .right W)⟩)
    have h4 : ∫ W in B ∩ A, G W ∂(jl p E).fst =
        ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), G x.2 ∂cam p := by
      rw [jl_fst hb, setIntegral_map hBA hG.aestronglyMeasurable measurable_snd.aemeasurable,
        Measure.restrict_restrict (measurable_snd hBA), hpre]
    rw [Measure.restrict_restrict hB, h1, h2, h3, h4]
    refine setIntegral_congr_ae (measurable_snd hE') ?_
    filter_upwards [P209.ae_valid hb p] with x hx _
    show _ = charGaussian _ _
    rw [sw_eq hx.1, sw_eq hx.1]
  filter_upwards [(ae_restrict_iff' hA).1 heq] with W hW hφ hψ
  exact hW ⟨hφ, hψ⟩

end CriticalFK.P204
