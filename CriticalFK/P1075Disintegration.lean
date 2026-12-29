import CriticalFK.P1075Defs
import CriticalFK.P202SideLaw

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal Classical
namespace CriticalFK.P1075
open S10 P1013 P202

/-- Joint marked-wall and field law over a finite wall window. -/
def joint (Q : Measure WallSample) (L : PalmSample → PlaneField) (B : Set Wall) :
    Measure (Wall × PlaneField) := (wallWindow Q B).map fun x => (x.2, L x)

theorem joint_finite {Q : Measure WallSample} {L : PalmSample → PlaneField}
    {B : Set Wall} (hfin : wallCampbell Q (Prod.snd ⁻¹' B) < ∞) :
    IsFiniteMeasure (joint Q L B) := by
  have : IsFiniteMeasure (wallWindow Q B) := ⟨by
    change (wallCampbell Q).restrict (Prod.snd ⁻¹' B) univ < ∞
    rwa [Measure.restrict_apply_univ]⟩
  unfold joint
  infer_instance

/-- Conditional ambient field, retaining tests which cross the wall. -/
def fieldKernel (Q : Measure WallSample) (L : PalmSample → PlaneField) (B : Set Wall)
    [IsFiniteMeasure (joint Q L B)] : Kernel Wall PlaneField :=
  (joint Q L B).condKernel

instance (Q : Measure WallSample) (L : PalmSample → PlaneField) (B : Set Wall)
    [IsFiniteMeasure (joint Q L B)] : IsMarkovKernel (fieldKernel Q L B) := by
  unfold fieldKernel
  infer_instance

theorem kernel_joint (Q : Measure WallSample) (L : PalmSample → PlaneField) (B : Set Wall)
    [IsFiniteMeasure (joint Q L B)] :
    (joint Q L B).fst ⊗ₘ fieldKernel Q L B = joint Q L B := by
  unfold fieldKernel
  exact (joint Q L B).disintegrate _

theorem joint_fst {Q : Measure WallSample} {L : PalmSample → PlaneField}
    (hm : Measurable L) (B : Set Wall) :
    (joint Q L B).fst = (wallWindow Q B).map Prod.snd := by
  unfold Measure.fst joint
  rw [Measure.map_map measurable_fst (measurable_snd.prodMk hm)]
  rfl

theorem ae_fst_valid {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) {L : PalmSample → PlaneField}
    (hm : Measurable L) (B : Set Wall) [IsFiniteMeasure (joint Q L B)] :
    ∀ᵐ W ∂(joint Q L B).fst, W.Valid := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure (wallWindow Q B) := by
    refine ⟨?_⟩
    have h := measure_lt_top (joint Q L B) univ
    unfold joint at h
    rwa [Measure.map_apply (measurable_snd.prodMk hm) MeasurableSet.univ] at h
  rw [joint_fst hm]
  exact ae_map_of measurable_snd (ae_restrict_of_ae (ae_counted_valid hQ))

section Characters
variable {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
  {L : PalmSample → PlaneField} (hm : Measurable L)
  (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
  {E : Set Wall} (hE : MeasurableSet E)
  (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
  [IsFiniteMeasure (joint Q L E)]
include hQ hm he hE hfin

/-- Two fixed tests retain the sum of the two variances. -/
theorem pair_one (φ ψ : PlaneTest) : ∀ᵐ W ∂(joint Q L E).fst,
    tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) →
    tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W) →
    ∫ h, cis (h φ + h ψ) ∂fieldKernel Q L E W =
      charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
        (greenCov (points (sw .left W)) φ φ + greenCov (points (sw .right W)) ψ ψ) := by
  set A : Set Wall := {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) ∧
    tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W)} with hAdef
  have hA : MeasurableSet A :=
    (measurableSet_sub_sw .left φ.hasCompactSupport.isCompact).inter
      (measurableSet_sub_sw .right ψ.hasCompactSupport.isCompact)
  suffices ha : ∀ᵐ W ∂(joint Q L E).fst, W ∈ A →
      ∫ h, cis (h φ + h ψ) ∂fieldKernel Q L E W =
        charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
          (greenCov (points (sw .left W)) φ φ + greenCov (points (sw .right W)) ψ ψ) by
    exact ha.mono fun W hw hφ hψ => hw ⟨hφ, hψ⟩
  refine (ae_restrict_iff' hA).1 ?_
  have hcm : Measurable fun T : PlaneField => cis (T φ + T ψ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp
      ((measurable_distOn_apply φ).add (measurable_distOn_apply ψ))
  let G : Wall → ℂ := fun W =>
    charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
      (greenCov (points (sw .left W)) φ φ + greenCov (points (sw .right W)) ψ ψ)
  let f : Wall → ℂ := fun W => ∫ h, cis (h φ + h ψ) ∂fieldKernel Q L E W
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian; fun_prop
  have hG : Measurable G := hcc.measurable.comp
    ((((measurable_datum .left).mul_const _).add ((measurable_datum .right).mul_const _)).prodMk
      ((measurable_green_sw .left φ).add (measurable_green_sw .right ψ)))
  have hGi : Integrable G ((joint Q L E).fst.restrict A) := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 ((ae_restrict_iff' hA).2 ?_)
    filter_upwards [ae_fst_valid hQ hm E] with W hW hWA
    refine norm_charGaussian_le _ ?_
    have hφ := hWA.1
    have hψ := hWA.2
    simp only [sw_eq hW] at hφ hψ ⊢
    exact add_nonneg (P209.var_nonneg hW hφ) (P209.var_nonneg hW hψ)
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := Wall))).stronglyMeasurable.integral_kernel_prod_right' (κ := fieldKernel Q L E)
  have hfi : Integrable f ((joint Q L E).fst.restrict A) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun W => by
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun B hB _ => ?_
  have hBA : MeasurableSet (B ∩ A) := hB.inter hA
  have hi : Integrable (fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ))
      ((joint Q L E).fst ⊗ₘ fieldKernel Q L E) :=
    Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  have h1 : ∫ W in B ∩ A, f W ∂(joint Q L E).fst =
      ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ)
        ∂((joint Q L E).fst ⊗ₘ fieldKernel Q L E) := by
    rw [Measure.setIntegral_compProd hBA MeasurableSet.univ hi.integrableOn]
    simp only [Measure.restrict_univ]
    rfl
  have hpre : Prod.snd ⁻¹' (B ∩ A) ∩ Prod.snd ⁻¹' E =
      (Prod.snd ⁻¹' (B ∩ A ∩ E) : Set PalmSample) := rfl
  have h2 : ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ)
      ∂((joint Q L E).fst ⊗ₘ fieldKernel Q L E) =
      ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), cis (L x φ + L x ψ) ∂wallCampbell Q := by
    rw [kernel_joint, joint, setIntegral_map
      (f := fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ))
      (hBA.prod MeasurableSet.univ) (hcm.comp measurable_snd).aestronglyMeasurable
      (measurable_snd.prodMk hm).aemeasurable]
    have e : (fun x : PalmSample => (x.2, L x)) ⁻¹' ((B ∩ A) ×ˢ univ) =
        Prod.snd ⁻¹' (B ∩ A) := by ext x; simp
    rw [e, wallWindow, Measure.restrict_restrict (measurable_snd hBA), hpre]
  have hE' : MeasurableSet (B ∩ A ∩ E) := hBA.inter hE
  have h3 := hQ.2.2.2.2.2.2.2.1 (B ∩ A ∩ E) hE'
    ((measure_mono (preimage_mono inter_subset_right)).trans_lt hfin) φ ψ
    (fun W hW => ⟨hW.1.2.1.trans (sw_le .left W), hW.1.2.2.trans (sw_le .right W)⟩)
  have h4 : ∫ W in B ∩ A, G W ∂(joint Q L E).fst =
      ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), G x.2 ∂wallCampbell Q := by
    rw [joint_fst hm, setIntegral_map hBA hG.aestronglyMeasurable measurable_snd.aemeasurable,
      wallWindow, Measure.restrict_restrict (measurable_snd hBA), hpre]
  rw [Measure.restrict_restrict hB, h1, h2, h4]
  calc
    _ = ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E),
        cis (liftAtWall x.1.1 x.2 φ + liftAtWall x.1.1 x.2 ψ) ∂wallCampbell Q := by
      apply setIntegral_congr_ae (measurable_snd hE')
      filter_upwards [he] with x hx _
      rw [hx]
    _ = _ := h3.trans (setIntegral_congr_ae (measurable_snd hE') (by
      filter_upwards [ae_counted_valid hQ] with x hx _
      dsimp [G]
      simp only [sw_eq hx]))

end Characters

#print axioms pair_one
#print axioms kernel_joint
end CriticalFK.P1075
