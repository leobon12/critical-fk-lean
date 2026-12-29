import CriticalFK.P1086Plan
import CriticalFK.P1112SideLaw
import CriticalFK.P1113
import ThickPoints.HaZero

/-! P1139: the conditional law of the lift on both sides of a wall, from `SideGaussian` alone, for any
kernel which disintegrates the joint law. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1139
open S10 P202

section Characters
variable {Q : Measure WallSample} (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid)
  (hL : AEMeasurable (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) (wallCampbell Q))
  (hG : SideGaussian (wallCampbell Q)) {E : Set Wall} (hE : MeasurableSet E)
  (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
  {K : Kernel Wall PlaneField} [IsMarkovKernel K]
  (hK : (((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd) ⊗ₘ K =
    ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map fun x => (x.2, liftAtWall x.1.1 x.2))

theorem window_finite (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞) :
    IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)) :=
  ⟨by rwa [Measure.restrict_apply_univ]⟩

/-- Arbitrary almost sure properties of the wall pass to its marginal. -/
theorem ae_wall {R : Wall → Prop} (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
    (h : ∀ᵐ x ∂wallCampbell Q, R x.2) :
    ∀ᵐ W ∂((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd, R W := by
  have := window_finite hfin
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  exact ThickPoints.Ha.ae_map_of_ae measurable_snd (ae_restrict_of_ae h)

include hv hL hG hE hfin hK

theorem pair_one (φ ψ : PlaneTest) :
    ∀ᵐ W ∂((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd,
    tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) →
    tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W) →
    ∫ h, cis (h φ + h ψ) ∂K W =
      charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
        (greenCov (points (sw .left W)) φ φ + greenCov (points (sw .right W)) ψ ψ) := by
  have := window_finite hfin
  set m := ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd with hm
  set A : Set Wall := {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) ∧
    tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W)} with hAdef
  have hA : MeasurableSet A :=
    (measurableSet_sub_sw .left φ.hasCompactSupport.isCompact).inter
      (measurableSet_sub_sw .right ψ.hasCompactSupport.isCompact)
  suffices ha : ∀ᵐ W ∂m, W ∈ A →
      ∫ h, cis (h φ + h ψ) ∂K W =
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
  let f : Wall → ℂ := fun W => ∫ h, cis (h φ + h ψ) ∂K W
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian; fun_prop
  have hG' : Measurable G := hcc.measurable.comp
    ((((measurable_datum .left).mul_const _).add ((measurable_datum .right).mul_const _)).prodMk
      ((measurable_green_sw .left φ).add (measurable_green_sw .right ψ)))
  have hGi : Integrable G (m.restrict A) := by
    refine Integrable.of_bound hG'.aestronglyMeasurable 1 ((ae_restrict_iff' hA).2 ?_)
    filter_upwards [ae_wall hfin hv] with W hW hWA
    refine norm_charGaussian_le _ ?_
    have hφ := hWA.1
    have hψ := hWA.2
    simp only [sw_eq hW] at hφ hψ ⊢
    exact add_nonneg (P209.var_nonneg hW hφ) (P209.var_nonneg hW hψ)
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := Wall))).stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have hfi : Integrable f (m.restrict A) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun W => by
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun B hB _ => ?_
  have hBA : MeasurableSet (B ∩ A) := hB.inter hA
  have hi : Integrable (fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ)) (m ⊗ₘ K) :=
    Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  have h1 : ∫ W in B ∩ A, f W ∂m = ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ) ∂(m ⊗ₘ K) := by
    rw [Measure.setIntegral_compProd hBA MeasurableSet.univ hi.integrableOn]
    simp only [Measure.restrict_univ]
    rfl
  have hpre : Prod.snd ⁻¹' (B ∩ A) ∩ Prod.snd ⁻¹' E =
      (Prod.snd ⁻¹' (B ∩ A ∩ E) : Set PalmSample) := rfl
  have h2 : ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ) ∂(m ⊗ₘ K) =
      ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E),
        cis (liftAtWall x.1.1 x.2 φ + liftAtWall x.1.1 x.2 ψ) ∂wallCampbell Q := by
    rw [hK, setIntegral_map
      (f := fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ))
      (hBA.prod MeasurableSet.univ) (hcm.comp measurable_snd).aestronglyMeasurable hL.restrict]
    have e : (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) ⁻¹' ((B ∩ A) ×ˢ univ) =
        Prod.snd ⁻¹' (B ∩ A) := by ext x; simp
    rw [e, Measure.restrict_restrict (measurable_snd hBA), hpre]
  have hE' : MeasurableSet (B ∩ A ∩ E) := hBA.inter hE
  have h3 := hG (B ∩ A ∩ E) hE'
    ((measure_mono (preimage_mono inter_subset_right)).trans_lt hfin) φ ψ
    (fun W hW => ⟨hW.1.2.1.trans (sw_le .left W), hW.1.2.2.trans (sw_le .right W)⟩)
  have h4 : ∫ W in B ∩ A, G W ∂m =
      ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), G x.2 ∂wallCampbell Q := by
    rw [hm, setIntegral_map hBA hG'.aestronglyMeasurable measurable_snd.aemeasurable,
      Measure.restrict_restrict (measurable_snd hBA), hpre]
  rw [Measure.restrict_restrict hB, h1, h2, h4]
  refine h3.trans (setIntegral_congr_ae (measurable_snd hE') ?_)
  filter_upwards [hv] with x hx _
  dsimp [G]
  simp only [sw_eq hx]

/-- **The side law**, for every disintegration of the wall and its lift. -/
theorem side_law (hp : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace) :
    ∀ᵐ W ∂((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd, W.Valid ∧ pole ∉ W.loop.trace ∧
      ∀ s, (K W).map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s := by
  have h1 := ae_all_iff.2 fun q => ae_all_iff.2 fun r =>
    pair_one hv hL hG hE hfin hK (P1112.core q) (P1112.core r)
  filter_upwards [h1, ae_wall hfin hv, ae_wall (R := fun W => pole ∉ W.loop.trace) hfin hp] with W h2 hW hpW
  simp only [sw_eq hW] at h2
  exact ⟨hW, hpW, P1113.side_of_pair hW hpW
    (P1112.prod_of_core (P209.sideWindow_adm hW .left) (P209.sideWindow_adm hW .right) _ _ h2)⟩

end Characters

end CriticalFK.P1139
