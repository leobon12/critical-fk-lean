import CriticalFK.P25Chart

/-! P25: a two-valued coupling in a bounded domain gives a local set in the half-plane with its
mean, in the form which `P25Union` uses. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal
namespace CriticalFK.P25
open S10

/-- The mean of a layer, cut at the height `m`: a bounded function for every layer. -/
def lm (U : Window) (m c : ℝ) (A : Layer) (z : ℂ) : ℝ := max (-m) (min m (layerMean U A z - c))

theorem abs_lm {U : Window} {m c : ℝ} (hm : 0 ≤ m) (A : Layer) (z : ℂ) : |lm U m c A z| ≤ m := by
  rw [lm, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem lm_eq {U : Window} {m c : ℝ} {A : Layer} {z : ℂ} (h : |layerMean U A z - c| ≤ m) :
    lm U m c A z = layerMean U A z - c := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [lm, min_eq_right h2, max_eq_right h1]

theorem measurable_lm (U : Window) (m c : ℝ) : Measurable fun p : Layer × ℂ => lm U m c p.1 p.2 := by
  have e : Measurable fun p : Layer × ℂ => (((U, p.1), p.2) : (Window × Layer) × ℂ) :=
    Measurable.prodMk (Measurable.prodMk (measurable_const (a := U)) measurable_fst) measurable_snd
  have h : Measurable fun p : Layer × ℂ => layerMean U p.1 p.2 := by
    have := P202.measurable_layerMean.comp e
    exact this
  exact measurable_const.max (measurable_const.min (h.sub_const c))

theorem lm_loc {U : Window} {m c : ℝ} (hm : 0 ≤ m) (A : Layer) (s : Set ℂ) :
    LocallyIntegrableOn (lm U m c A) s := by
  refine LocallyIntegrable.locallyIntegrableOn ?_ s
  refine (locallyIntegrable_const m).mono
    ((measurable_lm U m c).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm]
  exact abs_lm hm A z

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))

/-- The field in the half-plane. -/
def fieldH (c : ℝ) (h : Fld U) : Fld hWin := distPullback hφ (h - regular U fun _ => c)

/-- The mean in the half-plane. -/
def meanH (m c : ℝ) (A : Layer) : Fld hWin := distPullback hφ (regular U (lm U m c A))

/-- The mean as a function. -/
def valH (φ : ℂ → ℂ) (U : Window) (m c : ℝ) (A : Layer) (y : ℂ) : ℝ := lm U m c A (φ y)

theorem meanH_apply {m c : ℝ} (hm : 0 ≤ m) (A : Layer) (ψ : HTest) :
    meanH hφ m c A ψ = ∫ y, valH φ U m c A y * ψ y := by
  change regular U (lm U m c A) (confPushTest hφ ψ) = _
  rw [Lib.N25_2.regular_apply (lm_loc hm A _),
    integral_mul_confPushTest hφ ψ]
  rfl

theorem meanH_eq {m c : ℝ} (hm : 0 ≤ m) (A : Layer) (ψ : HTest) :
    meanH hφ m c A ψ = ∫ z, lm U m c A z * confPushTest hφ ψ z := by
  change regular U (lm U m c A) (confPushTest hφ ψ) = _
  rw [Lib.N25_2.regular_apply (lm_loc hm A _)]

theorem measurable_meanH {m c : ℝ} (hm : 0 ≤ m) : Measurable (meanH hφ m c) := by
  refine measurable_distOn_iff.2 fun ψ => ?_
  simp_rw [meanH_eq hφ hm]
  have h : StronglyMeasurable fun p : Layer × ℂ => lm U m c p.1 p.2 * confPushTest hφ ψ p.2 :=
    ((measurable_lm U m c).mul ((confPushTest hφ ψ).continuous.measurable.comp
      measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

theorem fieldH_apply (c : ℝ) (h : Fld U) (ψ : HTest) :
    fieldH hφ c h ψ = h (confPushTest hφ ψ) - ∫ z, c * confPushTest hφ ψ z := by
  change h (confPushTest hφ ψ) - regular U (fun _ => c) (confPushTest hφ ψ) = _
  rw [Lib.N25_2.regular_apply (P202.locInt_const c _)]

include hφ in
theorem measurable_setH : Measurable[_, hittingSigma] fun A : Layer => setH φ A.trace := by
  refine @measurable_generateFrom Layer (Set ℂ) _ _ _ ?_
  rintro _ ⟨O, hO, hOH, rfl⟩
  have e : (fun A : Layer => setH φ A.trace) ⁻¹' {S | (S ∩ O).Nonempty} =
      {A : Layer | (A.trace ∩ φ '' O).Nonempty} := by
    ext A; exact setH_hit hφ hOH
  rw [e]
  exact P202.measurable_layer_hit (image_open hφ hO hOH)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Fld U} {L : Ω → Layer} {c a b : ℝ}

theorem isGFF_fieldH (hb : Bornology.IsBounded (points U)) (hX : Measurable X)
    (h1 : P.map X = gffLaw U fun _ => c) :
    LQGMetric.IsZeroBoundaryGFF hWin (fun ω => fieldH hφ c (X ω)) P := by
  have hU := LQGMetric.zbAdmissible_of_isBounded hb
  have hG := Lib.N25_2.gff_gffLaw hU (P202.locInt_const c _)
  have h2 : GFF P X fun _ => c := by
    refine Lib.N26_1Fin.gff_of_char hU (P202.locInt_const c _) hX fun θ => ?_
    have h := Lib.N26_1Fin.gff_char hU hG θ
    have hcm : Measurable fun T : Fld U => cis (T θ) :=
      Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply θ)
    rw [← h1] at h
    rw [← h, integral_map hX.aemeasurable (by exact hcm.aestronglyMeasurable)]
    rfl
  have h3 := ((Lib.N25_2.gff_iff (P202.locInt_const c _)).1 h2).2.2
  exact isZeroBoundaryGFF_distPullback hφ h3

/-- The conditional characteristic function given the layer. -/
theorem condChar (hL : Measurable L) (hX : Measurable X)
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω))) (θ : Test U)
    (hm : Measurable fun A : Layer => greenCov (points U \ A.trace) θ θ)
    (hv0 : ∀ A : Layer, 0 ≤ greenCov (points U \ A.trace) θ θ) :
    P[fun ω => cis (X ω θ) | MeasurableSpace.comap L inferInstance] =ᵐ[P] fun ω =>
      charGaussian (∫ z, layerMean U (L ω) z * θ z) (greenCov (points U \ (L ω).trace) θ θ) := by
  have hle : MeasurableSpace.comap L inferInstance ≤ mΩ := hL.comap_le
  have hT : Measurable fun ω => (X ω, L ω) := hX.prodMk hL
  have hcm : Measurable fun T : Fld U => cis (T θ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply θ)
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hgm : Measurable fun A : Layer => charGaussian (∫ z, layerMean U A z * θ z)
      (greenCov (points U \ A.trace) θ θ) := hcc.measurable.comp ((P202.measurable_mean θ).prodMk hm)
  have hv : ∀ A : Layer, 0 ≤ greenCov (points U \ A.trace) θ θ := hv0
  have hgb : ∀ A : Layer, ‖charGaussian (∫ z, layerMean U A z * θ z)
      (greenCov (points U \ A.trace) θ θ)‖ ≤ 1 := fun A => P202.norm_charGaussian_le _ (hv A)
  have hi : ∀ {f : Ω → ℂ}, Measurable f → (∀ ω, ‖f ω‖ ≤ 1) → Integrable f P := fun hf hb =>
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have hcis : ∀ u : ℝ, ‖cis u‖ ≤ 1 := fun u => (Complex.norm_exp_ofReal_mul_I u).le
  have h2 := hP.2.2.2
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (hi (hcm.comp hX) fun ω => hcis _)
    (fun s _ _ => (hi (hgm.comp hL) fun ω => hgb _).integrableOn) ?_
    (hgm.comp (comap_measurable L)).aestronglyMeasurable).symm
  rintro _ ⟨B, hB, rfl⟩ -
  have h3 := h2 B hB θ
  rw [setIntegral_map (hB.preimage measurable_snd)
    (by exact (hcm.comp measurable_fst).aestronglyMeasurable) hT.aemeasurable,
    setIntegral_map (hB.preimage measurable_snd)
    (by exact (hgm.comp measurable_snd).aestronglyMeasurable) hT.aemeasurable] at h3
  exact h3.symm

end
end CriticalFK.P25
