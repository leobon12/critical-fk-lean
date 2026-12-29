import CriticalFK.P1096Fibre
import CriticalFK.P202Fibre
import CriticalFK.P201Window
import CriticalFK.P1152Kernel

/-! The conditional characters of the full record, disintegrated at the
parent code: first on a countable algebra and countably many tests, then on
the whole record and for every test. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1152
open S10 P801 P1096

theorem continuous_charGaussian : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
  unfold charGaussian
  fun_prop

theorem greenCov_nonneg {U O : Window} (hU : LQGMetric.ZBAdmissible U) (hO : O ≤ U)
    (φ : Test U) : 0 ≤ greenCov (points O) φ φ := by
  have h := Lib.N22_1Fin.greenCov_nonneg hU (K := (points O)ᶜ) O.isOpen.isClosed_compl φ
  rwa [sdiff_compl, inter_eq_right.mpr (show points O ⊆ points U from hO)] at h

theorem adm (X : ParentSample) : LQGMetric.ZBAdmissible X.U :=
  LQGMetric.zbAdmissible_of_isBounded X.bounded.2

/-- The random window of the parent sample. -/
def wdw (X : ParentSample) (y : X.Ω) : Window := (X.parent y).1.1 ⊓ X.E y

/-- The difference of the two characters. -/
def gap (X : ParentSample) (φ : Test X.U) (y : X.Ω) : ℂ :=
  cis (X.h y φ) - charGaussian (X.g y φ) (greenCov (points (wdw X y)) φ φ)

/-- What is used of a measure on the carrier. -/
structure Good (X : ParentSample) (Q : Measure X.Ω) : Prop where
  prob : IsProbabilityMeasure Q
  sub : ∀ᵐ y ∂Q, wdw X y ≤ X.U

theorem measurable_wdw (X : ParentSample) : Measurable (wdw X) := X.full.om.mono X.full.le le_rfl

theorem measurable_cis (X : ParentSample) (φ : Test X.U) :
    Measurable fun y => cis (X.h y φ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp
    ((LQGMetric.measurable_distOn_apply φ).comp X.measurable_h)

theorem aem_char {X : ParentSample} {Q : Measure X.Ω} (hQ : Good X Q) (φ : Test X.U) :
    AEStronglyMeasurable
      (fun y => charGaussian (X.g y φ) (greenCov (points (wdw X y)) φ φ)) Q := by
  have h2 : ∀ᵐ W ∂Q.map (wdw X), W ≤ X.U :=
    (ae_map_iff (measurable_wdw X).aemeasurable (Lib.N25_1.measurableSet_le_window X.U)).2 hQ.sub
  have h3 := (Lib.N25_1.aemeasurable_greenCov_window h2 φ).comp_measurable (measurable_wdw X)
  have h4 : Measurable fun y => X.g y φ :=
    (LQGMetric.measurable_distOn_apply φ).comp (X.full.gm.mono X.full.le le_rfl)
  exact (continuous_charGaussian.measurable.comp_aemeasurable
    (h4.aemeasurable.prodMk h3)).aestronglyMeasurable

theorem int_cis {X : ParentSample} {Q : Measure X.Ω} (hQ : Good X Q) (φ : Test X.U) :
    Integrable (fun y => cis (X.h y φ)) Q := by
  have := hQ.prob
  exact Integrable.of_bound (measurable_cis X φ).aestronglyMeasurable 1
    (ae_of_all _ fun y => (Lib.N27_1Fin.norm_cis_one _).le)

theorem int_char {X : ParentSample} {Q : Measure X.Ω} (hQ : Good X Q) (φ : Test X.U) :
    Integrable (fun y => charGaussian (X.g y φ) (greenCov (points (wdw X y)) φ φ)) Q := by
  have := hQ.prob
  refine Integrable.of_bound (aem_char hQ φ) 1 ?_
  filter_upwards [hQ.sub] with y hy
  exact P202.norm_charGaussian_le _ (greenCov_nonneg (adm X) hy φ)

theorem int_gap {X : ParentSample} {Q : Measure X.Ω} (hQ : Good X Q) (φ : Test X.U) :
    Integrable (gap X φ) Q := (int_cis hQ φ).sub (int_char hQ φ)

theorem good_self (X : ParentSample) : Good X X.P where
  prob := X.probability
  sub := by
    filter_upwards [X.ae_parent_subset] with y hy
    exact inf_le_left.trans hy

theorem good_fibre (X : ParentSample) : ∀ᵐ x ∂X.P, Good X (X.law x) := by
  filter_upwards [X.ae_fibre (good_self X).sub] with x hx
  exact ⟨inferInstance, hx⟩

/-- The original identities, as vanishing integrals of the difference. -/
theorem root_zero (X : ParentSample) (A : Set X.Ω) (hA : MeasurableSet[X.record] A)
    (hAG : A ⊆ X.G) (φ : Test X.U) : ∫ y in A, gap X φ y ∂X.P = 0 := by
  unfold gap
  rw [integral_sub (int_cis (good_self X) φ).integrableOn
    (int_char (good_self X) φ).integrableOn, sub_eq_zero]
  exact X.full.cond A hA hAG φ

/-- Pointwise convergence of the two characters along the tests. -/
theorem tendsto_point (X : ParentSample) {y : X.Ω} (hy : wdw X y ≤ X.U)
    {ψ : ℕ → Test X.U} {φ : Test X.U} (hj : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun i => gap X (ψ i) y) atTop (𝓝 (gap X φ y)) := by
  have h1 : Tendsto (fun i => X.h y (ψ i)) atTop (𝓝 (X.h y φ)) :=
    ((X.h y).continuous.tendsto φ).comp hj
  have h2 : Tendsto (fun i => X.g y (ψ i)) atTop (𝓝 (X.g y φ)) :=
    ((X.g y).continuous.tendsto φ).comp hj
  have h3 := Lib.N27_1Fin.tendsto_cov (adm X) hy hj
  have h4 := (Lib.N27_1Fin.cis_cont.tendsto _).comp h1
  have h5 := (continuous_charGaussian.tendsto _).comp (h2.prodMk_nhds h3)
  exact h4.sub h5

/-- Convergence of the tests carries over to the integrals. -/
theorem tendsto_gap {X : ParentSample} {Q : Measure X.Ω} (hQ : Good X Q) (A : Set X.Ω)
    {ψ : ℕ → Test X.U} {φ : Test X.U} (hj : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun i => ∫ y in A, gap X (ψ i) y ∂Q) atTop (𝓝 (∫ y in A, gap X φ y ∂Q)) := by
  have := hQ.prob
  refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun k => (int_gap hQ _).aestronglyMeasurable.restrict) (integrable_const _)
    (fun k => ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
  · filter_upwards [hQ.sub] with y hy
    refine (norm_sub_le _ _).trans ?_
    have a1 := (Lib.N27_1Fin.norm_cis_one (X.h y (ψ k))).le
    have a2 := P202.norm_charGaussian_le (X.g y (ψ k))
      (greenCov_nonneg (adm X) hy (ψ k))
    linarith
  · filter_upwards [hQ.sub] with y hy
    exact tendsto_point X hy hj

/-- All sets of the record in the marked event, and all tests. -/
theorem fibre_all (X : ParentSample) : ∀ᵐ x ∂X.P,
    ∀ A : Set X.Ω, MeasurableSet[X.record] A → A ⊆ X.G → ∀ φ : Test X.U,
      ∫ y in A, gap X φ y ∂X.law x = 0 := by
  have : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have h1 : ∀ᵐ x ∂X.P, ∀ A : Set X.Ω, MeasurableSet[X.record] A → A ⊆ X.G →
      ∀ j : ℕ × ℕ, ∫ y in A, gap X (LQGMetric.distGen X.U j) y ∂X.law x = 0 :=
    ae_condDistrib_setIntegral X.record X.countable_record X.full.le X.measurable_parent
      X.full.success (fun j => gap X (LQGMetric.distGen X.U j))
      (fun j => int_gap (good_self X) _)
      (by filter_upwards [good_fibre X] with x hx j using int_gap hx _)
      (fun j A hA hAG => root_zero X A hA hAG _)
  filter_upwards [h1, good_fibre X] with x hx hQ A hA hAG φ
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ
  exact tendsto_nhds_unique (tendsto_gap hQ A hj)
    (tendsto_const_nhds.congr fun i => (hx A hA hAG (j i)).symm)

end CriticalFK.P1152
