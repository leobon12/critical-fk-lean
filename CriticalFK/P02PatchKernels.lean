import CriticalFK.P02UniversalKernel
import CriticalFK.P02Certificates
import GaussianLQG.LQG.Bridge.Basic

/-! Reference kernels and Borel certificates for a compatible local atlas.
All choices in this file precede the locally absolutely continuous field law. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- The properties available before geometric pasting. -/
structure ReferenceKernels (ξ : ℝ) (D : DGMetric) (R : MetricRule) : Prop where
  measurable : ∀ U, Measurable (R U)
  homogeneous : ∀ U (h : Fld U) c p,
    R U (shift h c) p = ENNReal.ofReal (Real.exp (ξ * c)) * R U h p
  reference : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P → ∀ U : Window,
    ∀ᵐ ω ∂P, ∀ p : U × U, R U (LQGMetric.restrictTo U (h ω)) p =
      (D (h ω)).internal U p

theorem exists_reference_kernels (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (hD : IsCriticalDG ξ D) : ∃ R, ReferenceKernels ξ D R := by
  classical
  choose R hm hs hr using exists_universal_window_kernel ξ D hD
  exact ⟨R, hm, hs, fun {Ω _} P _ h hh U => hr U P h hh⟩

/-- A patch and all its rational subdisks come from one regular planar length
metric. The positive multiplier makes the certificate invariant under height. -/
def RegularPatch (R : MetricRule) (U : Window) (η : Fld U) : Prop :=
  ∃ (d : SupercriticalLQGUniqueness.LSCMetric) (a : ℝ), 0 < a ∧
    d.IsLengthSpace ∧ (∀ x y : ℂ, d.1 (x, y) < ∞) ∧ IsHomeomorph d.pt ∧
    (∀ p, R U η p = ENNReal.ofReal a * d.internal U p) ∧
    ∀ r : RationalDisk, 0 < r.2.2 →
      Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ) →
      ∀ p, R (diskWindow r) (restrictField (diskWindow r) η) p =
        ENNReal.ofReal a * d.internal (diskWindow r) p

theorem regularPatch_shift (ξ : ℝ) (R : MetricRule)
    (hs : ∀ U (h : Fld U) c p,
      R U (shift h c) p = ENNReal.ofReal (Real.exp (ξ * c)) * R U h p)
    (U : Window) (η : Fld U) (c : ℝ) :
    RegularPatch R U (shift η c) ↔ RegularPatch R U η := by
  have step (η : Fld U) (c : ℝ) (he : RegularPatch R U η) :
      RegularPatch R U (shift η c) := by
    obtain ⟨d, a, ha, hl, hf, ht, he, hr⟩ := he
    refine ⟨d, Real.exp (ξ * c) * a, mul_pos (Real.exp_pos _) ha, hl, hf, ht,
      fun p => ?_, fun r hp hsub p => ?_⟩
    · rw [hs, he, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
    · rw [restrictField_shift_general (Metric.ball_subset_closedBall.trans hsub),
        hs, hr r hp hsub, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
  refine ⟨fun he => ?_, step η c⟩
  have he' := step (shift η c) (-c) he
  have hc : shift (shift η c) (-c) = η := by
    ext φ
    simp only [shift_apply]
    ring
  rwa [hc] at he'

/-- The countable subdisk assertion is on one reference event. -/
theorem reference_regularPatch (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (hD : IsCriticalDG ξ D) (R : MetricRule) (hR : ReferenceKernels ξ D R)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) (U : Window) :
    ∀ᵐ ω ∂P, RegularPatch R U (LQGMetric.restrictTo U (h ω)) := by
  have hr := ae_all_iff.mpr (fun r : RationalDisk => hR.reference P h hh (diskWindow r))
  filter_upwards [reference_length ξ D hD P h hh,
    P01.critical_topology hD.1 hD.2 P h hh, hR.reference P h hh U, hr]
    with ω hl ht he hr
  refine ⟨D (h ω), 1, one_pos, hl, ht.1, ht.2, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_one, one_mul] using he
  · intro r hp hsub p
    have hsub' : diskWindow r ≤ U := Metric.ball_subset_closedBall.trans hsub
    rw [← restrictField_eq_restrictTo, restrictField_restrict hsub' le_top,
      restrictField_eq_restrictTo, hr]
    simp

/-- A measurable sufficient test for the geometry of each nonempty patch.
The certificate depends only on the fixed reference law and raw kernels. -/
theorem exists_regularPatch_certificate (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (hD : IsCriticalDG ξ D) (R : MetricRule) (hR : ReferenceKernels ξ D R)
    (U : Window) (hU : (U : Set ℂ).Nonempty) :
    ∃ C : Set (Fld U), MeasurableSet C ∧
      (∀ η c, shift η c ∈ C ↔ η ∈ C) ∧
      (∀ η ∈ C, RegularPatch R U η) ∧
      ∀ᵐ g ∂S01.wholePlaneLaw, LQGMetric.restrictTo U g ∈ C := by
  obtain ⟨ρ, hρ⟩ := P40.exists_pin U hU
  letI := P40.ReferenceObjects_of.1
  exact exists_invariant_certificate ρ hρ S01.wholePlaneLaw (LQGMetric.restrictTo U)
    (LQGMetric.measurable_restrictTo U) (RegularPatch R U)
    (regularPatch_shift ξ R hR.homogeneous U)
    (reference_regularPatch ξ D hD R hR S01.wholePlaneLaw id
      (GaussianLQG.isGFFPlusCont_of_isWholePlaneGFF P40.ReferenceObjects_of.2.1) U)

end CriticalFK.P02
