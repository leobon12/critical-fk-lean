import CriticalFK.P02PatchKernels
import CriticalFK.P46LocalLength
import Mathlib.Topology.Compactness.Lindelof

/-! One event supplies certified disks in every subwindow simultaneously. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

abbrev DiskTests := (r : RationalDisk) → Set (Fld (diskWindow r))

structure DiskCertificates (R : MetricRule) (C : DiskTests) : Prop where
  measurable : ∀ r, MeasurableSet (C r)
  invariant : ∀ r η c, shift η c ∈ C r ↔ η ∈ C r
  geometry : ∀ r, 0 < r.2.2 → ∀ η ∈ C r, RegularPatch R (diskWindow r) η
  reference : ∀ r, 0 < r.2.2 →
    ∀ᵐ g ∂S01.wholePlaneLaw, LQGMetric.restrictTo (diskWindow r) g ∈ C r

theorem exists_disk_certificates (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (hD : IsCriticalDG ξ D) (R : MetricRule) (hR : ReferenceKernels ξ D R) :
    ∃ C, DiskCertificates R C := by
  classical
  have hex (r : RationalDisk) : ∃ C : Set (Fld (diskWindow r)),
      MeasurableSet C ∧ (∀ η c, shift η c ∈ C ↔ η ∈ C) ∧
      (0 < r.2.2 → ∀ η ∈ C, RegularPatch R (diskWindow r) η) ∧
      (0 < r.2.2 → ∀ᵐ g ∂S01.wholePlaneLaw, LQGMetric.restrictTo (diskWindow r) g ∈ C) := by
    by_cases hr : 0 < r.2.2
    · obtain ⟨C, hm, hi, hg, he⟩ := exists_regularPatch_certificate ξ D hD R hR
        (diskWindow r) ⟨diskCenter r, Metric.mem_ball_self (by exact_mod_cast hr)⟩
      exact ⟨C, hm, hi, fun _ => hg, fun _ => he⟩
    · exact ⟨∅, MeasurableSet.empty, fun _ _ => Iff.rfl, fun hp => (hr hp).elim,
        fun hp => (hr hp).elim⟩
  choose C hm hi hg he using hex
  exact ⟨C, hm, hi, hg, he⟩

theorem DiskCertificates.wholePlane {R : MetricRule} {C : DiskTests}
    (hC : DiskCertificates R C) (r : RationalDisk) (hr : 0 < r.2.2)
    (μ : Measure LQGMetric.DistC) [IsProbabilityMeasure μ]
    (hg : LQGMetric.IsWholePlaneGFF id μ) :
    ∀ᵐ g ∂μ, LQGMetric.restrictTo (diskWindow r) g ∈ C r := by
  obtain ⟨ρ, hρ⟩ := P40.exists_pin (diskWindow r)
    ⟨diskCenter r, Metric.mem_ball_self (by exact_mod_cast hr)⟩
  have he := wholePlane_modulo_restrict_law (diskWindow r) μ S01.wholePlaneLaw
    hg P40.ReferenceObjects_of.2.1
  simp only [restrictField_eq_restrictTo] at he
  apply transfer_moduloConstants_event ρ hρ μ S01.wholePlaneLaw
    (LQGMetric.restrictTo (diskWindow r)) (LQGMetric.restrictTo (diskWindow r))
    (LQGMetric.measurable_restrictTo _) (LQGMetric.measurable_restrictTo _)
    (he ▸ Measure.AbsolutelyContinuous.rfl) (C r) (hC.measurable r)
    (hC.invariant r) (hC.reference r hr)

/-- Every positive rational disk compactly contained in the window passes. -/
def AllSubdiskTests (C : DiskTests) (U : Window) (η : Fld U) : Prop :=
  ∀ r : RationalDisk, 0 < r.2.2 →
    Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ) →
    restrictField (diskWindow r) η ∈ C r

theorem allSubdiskTests_shift {R : MetricRule} {C : DiskTests}
    (hC : DiskCertificates R C) (U : Window) (η : Fld U) (c : ℝ) :
    AllSubdiskTests C U (shift η c) ↔ AllSubdiskTests C U η := by
  unfold AllSubdiskTests
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  apply forall_congr'
  intro hsub
  rw [restrictField_shift_general (Metric.ball_subset_closedBall.trans hsub), hC.invariant]

theorem reference_allSubdiskTests {R : MetricRule} {C : DiskTests}
    (hC : DiskCertificates R C) (U : Window)
    (μ : Measure LQGMetric.DistC) [IsProbabilityMeasure μ]
    (hg : LQGMetric.IsWholePlaneGFF id μ) :
    ∀ᵐ g ∂μ, AllSubdiskTests C U (LQGMetric.restrictTo U g) := by
  have hall : ∀ᵐ g ∂μ, ∀ r : {r : RationalDisk // 0 < r.2.2},
      LQGMetric.restrictTo (diskWindow r.1) g ∈ C r.1 :=
    ae_all_iff.mpr fun r => hC.wholePlane r.1 r.2 μ hg
  filter_upwards [hall] with g hg
  intro r hr hsub
  rw [← restrictField_eq_restrictTo,
    restrictField_restrict (Metric.ball_subset_closedBall.trans hsub) le_top,
    restrictField_eq_restrictTo]
  exact hg ⟨r, hr⟩

/-- The certified disks form a basis, including inside randomly selected open
subwindows. This is a deterministic predicate of the field. -/
def CertificateBasis (C : DiskTests) (U : Window) (η : Fld U) : Prop :=
  ∀ V : Window, V ≤ U → ∀ x ∈ (V : Set ℂ), ∃ r : RationalDisk,
    0 < r.2.2 ∧ x ∈ (diskWindow r : Set ℂ) ∧
    Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (V : Set ℂ) ∧
    restrictField (diskWindow r) η ∈ C r

theorem ae_certificateBasis {R : MetricRule} {C : DiskTests}
    (hC : DiskCertificates R C) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Window) (h : Ω → Fld U) (hh : LocallyAC U P h) :
    ∀ᵐ ω ∂P, CertificateBasis C U (h ω) := by
  choose r hr hsub μ hprob hg htransfer using
    fun x : U => locallyAC_transfer_property U P h hh x x.2
  let W (x : U) := disk x (r x)
  have hWU (x : U) : W x ≤ U := Metric.ball_subset_closedBall.trans (hsub x)
  have he (x : U) : ∀ᵐ ω ∂P, AllSubdiskTests C (W x) (restrictField (W x) (h ω)) := by
    letI := hprob x
    exact htransfer x _ (allSubdiskTests_shift hC (W x))
      (reference_allSubdiskTests hC (W x) (μ x) (hg x))
  have hcover : (U : Set ℂ) ⊆ ⋃ x : U, (W x : Set ℂ) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨J, hJ, hc⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set ℂ)).elim_countable_subcover
    (fun x : U => (W x : Set ℂ)) (fun x => (W x).isOpen) hcover
  letI : Countable J := hJ.to_subtype
  filter_upwards [ae_all_iff.mpr (fun j : J => he j.1)] with ω hω
  intro V hVU x hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hc (hVU hx))
  obtain ⟨q, hq, hxq, hqsub⟩ := P46.exists_rational_disk
    (V.isOpen.inter (W j).isOpen) ⟨hx, hxj⟩
  have hqW : Metric.closedBall (diskCenter q) (q.2.2 : ℝ) ⊆ (W j : Set ℂ) :=
    hqsub.trans inter_subset_right
  refine ⟨q, hq, hxq, hqsub.trans inter_subset_left, ?_⟩
  have htest := hω ⟨j, hj⟩ q hq hqW
  rwa [restrictField_restrict (Metric.ball_subset_closedBall.trans hqW) (hWU j)] at htest

end CriticalFK.P02
