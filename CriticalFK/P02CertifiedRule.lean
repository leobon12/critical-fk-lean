import CriticalFK.P02CertifiedCover
import CriticalFK.P02ChainCode

/-! A universally chosen family of Borel patch certificates, and its total
masked rule. Uncertified steps have infinite cost. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02

abbrev PatchTests := (U : Window) → Set (Fld U)

structure PatchCertificates (R : MetricRule) (C : PatchTests) : Prop where
  measurable : ∀ U, MeasurableSet (C U)
  invariant : ∀ U η c, shift η c ∈ C U ↔ η ∈ C U
  geometry : ∀ U η, η ∈ C U → RegularPatch R U η
  reference : ∀ U : Window, (U : Set ℂ).Nonempty →
    ∀ᵐ g ∂S01.wholePlaneLaw, LQGMetric.restrictTo U g ∈ C U

theorem exists_patch_certificates (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (hD : IsCriticalDG ξ D) (R : MetricRule) (hR : ReferenceKernels ξ D R) :
    ∃ C, PatchCertificates R C := by
  have hex (U : Window) : ∃ C : Set (Fld U), MeasurableSet C ∧
      (∀ η c, shift η c ∈ C ↔ η ∈ C) ∧ (∀ η ∈ C, RegularPatch R U η) ∧
      ((U : Set ℂ).Nonempty → ∀ᵐ g ∂S01.wholePlaneLaw, LQGMetric.restrictTo U g ∈ C) := by
    by_cases hU : (U : Set ℂ).Nonempty
    · obtain ⟨C, hm, hi, hg, hr⟩ := exists_regularPatch_certificate ξ D hD R hR U hU
      exact ⟨C, hm, hi, hg, fun _ => hr⟩
    · exact ⟨∅, MeasurableSet.empty, fun _ _ => Iff.rfl, fun _ h => h.elim,
        fun h => (hU h).elim⟩
  choose C hm hi hg hr using hex
  exact ⟨C, hm, hi, hg, hr⟩

def PatchCertificates.disks {R : MetricRule} {C : PatchTests}
    (hC : PatchCertificates R C) : DiskCertificates R (fun r => C (diskWindow r)) where
  measurable r := hC.measurable _
  invariant r := hC.invariant _
  geometry r _ := hC.geometry _
  reference r hr := hC.reference _
    ⟨diskCenter r, Metric.mem_ball_self (by exact_mod_cast hr)⟩

def certifiedRule (R : MetricRule) (C : PatchTests) : MetricRule :=
  fun U η => if η ∈ C U then R U η else ContinuousMap.const _ ∞

theorem measurable_certifiedRule (R : MetricRule) (hR : ∀ U, Measurable (R U))
    (C : PatchTests) (hC : ∀ U, MeasurableSet (C U)) (U : Window) :
    Measurable (certifiedRule R C U) :=
  Measurable.ite (hC U) (hR U) measurable_const

theorem certifiedRule_shift (ξ : ℝ) (R : MetricRule) (C : PatchTests)
    (hR : ∀ U (h : Fld U) c p,
      R U (shift h c) p = ENNReal.ofReal (Real.exp (ξ * c)) * R U h p)
    (hC : ∀ U η c, shift η c ∈ C U ↔ η ∈ C U)
    (U : Window) (η : Fld U) (c : ℝ) (p : U × U) :
    certifiedRule R C U (shift η c) p =
      ENNReal.ofReal (Real.exp (ξ * c)) * certifiedRule R C U η p := by
  by_cases hh : η ∈ C U
  · simp only [certifiedRule, if_pos hh, if_pos ((hC U η c).mpr hh), hR]
  · simp only [certifiedRule, if_neg hh, if_neg (fun h => hh ((hC U η c).mp h)),
      ContinuousMap.const_apply]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']

def ActiveDisk (C : PatchTests) {U : Window} (η : Fld U) (r : RationalDisk) : Prop :=
  0 < r.2.2 ∧ Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ) ∧
    restrictField (diskWindow r) η ∈ C (diskWindow r)

def HasCertifiedCover (C : PatchTests) (U : Window) (η : Fld U) : Prop :=
  ∀ x : U, ∃ r : RationalDisk, ActiveDisk C η r ∧ (x : ℂ) ∈ (diskWindow r : Set ℂ)

theorem hasCertifiedCover_shift {R : MetricRule} {C : PatchTests}
    (hC : PatchCertificates R C) (U : Window) (η : Fld U) (c : ℝ) :
    HasCertifiedCover C U (shift η c) ↔ HasCertifiedCover C U η := by
  have he (r : RationalDisk) : ActiveDisk C (shift η c) r ↔ ActiveDisk C η r := by
    unfold ActiveDisk
    apply and_congr_right
    intro hr
    apply and_congr_right
    intro hs
    rw [restrictField_shift_general (Metric.ball_subset_closedBall.trans hs), hC.invariant]
  simp only [HasCertifiedCover, he]

theorem CertificateBasis.cover {C : PatchTests} {U : Window} {η : Fld U}
    (h : CertificateBasis (fun r => C (diskWindow r)) U η) {V : Window} (hVU : V ≤ U) :
    HasCertifiedCover C V (restrictField V η) := by
  intro x
  obtain ⟨r, hr, hx, hc, htest⟩ := h V hVU x x.2
  refine ⟨r, ⟨hr, hc, ?_⟩, hx⟩
  rwa [restrictField_restrict (Metric.ball_subset_closedBall.trans hc) hVU]

end CriticalFK.P02
