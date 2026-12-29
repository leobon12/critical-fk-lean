import CriticalFK.P1165Integral
import CriticalFK.P1084Plan

/-! P1165: summation over all addresses and both phases; the first gap of the plan of P1084. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1165
open S10 P38 P201 P203 P1084

/-- One address, in the words of the counting measure. -/
theorem node_term (hF : S43.U6_1a) (R : ℕ) (c : ℝ) (s : List ℕ) {B : Set S10.Wall}
    (hB : MeasurableSet B) {f : DiskPalmSample R → ℂ} (hf : Measurable f) :
    ∫ x in Prod.snd ⁻¹' B, f x ∂((gffLaw (fieldBall R) (fun _ => c)).restrict
        {h | s ≠ [] ∧ ActiveNode (fieldBall R) c h s}).map (nodeSample R c s) =
      ∫ h in {h | s ≠ [] ∧ ActiveNode (fieldBall R) c h s} ∩
        (fun h => nodeWall (fieldBall R) c h s) ⁻¹' B,
        f (nodeSample R c s h) ∂gffLaw (fieldBall R) (fun _ => c) := by
  have hm := measurable_nodeSample hF R c s
  have hS : MeasurableSet (Prod.snd ⁻¹' B : Set (DiskPalmSample R)) := hB.preimage measurable_snd
  rw [setIntegral_map hS hf.aestronglyMeasurable hm.aemeasurable,
    Measure.restrict_restrict (hm hS), inter_comm]
  rfl

/-- The replaced integrand is bounded by one on the window. -/
theorem ae_norm_diskInner (hF : S43.U6_1a) (R : ℕ) (c : ℝ) {B : Set S10.Wall}
    (hB : MeasurableSet B) {φ ψ : PlaneTest} (hs : Supports B φ ψ) :
    ∀ᵐ x ∂(diskPalmPhase R c).restrict (Prod.snd ⁻¹' B), ‖diskInner R φ ψ x‖ ≤ 1 := by
  have hS : MeasurableSet (Prod.snd ⁻¹' B : Set (DiskPalmSample R)) := hB.preimage measurable_snd
  have hQ : MeasurableSet {x : DiskPalmSample R | x.2 ∈ B → ‖diskInner R φ ψ x‖ ≤ 1} :=
    hS.imp (measurableSet_le (measurable_diskInner R φ ψ).norm measurable_const)
  rw [ae_restrict_iff' hS, diskPalmPhase]
  refine Measure.ae_sum_iff.2 fun s => ?_
  refine (ae_map_iff (measurable_nodeSample hF R c s).aemeasurable hQ).2 ?_
  rw [ae_restrict_iff' (measurableSet_nodeActive hF R c s)]
  filter_upwards [ae_good hF (fieldBall_boundedDisk R) c] with h hg ha hb
  have hW := good_valid (fieldBall_boundedDisk R).2 hg ha.1 ha.2
  have h1 := norm_sideCharacter_le hW .left (hs _ hb).1
  have h2 := norm_sideCharacter_le hW .right (hs _ hb).2
  unfold diskInner
  split_ifs
  · rw [norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]; exact h2
  · rw [norm_mul, Lib.N27_1Fin.norm_cis_one, mul_one]; exact h1

/-- **One phase.** -/
theorem phase_identity (hF : S43.U6_1a) (R : ℕ) (c : ℝ) {B : Set S10.Wall}
    (hB : MeasurableSet B) (hfin : diskPalmPhase R c (Prod.snd ⁻¹' B) < ∞)
    {φ ψ : PlaneTest} (hs : Supports B φ ψ)
    (hφ : tsupport φ ⊆ points (fieldBall R)) (hψ : tsupport ψ ⊆ points (fieldBall R)) :
    IntegrableOn (diskJoint R φ ψ) (Prod.snd ⁻¹' B) (diskPalmPhase R c) ∧
    IntegrableOn (diskInner R φ ψ) (Prod.snd ⁻¹' B) (diskPalmPhase R c) ∧
    ∫ x in Prod.snd ⁻¹' B, diskJoint R φ ψ x ∂diskPalmPhase R c =
      ∫ x in Prod.snd ⁻¹' B, diskInner R φ ψ x ∂diskPalmPhase R c := by
  have hS : MeasurableSet (Prod.snd ⁻¹' B : Set (DiskPalmSample R)) := hB.preimage measurable_snd
  have : IsFiniteMeasure ((diskPalmPhase R c).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  have hJ : IntegrableOn (diskJoint R φ ψ) (Prod.snd ⁻¹' B) (diskPalmPhase R c) :=
    Integrable.of_bound (measurable_diskJoint R φ ψ).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_diskJoint R φ ψ x).le)
  have hI : IntegrableOn (diskInner R φ ψ) (Prod.snd ⁻¹' B) (diskPalmPhase R c) :=
    Integrable.of_bound (measurable_diskInner R φ ψ).aestronglyMeasurable 1
      (ae_norm_diskInner hF R c hB hs)
  refine ⟨hJ, hI, ?_⟩
  unfold IntegrableOn at hJ hI
  rw [diskPalmPhase, Measure.restrict_sum _ hS] at hJ hI ⊢
  rw [integral_sum_measure hJ, integral_sum_measure hI]
  refine tsum_congr fun s => ?_
  rw [node_term hF R c s hB (measurable_diskJoint R φ ψ),
    node_term hF R c s hB (measurable_diskInner R φ ψ)]
  cases s with
  | nil => simp
  | cons i t =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    exact node_identity hF R c i t hB hs hφ hψ

/-- **Gap 1 of P1084**: in a finite disk the bounded side may be replaced by its character. -/
theorem Gap1_of : CriticalFK.P1084.Gap1 := by
  intro h p B hB φ ψ hs
  obtain ⟨n, hn⟩ := test_support_in_fieldBall φ
  obtain ⟨m, hm⟩ := test_support_in_fieldBall ψ
  filter_upwards [eventually_ge_atTop (max n m)] with R hR
  have hφ := hn.trans (fieldBall_mono ((le_max_left n m).trans hR))
  have hψ := hm.trans (fieldBall_mono ((le_max_right n m).trans hR))
  have hfin := diskPalm_finite h.family hB R
  rw [diskPalm, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.add_lt_top] at hfin
  have half {a : ℝ≥0∞} (ha : (1 / 2 : ℝ≥0∞) * a < ∞) : a < ∞ := by
    by_contra hn
    rw [not_lt, top_le_iff] at hn
    rw [hn, ENNReal.mul_top (by norm_num)] at ha
    exact lt_irrefl _ ha
  obtain ⟨j0, i0, e0⟩ := phase_identity h.family R (diskBoundary p false) hB.measurable
    (half hfin.1) hs hφ hψ
  obtain ⟨j1, i1, e1⟩ := phase_identity h.family R (diskBoundary p true) hB.measurable
    (half hfin.2) hs hφ hψ
  have h2 : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  unfold jointDefect innerDefect
  congr 1
  unfold IntegrableOn at j0 i0 j1 i1
  rw [diskPalm, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure (j0.smul_measure h2) (j1.smul_measure h2),
    integral_add_measure (i0.smul_measure h2) (i1.smul_measure h2),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    e0, e1]

#print axioms Gap1_of

end CriticalFK.P1165
