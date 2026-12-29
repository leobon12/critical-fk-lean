import CriticalFK.P1241Campbell
import CriticalFK.P1165

/-! P1241: summation of the identities at the addresses, and of the two phases. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P203 P1084 P1166

/-- Equal integrals at every address give equal integrals for one phase. -/
theorem phase_sum (hF : S43.U6_1a) (R : ℕ) (c : ℝ) {B : Set S10.Wall} (hB : MeasurableSet B)
    (h1 : diskPalmPhase R c (Prod.snd ⁻¹' B) < ∞) (h2 : nodePhase R c (Prod.snd ⁻¹' B) < ∞)
    {f : DiskPalmSample R → ℂ} (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1)
    {g : (Fld (fieldBall R) × WallSystem) × S10.Wall → ℂ} (hg : Measurable g)
    (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (hnode : ∀ (i : ℕ) (t : List ℕ),
      ∫ h in {h | i :: t ≠ [] ∧ ActiveNode (fieldBall R) c h (i :: t)} ∩
          (fun h => nodeWall (fieldBall R) c h (i :: t)) ⁻¹' B,
          f (nodeSample R c (i :: t) h) ∂gffLaw (fieldBall R) (fun _ => c) =
        ∫ h in {h | i :: t ≠ [] ∧ ActiveNode (fieldBall R) c h (i :: t)} ∩
          (fun h => nodeWall (fieldBall R) c h (i :: t)) ⁻¹' B,
          g (signedDiskSample (fieldBall R) c h, nodeWall (fieldBall R) c h (i :: t))
          ∂gffLaw (fieldBall R) (fun _ => c)) :
    IntegrableOn f (Prod.snd ⁻¹' B) (diskPalmPhase R c) ∧
    IntegrableOn g (Prod.snd ⁻¹' B) (nodePhase R c) ∧
    ∫ x in Prod.snd ⁻¹' B, f x ∂diskPalmPhase R c =
      ∫ x in Prod.snd ⁻¹' B, g x ∂nodePhase R c := by
  have hS : MeasurableSet (Prod.snd ⁻¹' B : Set (DiskPalmSample R)) := hB.preimage measurable_snd
  have hS' : MeasurableSet (Prod.snd ⁻¹' B : Set ((Fld (fieldBall R) × WallSystem) × S10.Wall)) :=
    hB.preimage measurable_snd
  have : IsFiniteMeasure ((diskPalmPhase R c).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : IsFiniteMeasure ((nodePhase R c).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hI : IntegrableOn f (Prod.snd ⁻¹' B) (diskPalmPhase R c) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hf1)
  have hJ : IntegrableOn g (Prod.snd ⁻¹' B) (nodePhase R c) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hg1)
  refine ⟨hI, hJ, ?_⟩
  unfold IntegrableOn at hI hJ
  rw [diskPalmPhase, Measure.restrict_sum _ hS] at hI ⊢
  rw [nodePhase, Measure.restrict_sum _ hS'] at hJ ⊢
  rw [integral_sum_measure hI, integral_sum_measure hJ]
  refine tsum_congr fun s => ?_
  have hm := measurable_nodeGraph hF R c s
  rw [P1165.node_term hF R c s hB hf, setIntegral_map hS' hg.aestronglyMeasurable hm.aemeasurable,
    Measure.restrict_restrict (hm hS'), inter_comm (_ ⁻¹' _)]
  cases s with
  | nil => simp
  | cons i t => exact hnode i t

/-- Both phases. -/
theorem mixed_sum (hF : S43.U6_1a) (p : Bool) (R : ℕ) {B : Set S10.Wall} (hB : MeasurableSet B)
    (hfin : diskPalm p R (Prod.snd ⁻¹' B) < ∞)
    {f : DiskPalmSample R → ℂ} (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1)
    {g : (Fld (fieldBall R) × WallSystem) × S10.Wall → ℂ} (hg : Measurable g)
    (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (hnode : ∀ (e : Bool) (i : ℕ) (t : List ℕ),
      ∫ h in {h | i :: t ≠ [] ∧ ActiveNode (fieldBall R) (diskBoundary p e) h (i :: t)} ∩
          (fun h => nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)) ⁻¹' B,
          f (nodeSample R (diskBoundary p e) (i :: t) h)
          ∂gffLaw (fieldBall R) (fun _ => diskBoundary p e) =
        ∫ h in {h | i :: t ≠ [] ∧ ActiveNode (fieldBall R) (diskBoundary p e) h (i :: t)} ∩
          (fun h => nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)) ⁻¹' B,
          g (signedDiskSample (fieldBall R) (diskBoundary p e) h,
            nodeWall (fieldBall R) (diskBoundary p e) h (i :: t))
          ∂gffLaw (fieldBall R) (fun _ => diskBoundary p e)) :
    ∫ x in Prod.snd ⁻¹' B, f x ∂diskPalm p R =
      ∫ x in Prod.snd ⁻¹' B, g x ∂diskCampbell p R := by
  have hfin' : diskCampbell p R (Prod.snd ⁻¹' B) < ∞ := by
    rwa [← Measure.map_apply measurable_snd hB, ← diskMarginal hF,
      Measure.map_apply measurable_snd hB]
  have half {a : ℝ≥0∞} (ha : (1 / 2 : ℝ≥0∞) * a < ∞) : a < ∞ := by
    by_contra hn
    rw [not_lt, top_le_iff] at hn
    rw [hn, ENNReal.mul_top (by norm_num)] at ha
    exact lt_irrefl _ ha
  rw [diskPalm, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.add_lt_top] at hfin
  rw [diskCampbell_eq hF, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.add_lt_top] at hfin'
  obtain ⟨j0, i0, e0⟩ := phase_sum hF R (diskBoundary p false) hB (half hfin.1) (half hfin'.1)
    hf hf1 hg hg1 (hnode false)
  obtain ⟨j1, i1, e1⟩ := phase_sum hF R (diskBoundary p true) hB (half hfin.2) (half hfin'.2)
    hf hf1 hg hg1 (hnode true)
  have h2 : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  unfold IntegrableOn at j0 i0 j1 i1
  rw [diskCampbell_eq hF, diskPalm, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_smul, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure (j0.smul_measure h2) (j1.smul_measure h2),
    integral_add_measure (i0.smul_measure h2) (i1.smul_measure h2),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    e0, e1]

end CriticalFK.P1241
