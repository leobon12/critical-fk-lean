import CriticalFK.P1084Measurable

/-! The normalised disk Palm measure retains the original wall intensity. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1084
open S10 P38 P203

theorem wallCounting_node_sum (U : Window) (c : ℝ) (h : Fld U)
    {B : Set S10.Wall} (hB : MeasurableSet B) :
    wallCounting (signedDiskSystem U c h) B =
      ∑' s : List ℕ, if s ≠ [] ∧ ActiveNode U c h s then
        B.indicator (fun _ => (1 : ℝ≥0∞)) (nodeWall U c h s) else 0 := by
  rw [wallCounting_signedDiskSystem,
    ← sum_ite_measure (fun s : List ℕ => s ≠ [] ∧ ActiveNode U c h s)
      (fun s => Measure.dirac (nodeWall U c h s)), Measure.sum_apply _ hB]
  apply tsum_congr
  intro s
  split_ifs <;> simp [Measure.dirac_apply' _ hB, Set.indicator_apply]

theorem diskPalmPhase_apply (hF : S43.U6_1a) (R : ℕ) (c : ℝ)
    {B : Set S10.Wall} (hB : MeasurableSet B) :
    diskPalmPhase R c (Prod.snd ⁻¹' B) =
      ∫⁻ h, wallCounting (signedDiskSystem (fieldBall R) c h) B
        ∂gffLaw (fieldBall R) (fun _ => c) := by
  let A := fun s : List ℕ =>
    {h : Fld (fieldBall R) | s ≠ [] ∧ ActiveNode (fieldBall R) c h s}
  let f := fun (s : List ℕ) (h : Fld (fieldBall R)) =>
    (A s).indicator (fun h => B.indicator (fun _ => (1 : ℝ≥0∞))
      (nodeWall (fieldBall R) c h s)) h
  have hm (s : List ℕ) : Measurable (fun h : Fld (fieldBall R) =>
      nodeWall (fieldBall R) c h s) := (measurable_nodeSample hF R c s).snd
  have hf (s : List ℕ) : Measurable (f s) :=
    ((measurable_const.indicator hB).comp (hm s)).indicator
      (measurableSet_nodeActive hF R c s)
  have he (h : Fld (fieldBall R)) :
      wallCounting (signedDiskSystem (fieldBall R) c h) B = ∑' s, f s h := by
    rw [wallCounting_node_sum _ _ _ hB]
    apply tsum_congr
    intro s
    simp [f, A, Set.indicator_apply]
  simp_rw [he]
  rw [lintegral_tsum (fun s => (hf s).aemeasurable), diskPalmPhase,
    Measure.sum_apply _ (hB.preimage measurable_snd)]
  apply tsum_congr
  intro s
  rw [Measure.map_apply (measurable_nodeSample hF R c s) (hB.preimage measurable_snd)]
  change ((gffLaw (fieldBall R) (fun _ => c)).restrict (A s))
      ((fun h => nodeWall (fieldBall R) c h s) ⁻¹' B) = _
  rw [show (∫⁻ h, f s h ∂gffLaw (fieldBall R) (fun _ => c)) =
      ∫⁻ h in A s, B.indicator (fun _ => (1 : ℝ≥0∞))
        (nodeWall (fieldBall R) c h s) ∂gffLaw (fieldBall R) (fun _ => c)
    from lintegral_indicator (measurableSet_nodeActive hF R c s) _]
  simpa only [one_mul] using
    (lintegral_indicator_const_comp (μ := (gffLaw (fieldBall R) (fun _ => c)).restrict (A s))
      (hm s) hB (1 : ℝ≥0∞)).symm

theorem diskPalm_apply (hF : S43.U6_1a) (p : Bool) (R : ℕ)
    {B : Set S10.Wall} (hB : MeasurableSet B) :
    diskPalm p R (Prod.snd ⁻¹' B) =
      ∫⁻ x, wallCounting x.2 B ∂mixedDiskSamples p R := by
  have hf : Measurable (fun x : Fld (fieldBall R) × WallSystem => wallCounting x.2 B) :=
    ((Measure.measurable_coe hB).comp measurable_wallCounting).comp measurable_snd
  have hm (c : ℝ) := measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 c
  simp only [diskPalm, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    diskPalmPhase_apply hF R _ hB, mixedDiskSamples, lintegral_add_measure,
    lintegral_smul_measure, lintegral_map hf (hm _), signedDiskSample]

theorem diskPalm_finite (hF : S43.U6_1a) {p : Bool} {B : Set S10.Wall}
    (hB : DiskWindow p B) (R : ℕ) : diskPalm p R (Prod.snd ⁻¹' B) < ∞ := by
  letI := mixedDiskSamples_probability hF p R
  obtain ⟨C, hC, hb⟩ := hB.moment
  rw [diskPalm_apply hF p R hB.measurable]
  exact P1024.finite_first_moment_of_second ((hb R).trans_lt hC)

theorem sphereWindow_finite (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    {B : Set S10.Wall} (hB : DiskWindow p B) :
    wallCampbell Q (Prod.snd ⁻¹' B) < ∞ := by
  letI := hg.probability
  obtain ⟨n, hn⟩ := hB.bounded
  obtain ⟨C, hC, hb⟩ := hB.moment
  rw [← Measure.map_apply measurable_snd hB.measurable,
    P1024.wallCampbell_marginal_apply Q hB.measurable]
  exact P1024.finite_first_moment_of_second
    ((P1024.second_moment_limit hF hl hB.measurable n hn C hb).trans_lt hC)

end CriticalFK.P1084
