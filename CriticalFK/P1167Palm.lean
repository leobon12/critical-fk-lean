import CriticalFK.P1167Limit
import CriticalFK.P1084Counting

/-! P1167: the Palm measures of the disks and of the sphere, seen through the local field and
the wall, are the Palm measures of the local laws. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1167
open S10 P38 P203 P1084

theorem wallCampbell_apply (Q : Measure WallSample) {S : Set PalmSample} (hS : MeasurableSet S) :
    wallCampbell Q S = ∫⁻ x, wallCounting x.2 {W | (x, W) ∈ S} ∂Q := by
  have hm (n : ℕ) : Measurable (fun x : WallSample => (x, selectedWall x.2 n)) :=
    measurable_id.prodMk ((measurable_selectedWall n).comp measurable_snd)
  have hs (n : ℕ) : MeasurableSet {x : WallSample | (x.2 n).isSome} :=
    (measurableSet_wallSlot n).preimage measurable_snd
  have he (x : WallSample) : wallCounting x.2 {W | (x, W) ∈ S} =
      ∑' n : ℕ, ({x : WallSample | (x.2 n).isSome} ∩
        (fun x => (x, selectedWall x.2 n)) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    have hSx : MeasurableSet {W : S10.Wall | (x, W) ∈ S} := measurable_prodMk_left hS
    rw [wallCounting, Measure.sum_apply _ hSx]
    apply tsum_congr
    intro n
    by_cases hn : (x.2 n).isSome <;> simp [hn, Measure.dirac_apply' _ hSx, indicator_apply]
  simp_rw [he]
  rw [lintegral_tsum fun n =>
    (measurable_const.indicator ((hs n).inter (hm n hS))).aemeasurable, wallCampbell,
    Measure.sum_apply _ hS]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (hm n) hS, Measure.restrict_apply (hm n hS),
    lintegral_indicator_const ((hs n).inter (hm n hS)), one_mul, inter_comm]

theorem diskPalmPhase_joint (hF : S43.U6_1a) (R : ℕ) (c : ℝ)
    {S : Set (Fld (fieldBall R) × S10.Wall)} (hS : MeasurableSet S) :
    diskPalmPhase R c {x | (x.1.1, x.2) ∈ S} =
      ∫⁻ h, wallCounting (signedDiskSystem (fieldBall R) c h) {W | (h, W) ∈ S}
        ∂gffLaw (fieldBall R) (fun _ => c) := by
  change diskPalmPhase R c ((fun x : DiskPalmSample R => (x.1.1, x.2)) ⁻¹' S) = _
  let A := fun s : List ℕ =>
    {h : Fld (fieldBall R) | s ≠ [] ∧ ActiveNode (fieldBall R) c h s}
  have hA (s : List ℕ) : MeasurableSet (A s) := measurableSet_nodeActive hF R c s
  have hpr : Measurable fun x : DiskPalmSample R => (x.1.1, x.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm (s : List ℕ) : Measurable fun h : Fld (fieldBall R) =>
      (h, nodeWall (fieldBall R) c h s) := hpr.comp (measurable_nodeSample hF R c s)
  have he (h : Fld (fieldBall R)) :
      wallCounting (signedDiskSystem (fieldBall R) c h) {W | (h, W) ∈ S} =
        ∑' s, (A s ∩ (fun h => (h, nodeWall (fieldBall R) c h s)) ⁻¹' S).indicator
          (fun _ => (1 : ℝ≥0∞)) h := by
    have hSh : MeasurableSet {W : S10.Wall | (h, W) ∈ S} := measurable_prodMk_left hS
    rw [wallCounting_node_sum _ _ _ hSh]
    apply tsum_congr
    intro s
    by_cases h1 : s ≠ [] ∧ ActiveNode (fieldBall R) c h s <;>
      simp [A, h1, indicator_apply]
  simp_rw [he]
  rw [lintegral_tsum fun s =>
    (measurable_const.indicator ((hA s).inter (hm s hS))).aemeasurable, diskPalmPhase,
    Measure.sum_apply _ (hpr hS)]
  apply tsum_congr
  intro s
  rw [Measure.map_apply (measurable_nodeSample hF R c s) (hpr hS),
    Measure.restrict_apply ((measurable_nodeSample hF R c s) (hpr hS)),
    lintegral_indicator_const ((hA s).inter (hm s hS)), one_mul, inter_comm]
  rfl

theorem aemeasurable_count {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {B : Set Y}
    (hB : MeasurableSet B) {A : Set (X × Y)} (hA : MeasurableSet A)
    {μ : Measure (X × Measure Y)} (hμ : ∀ᵐ x ∂μ, x.2 B < ∞) :
    AEMeasurable (fun x : X × Measure Y => x.2 {y | y ∈ B ∧ (x.1, y) ∈ A}) μ := by
  refine ⟨fun x => ⨆ m, cutMass hB m A x, .iSup fun m => measurable_cutMass hB m hA, ?_⟩
  filter_upwards [hμ] with x hx
  apply le_antisymm
  · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hx.ne
    refine le_trans ?_ (le_iSup _ m)
    show _ ≤ (if x.2 B ≤ m then x.2.restrict B else 0) _
    rw [ite_eq_left hm.le, Measure.restrict_apply (measurable_prodMk_left hA)]
    exact measure_mono fun y hy => ⟨hy.2, hy.1⟩
  · exact iSup_le fun m => cutMass_le_count hB m hA x

theorem ae_count_finite {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {B : Set Y}
    (hB : MeasurableSet B) {μ : Measure (X × Measure Y)} {C : ℝ≥0∞} (hC : C < ∞)
    (hμ : (∫⁻ x, (x.2 B) ^ 2 ∂μ) ≤ C) : ∀ᵐ x ∂μ, x.2 B < ∞ := by
  have hm : Measurable fun x : X × Measure Y => (x.2 B) ^ 2 :=
    ((Measure.measurable_coe hB).comp measurable_snd).pow_const 2
  filter_upwards [ae_lt_top hm (hμ.trans_lt hC).ne] with x hx
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h] at hx
  simp at hx

def diskView (R n : ℕ) (x : DiskPalmSample R) : LocalAuxiliaryField (fieldBall n) × S10.Wall :=
  (reduceField commonPeriod (restrictField (fieldBall n) x.1.1), x.2)

def sphereView (n : ℕ) (x : PalmSample) : LocalAuxiliaryField (fieldBall n) × S10.Wall :=
  (localField (fieldBall n) x.1.1, x.2)

theorem measurable_diskView {R n : ℕ} (hn : n ≤ R) : Measurable (diskView R n) :=
  ((Lib.N21_2Fin.measurable_reduce _).comp ((Lib.N25_2.measurable_restrictField
    (fieldBall_mono hn)).comp measurable_fst.fst)).prodMk measurable_snd

theorem measurable_sphereView (n : ℕ) : Measurable (sphereView n) :=
  ((measurable_localField _).comp measurable_fst.fst).prodMk measurable_snd

def diskLocalPalm (p : Bool) (R n : ℕ) (B : Set S10.Wall) :
    Measure (LocalAuxiliaryField (fieldBall n) × S10.Wall) :=
  ((diskPalm p R).restrict (Prod.snd ⁻¹' B)).map (diskView R n)

def sphereLocalPalm (Q : Measure WallSample) (n : ℕ) (B : Set S10.Wall) :
    Measure (LocalAuxiliaryField (fieldBall n) × S10.Wall) :=
  ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)).map (sphereView n)

theorem localCount_eq {O : Set ST3.Sphere} (hO : IsOpen O) {B : Set S10.Wall}
    (hOB : ∀ W ∈ B, W.loop.trace ⊆ O) (S : WallSystem) (E : Set S10.Wall) :
    localWallCounting O S {W | W ∈ B ∧ W ∈ E} = wallCounting S {W | W ∈ B ∧ W ∈ E} := by
  rw [localWallCounting, Measure.restrict_apply' (measurableSet_wallTrace_subset_open hO)]
  congr 1
  exact inter_eq_left.2 fun W hW => hOB W hW.1

theorem isOpen_disk (r : ℝ) : IsOpen (S43.disk r) :=
  OnePoint.isOpen_image_coe.2 Metric.isOpen_ball

theorem isPalm_sphere {Q : Measure WallSample} {n : ℕ} {B : Set S10.Wall} (hB : MeasurableSet B)
    (hOB : ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {C : ℝ≥0∞} (hC : C < ∞)
    (hμ : (∫⁻ x, (x.2 B) ^ 2 ∂Q.map (sphereLocalReadout n)) ≤ C) :
    IsPalm B (Q.map (sphereLocalReadout n)) (sphereLocalPalm Q n B) := by
  intro A hA
  have hm := measurable_sphereView n
  rw [lintegral_map' (aemeasurable_count hB hA (ae_count_finite hB hC hμ))
    (measurable_sphereLocalReadout n).aemeasurable, sphereLocalPalm, Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA),
    wallCampbell_apply Q ((hm hA).inter (measurable_snd hB))]
  apply lintegral_congr
  intro x
  refine Eq.trans ?_ (localCount_eq (isOpen_disk _) hOB x.2
    {W | (localField (fieldBall n) x.1, W) ∈ A}).symm
  congr 1
  ext W
  exact and_comm

theorem isPalm_disk (hF : S43.U6_1a) (p : Bool) {R n : ℕ} (hn : n ≤ R) {B : Set S10.Wall}
    (hB : MeasurableSet B) (hOB : ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {C : ℝ≥0∞}
    (hC : C < ∞) (hμ : (∫⁻ x, (x.2 B) ^ 2 ∂mixedDiskLocalLaw p R n) ≤ C) :
    IsPalm B (mixedDiskLocalLaw p R n) (diskLocalPalm p R n B) := by
  intro A hA
  have hm := measurable_diskView (R := R) hn
  have hcount := aemeasurable_count hB hA (ae_count_finite hB hC hμ)
  have hr := measurable_diskLocalReadout hn
  let S : Set (Fld (fieldBall R) × S10.Wall) := {y | y.2 ∈ B ∧
    (reduceField commonPeriod (restrictField (fieldBall n) y.1), y.2) ∈ A}
  have hS : MeasurableSet S := (measurable_snd hB).inter
    ((((Lib.N21_2Fin.measurable_reduce _).comp ((Lib.N25_2.measurable_restrictField
      (fieldBall_mono hn)).comp measurable_fst)).prodMk measurable_snd) hA)
  have h1 : diskLocalPalm p R n B A = diskPalm p R {x | (x.1.1, x.2) ∈ S} := by
    rw [diskLocalPalm, Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
    congr 1
    ext x
    exact and_comm
  have hcount' := hcount.comp_measurable hr
  rw [h1, mixedDiskLocalLaw, lintegral_map' hcount hr.aemeasurable]
  have h2 (c : ℝ) := measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 c
  have h3 : ∀ x : Fld (fieldBall R) × WallSystem,
      (diskLocalReadout R n x).2 {y | y ∈ B ∧ ((diskLocalReadout R n x).1, y) ∈ A} =
        wallCounting x.2 {W | (x.1, W) ∈ S} := fun x =>
    localCount_eq (isOpen_disk _) hOB x.2
      {W | (reduceField commonPeriod (restrictField (fieldBall n) x.1), W) ∈ A}
  have h4 : AEMeasurable (fun x : Fld (fieldBall R) × WallSystem =>
      wallCounting x.2 {W | (x.1, W) ∈ S}) (mixedDiskSamples p R) :=
    hcount'.congr (ae_of_all _ h3)
  simp only [h3]
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [mixedDiskSamples] at h4 ⊢
  have h5 := aemeasurable_add_measure_iff.1 h4
  rw [aemeasurable_smul_measure_iff hhalf, aemeasurable_smul_measure_iff hhalf] at h5
  simp only [diskPalm, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    diskPalmPhase_joint hF R _ hS, lintegral_add_measure, lintegral_smul_measure]
  rw [lintegral_map' h5.1 (h2 _).aemeasurable, lintegral_map' h5.2 (h2 _).aemeasurable]
  rfl

end CriticalFK.P1167
