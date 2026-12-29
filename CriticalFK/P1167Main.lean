import CriticalFK.P1167Reader
import CriticalFK.P1167Palm
import CriticalFK.P1085NullTransfer

/-! P1167: transfer of the joint-character defect to the sphere, from the two statements on
thin tests in the half-plane. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1167
open S10 P38 P203 P1084 Lib.N25_2

structure DiskRead (G : Set HField) (R n : ℕ) (φ ψ : PlaneTest) (x : DiskPalmSample R) : Prop where
  valid : x.2.Valid
  reads : ∃ k, Reads G n k (diskView R n x)
  joint : reader G n φ ψ (diskView R n x) = diskJoint R φ ψ x

theorem ae_diskRead_phase (hF : S43.U6_1a) {G : Set HField} (hG : MeasurableSet G)
    (ha : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), k ∈ G) {R n : ℕ} (hn : n ≤ R) (m : ℤ)
    {φ ψ : PlaneTest} (hφ : tsupport φ ⊆ points (fieldBall n))
    (hψ : tsupport ψ ⊆ points (fieldBall n)) :
    ∀ᵐ x ∂diskPalmPhase R (integerHeight m),
      x.2.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → DiskRead G R n φ ψ x := by
  have hU := fieldBall_boundedDisk R
  let := P206.wall_standardBorel
  have : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
  unfold diskPalmPhase
  refine Measure.ae_sum_iff.2 fun s => ?_
  have hemb : MeasurableEmbedding (nodeSample R (integerHeight m) s) :=
    (measurable_nodeSample hF R _ s).measurableEmbedding fun x y h =>
      congrArg (fun z : DiskPalmSample R => z.1.1) h
  rw [hemb.ae_map_iff, ae_restrict_iff' (measurableSet_nodeActive hF R _ s)]
  filter_upwards [ae_all_node_properties hF.1 (measurableLocal_level hG)
      (fun V hV c => ae_level ha hV c) hU (integerHeight m),
    s43_ae_node_boundedDisk hF hU (integerHeight m), s43_ae_node_jordanTrace hF hU (integerHeight m),
    ae_node_labelSteps hF.1 hU (integerHeight m)] with h hl hb hj hs hact htr
  obtain ⟨hne, hact⟩ := hact
  cases s with
  | nil => exact (hne rfl).elim
  | cons i s =>
    have hj' := hj ⟨i :: s, hne, hact⟩
    obtain ⟨hv, ht, hin⟩ := inner_nodeWall hU hne hact (hb _ hact) hj'
    obtain ⟨hd, j, hsh⟩ := innerDatum_nodeWall hU hs hact (hb _ hact) hj'
    have hp : pole ∉ (nodeWall (fieldBall R) (integerHeight m) h (i :: s)).loop.trace := by
      rw [ht, frontier_onSphere_of_bounded (hb _ hact).2]
      rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
    have hlev := hl _ hact
    rw [← hin] at hlev
    have hr := reader_disk hn (W := nodeWall (fieldBall R) (integerHeight m) h (i :: s))
      (boundedDisk_inner hv hp) (inner_le_ball hv hp htr) hlev (by rw [hd, hsh]) hφ hψ
    refine ⟨hv, hr.1, hr.2.trans ?_⟩
    rw [← hsh]
    rfl

theorem ae_diskRead (hF : S43.U6_1a) {G : Set HField} (hG : MeasurableSet G)
    (ha : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), k ∈ G) (p : Bool) {R n : ℕ} (hn : n ≤ R)
    {φ ψ : PlaneTest} (hφ : tsupport φ ⊆ points (fieldBall n))
    (hψ : tsupport ψ ⊆ points (fieldBall n)) :
    ∀ᵐ x ∂diskPalm p R,
      x.2.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → DiskRead G R n φ ψ x :=
  ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (ae_diskRead_phase hF hG ha hn _ hφ hψ) _,
    Measure.ae_smul_measure (ae_diskRead_phase hF hG ha hn _ hφ hψ) _⟩

/-- The prescribed character, bounded everywhere. -/
def cutJoint (φ ψ : PlaneTest) (W : S10.Wall) : ℂ :=
  if ‖jointCharacter φ ψ W‖ ≤ 1 then jointCharacter φ ψ W else 0

theorem measurable_cutJoint (φ ψ : PlaneTest) : Measurable (cutJoint φ ψ) :=
  (measurable_jointCharacter φ ψ).ite
    (measurableSet_le (measurable_jointCharacter φ ψ).norm measurable_const) measurable_const

theorem norm_cutJoint (φ ψ : PlaneTest) (W : S10.Wall) : ‖cutJoint φ ψ W‖ ≤ 1 := by
  unfold cutJoint; split_ifs with h
  · exact h
  · simp

theorem Gap3_of_thin (hA : ThinRegular) (hT : ThinTrace) : CriticalFK.P1084.Gap3 := by
  intro hs p Q hg hl hc hli B hB φ ψ hsupp
  have hF := hs.family
  obtain ⟨G, hG, ha, hGT⟩ := hA
  have := hg.probability
  -- one ball for the loops and the tests
  obtain ⟨n₀, hn₀⟩ := hB.bounded
  obtain ⟨n₁, hn₁⟩ := test_support_in_fieldBall φ
  obtain ⟨n₂, hn₂⟩ := test_support_in_fieldBall ψ
  let n := max n₀ (max n₁ n₂)
  have hφ : tsupport φ ⊆ points (fieldBall n) :=
    hn₁.trans (fieldBall_mono ((le_max_left _ _).trans (le_max_right _ _)))
  have hψ : tsupport ψ ⊆ points (fieldBall n) :=
    hn₂.trans (fieldBall_mono ((le_max_right _ _).trans (le_max_right _ _)))
  have hball : ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) := fun W hW =>
    (hn₀ W hW).trans (disk_mono (by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast le_max_left _ _
      linarith))
  obtain ⟨C, hC, hmom⟩ := hB.moment
  have hmB : Measurable fun x : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall =>
      (x.2 B) ^ 2 := ((Measure.measurable_coe hB.measurable).comp measurable_snd).pow_const 2
  have hmomD : ∀ᶠ R in atTop, (∫⁻ x, (x.2 B) ^ 2 ∂mixedDiskLocalLaw p R n) ≤ C := by
    filter_upwards [eventually_ge_atTop n] with R hR
    rw [mixedDiskLocalLaw, lintegral_map hmB (measurable_diskLocalReadout hR)]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hmom R)
    dsimp only [diskLocalReadout]
    rw [P1024.localWallCounting_apply hB.measurable hball]
  have hmomQ : (∫⁻ x, (x.2 B) ^ 2 ∂Q.map (sphereLocalReadout n)) ≤ C := by
    rw [lintegral_map hmB (measurable_sphereLocalReadout n)]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (P1024.second_moment_limit hF hl hB.measurable n hball C hmom)
    dsimp only [sphereLocalReadout]
    rw [P1024.localWallCounting_apply hB.measurable hball]
  -- the Palm measures converge in total variation
  have hf1 (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) := mixedDiskLocalLaw_finite hF p R n
  have hf2 (R : ℕ) : IsFiniteMeasure ((diskPalm p R).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact diskPalm_finite hF hB R⟩
  have hf3 : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact sphereWindow_finite hF hg hl hB⟩
  have hf4 (R : ℕ) : IsFiniteMeasure (diskLocalPalm p R n B) := by
    unfold diskLocalPalm; infer_instance
  have hf5 : IsFiniteMeasure (sphereLocalPalm Q n B) := by
    unfold sphereLocalPalm; infer_instance
  have hlim : Tendsto (fun R => tv (diskLocalPalm p R n B) (sphereLocalPalm Q n B)) atTop (𝓝 0) :=
    tendsto_palm hB.measurable _ _ (hl n) _ _
      (by
        filter_upwards [eventually_ge_atTop n, hmomD] with R hR hm
        exact isPalm_disk hF p hR hB.measurable hball hC hm)
      (isPalm_sphere hB.measurable hball hC hmomQ) hC hmomD hmomQ
  have hmB' : MeasurableSet (Prod.snd ⁻¹' B : Set PalmSample) := hB.measurable.preimage measurable_snd
  have hmD (R : ℕ) : MeasurableSet (Prod.snd ⁻¹' B : Set (DiskPalmSample R)) :=
    hB.measurable.preimage measurable_snd
  -- the reader on the disks
  have hdisk : ∀ R, n ≤ R → ∀ᵐ x ∂(diskPalm p R).restrict (Prod.snd ⁻¹' B),
      DiskRead G R n φ ψ x ∧ x.2 ∈ B := fun R hR => by
    filter_upwards [ae_restrict_of_ae (ae_diskRead hF hG ha p hR hφ hψ), ae_restrict_mem (hmD R)]
      with x hx hxB
    exact ⟨hx (hball _ hxB), hxB⟩
  have hreads : MeasurableSet {x : LocalRecord n | ∃ k, Reads G n k x} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_reads hG n k
  -- hence on the sphere
  have hsph : ∀ᵐ x ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' B),
      ∃ k, Reads G n k (sphereView n x) := by
    have h1 := P1085.ae_of_tv _ _ hlim (P := fun x => ∃ k, Reads G n k x) (by
      filter_upwards [eventually_ge_atTop n] with R hR
      exact (ae_map_iff (measurable_diskView hR).aemeasurable hreads).2
        ((hdisk R hR).mono fun x hx => hx.1.reads))
    exact ae_of_ae_map (measurable_sphereView n).aemeasurable h1
  have hgeo : ∀ᵐ x ∂wallCampbell Q, x.2.Valid ∧ pole ∉ x.2.loop.trace := by
    apply (P208.ae_wallCampbell_iff _ _).2
    filter_upwards [hg.valid, hg.avoids_pole] with x hv hp W hW
    exact ⟨(hv.1 W hW).1, hp W hW⟩
  have hsj : ∀ᵐ x ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' B),
      reader G n φ ψ (sphereView n x) = sphereJoint φ ψ x := by
    filter_upwards [hsph, ae_restrict_of_ae hgeo, ae_restrict_of_ae hli] with x hx hv hL
    obtain ⟨k, hk⟩ := hx
    exact reader_sphere hT hGT hv.1 hv.2 hk hL hφ hψ
  have hmr := measurable_reader hG n φ ψ
  have hmc : Measurable fun x : LocalRecord n => cutJoint φ ψ x.2 :=
    (measurable_cutJoint φ ψ).comp measurable_snd
  refine ⟨((hmr.comp (measurable_sphereView n)).aestronglyMeasurable).congr hsj, ?_⟩
  have hcut : ∀ {W : S10.Wall}, W.Valid → W ∈ B → cutJoint φ ψ W = jointCharacter φ ψ W :=
    fun hv hW => ite_eq_left (norm_jointCharacter_le hv (hsupp _ hW).1 (hsupp _ hW).2)
  have hS : sphereDefect Q B φ ψ = (∫ x, reader G n φ ψ x ∂sphereLocalPalm Q n B) -
      ∫ x, cutJoint φ ψ x.2 ∂sphereLocalPalm Q n B := by
    unfold sphereDefect sphereLocalPalm
    rw [integral_map (measurable_sphereView n).aemeasurable hmr.aestronglyMeasurable,
      integral_map (measurable_sphereView n).aemeasurable hmc.aestronglyMeasurable]
    congr 1
    · exact (integral_congr_ae hsj).symm
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hgeo, ae_restrict_mem hmB'] with x hv hx
      exact (hcut hv.1 hx).symm
  have hD : ∀ᶠ R in atTop, (∫ x, reader G n φ ψ x ∂diskLocalPalm p R n B) -
      ∫ x, cutJoint φ ψ x.2 ∂diskLocalPalm p R n B = jointDefect p R B φ ψ := by
    filter_upwards [eventually_ge_atTop n] with R hR
    unfold jointDefect diskLocalPalm
    rw [integral_map (measurable_diskView hR).aemeasurable hmr.aestronglyMeasurable,
      integral_map (measurable_diskView hR).aemeasurable hmc.aestronglyMeasurable]
    congr 1
    · apply integral_congr_ae
      filter_upwards [hdisk R hR] with x hx using hx.1.joint
    · apply integral_congr_ae
      filter_upwards [hdisk R hR] with x hx using hcut hx.1.valid hx.2
  rw [hS]
  refine Tendsto.congr' hD ?_
  exact (tendsto_integral_complex _ _ hlim hmr (fun x => (norm_reader G n φ ψ x).le)).sub
    (tendsto_integral_complex _ _ hlim hmc (fun x => norm_cutJoint φ ψ x.2))

#print axioms Gap3_of_thin

end CriticalFK.P1167
