import CriticalFK.P1166Interior
import CriticalFK.P1165

/-! The identity on bounded sides in a finite disk, from the node identity of P1165. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

/-- Equal integrals on all events of a map give equal integrals against all
bounded functions of the map. -/
theorem integral_weight_map {X Y : Type*} [m0 : MeasurableSpace X] [mY : MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {π : X → Y} (hπ : Measurable π) {f : X → ℂ} {k : Y → ℂ}
    (hf : Integrable f μ) (hk : Measurable k) (hki : Integrable (fun x => k (π x)) μ)
    (he : ∀ E : Set Y, MeasurableSet E → ∫ x in π ⁻¹' E, f x ∂μ = ∫ x in π ⁻¹' E, k (π x) ∂μ)
    {a : Y → ℂ} (ha : Measurable a) {C : ℝ} (hC : ∀ y, ‖a y‖ ≤ C) :
    ∫ x, a (π x) * f x ∂μ = ∫ x, a (π x) * k (π x) ∂μ := by
  let m : MeasurableSpace X := mY.comap π
  have hm : m ≤ m0 := hπ.comap_le
  have hπm : Measurable[m] π := comap_measurable π
  have hg : StronglyMeasurable[m] fun x => k (π x) := (hk.comp hπm).stronglyMeasurable
  have hG : StronglyMeasurable[m] fun x => a (π x) := (ha.comp hπm).stronglyMeasurable
  have h1 : (fun x => k (π x)) =ᵐ[μ] μ[f | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ => hki.integrableOn)
      (by rintro _ ⟨E, hE, rfl⟩ _; exact (he E hE).symm) hg.aestronglyMeasurable
  have hGf : Integrable (fun x => a (π x) * f x) μ :=
    hf.bdd_mul (hG.mono hm).aestronglyMeasurable (ae_of_all _ fun x => hC _)
  have h2 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hG hGf hf
  rw [← integral_condExp hm (f := fun x => a (π x) * f x)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x h3 h4
  rw [h3]
  exact h4

theorem supports_side {B : Set S10.Wall} {χ : PlaneTest} (s : Side) (h : SideSupport B s χ) :
    Supports B (if s = .left then χ else 0) (if s = .right then χ else 0) := by
  have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
    rw [tsupport_eq_empty_iff]; rfl
  intro W hW
  cases s
  · exact ⟨by simpa using h W hW, by simp⟩
  · exact ⟨by simp, by simpa using h W hW⟩

theorem diskEval_zero (R : ℕ) (x : DiskPalmSample R) : diskEval R (0 : PlaneTest) x = 0 := by
  have h1 : asTest (fieldBall R) (0 : PlaneTest) = 0 := by
    apply DFunLike.coe_injective
    rw [Lib.N2_3.coe_asTest]
    · rfl
    · have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
        rw [tsupport_eq_empty_iff]; rfl
      rw [h0]
      exact empty_subset _
  have h2 : mass (0 : PlaneTest) = 0 := by
    unfold mass
    exact integral_zero _ _
  unfold diskEval
  rw [h1, map_zero, h2, mul_zero, add_zero]

theorem sideCharacter_zero (s : Side) (W : S10.Wall) : sideCharacter s (0 : PlaneTest) W = 1 := by
  have h2 : mass (0 : PlaneTest) = 0 := by
    unfold mass
    exact integral_zero _ _
  have h3 (U : Set ℂ) : greenCov U ((0 : PlaneTest) : ℂ → ℝ) ((0 : PlaneTest) : ℂ → ℝ) = 0 := by
    exact InteractingSLE.GFF.zeroGFFTestCov_zero_zero U
  unfold sideCharacter
  rw [h2, h3]
  simp [charGaussian]

/-- **The bounded side of a counted disk loop carries a fresh field.** -/
theorem diskInterior (hF : S43.U6_1a) (p : Bool) : DiskInterior p := by
  intro R B hB hfin s χ hχ hs hpole a ha ha1
  have hBm : MeasurableSet (Prod.snd ⁻¹' B : Set (DiskPalmSample R)) := hB.preimage measurable_snd
  have : IsFiniteMeasure ((diskPalm p R).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  let φ : PlaneTest := if s = .left then χ else 0
  let ψ : PlaneTest := if s = .right then χ else 0
  have hsup : Supports B φ ψ := supports_side s hs
  have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
    rw [tsupport_eq_empty_iff]; rfl
  have hφ : tsupport φ ⊆ points (fieldBall R) := by
    dsimp only [φ]; split_ifs
    · exact hχ
    · rw [h0]; exact empty_subset _
  have hψ : tsupport ψ ⊆ points (fieldBall R) := by
    dsimp only [ψ]; split_ifs
    · exact hχ
    · rw [h0]; exact empty_subset _
  have hjoint (x : DiskPalmSample R) : diskJoint R φ ψ x = cis (diskEval R χ x) := by
    unfold diskJoint
    cases s <;> simp [φ, ψ, diskEval_zero]
  have hinner (x : DiskPalmSample R) (hx : x.2 ∈ B) :
      diskInner R φ ψ x = sideCharacter s χ x.2 := by
    have h1 := hpole _ hx
    unfold diskInner
    cases s
    · have h2 : pole ∉ x.2.side .left := fun h => h1.2 h
      rw [ite_eq_right h2]
      simp [φ, ψ, diskEval_zero, cis]
    · have h2 : pole ∈ x.2.side .left := h1
      rw [ite_eq_left h2]
      simp [φ, ψ, diskEval_zero, cis]
  have hnorm : ∀ᵐ x ∂diskPalm p R, x.2 ∈ {W | W ∈ B → ‖sideCharacter s χ W‖ ≤ 1} := by
    refine ae_diskPalm_of hF p R
      (hB.imp (measurableSet_le (measurable_sideCharacter s χ).norm measurable_const)) ?_
    filter_upwards [ae_diskCampbell_valid hF p R] with x hx hxB
    exact P1165.norm_sideCharacter_le hx s (hs _ hxB)
  have hfin' : ∀ e : Bool, diskPalmPhase R (diskBoundary p e) (Prod.snd ⁻¹' B) < ∞ := by
    have h1 := hfin
    rw [diskPalm, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
      smul_eq_mul, ENNReal.add_lt_top] at h1
    have half {a : ℝ≥0∞} (ha : (1 / 2 : ℝ≥0∞) * a < ∞) : a < ∞ := by
      by_contra hn
      rw [not_lt, top_le_iff] at hn
      rw [hn, ENNReal.mul_top (by norm_num)] at ha
      exact lt_irrefl _ ha
    intro e
    cases e
    · exact half h1.1
    · exact half h1.2
  have hset (A : Set S10.Wall) (hA : MeasurableSet A) (hAB : A ⊆ B) :
      ∫ x in Prod.snd ⁻¹' A, diskJoint R φ ψ x ∂diskPalm p R =
        ∫ x in Prod.snd ⁻¹' A, diskInner R φ ψ x ∂diskPalm p R := by
    have hs' : Supports A φ ψ := fun W hW => hsup W (hAB hW)
    obtain ⟨j0, i0, e0⟩ := P1165.phase_identity hF R (diskBoundary p false) hA
      ((measure_mono (preimage_mono hAB)).trans_lt (hfin' false)) hs' hφ hψ
    obtain ⟨j1, i1, e1⟩ := P1165.phase_identity hF R (diskBoundary p true) hA
      ((measure_mono (preimage_mono hAB)).trans_lt (hfin' true)) hs' hφ hψ
    have h2 : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
    unfold IntegrableOn at j0 i0 j1 i1
    rw [diskPalm, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure (j0.smul_measure h2) (j1.smul_measure h2),
      integral_add_measure (i0.smul_measure h2) (i1.smul_measure h2),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      e0, e1]
  let k : S10.Wall → ℂ := fun W => cut (sideCharacter s χ W)
  have hk : Measurable k := measurable_cut.comp (measurable_sideCharacter s χ)
  have hkeq : ∀ᵐ x ∂(diskPalm p R).restrict (Prod.snd ⁻¹' B),
      diskInner R φ ψ x = k x.2 ∧ sideCharacter s χ x.2 = k x.2 := by
    filter_upwards [ae_restrict_of_ae hnorm, ae_restrict_mem hBm] with x hx hxB
    have h1 : sideCharacter s χ x.2 = k x.2 :=
      (cut_eq (hx hxB)).symm
    exact ⟨(hinner x hxB).trans h1, h1⟩
  have hf : Integrable (fun x => cis (diskEval R χ x)) ((diskPalm p R).restrict (Prod.snd ⁻¹' B)) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
    have h1 := (measurable_diskJoint R φ ψ).aestronglyMeasurable
      (μ := (diskPalm p R).restrict (Prod.snd ⁻¹' B))
    exact h1.congr (ae_of_all _ hjoint)
  have hmain := integral_weight_map (μ := (diskPalm p R).restrict (Prod.snd ⁻¹' B))
    (π := Prod.snd) measurable_snd hf hk
    (Integrable.of_bound (hk.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun x => norm_cut _)) (fun E hE => ?_) ha ha1
  · refine hmain.trans (integral_congr_ae ?_)
    filter_upwards [hkeq] with x hx
    rw [hx.2]
  · rw [Measure.restrict_restrict (hE.preimage measurable_snd), ← preimage_inter]
    have h1 := hset (E ∩ B) (hE.inter hB) inter_subset_right
    simp_rw [hjoint] at h1
    rw [h1]
    refine integral_congr_ae ?_
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (preimage_mono (f := (Prod.snd : DiskPalmSample R → S10.Wall)) (inter_subset_right (s := E))) hkeq
    filter_upwards [h2] with x hx using hx.1

end CriticalFK.P1166
