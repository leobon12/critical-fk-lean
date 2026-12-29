import CriticalFK.P205Left
import CriticalFK.P205Integer
import CriticalFK.S10StatementsReconstruction

/-! P205: the characters of the selected lift are measurable, because the integral of a
nonmeasurable function is zero and the Gaussian side of the prescription is not. -/
noncomputable section
open MeasureTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal
namespace CriticalFK.P205

theorem green_zero (U : Set ℂ) : greenCov U (0 : ℂ → ℝ) 0 = 0 := by
  have h : QuantumZipper.testMeasNeg (0 : ℂ → ℝ) = QuantumZipper.testMeasPos 0 := by
    simp [QuantumZipper.testMeasNeg, QuantumZipper.testMeasPos]
  simp only [greenCov, QuantumZipper.zeroGFFTestCov, h]
  ring

/-- A test of mass one in a given ball. -/
theorem exists_mass_one (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ φ : PlaneTest, mass φ = 1 ∧ tsupport φ ⊆ Metric.closedBall c r := by
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  have h : ∀ z, asTest ⊤ (b.normed volume) z = b.normed volume z :=
    N4_7Inv.asTest_apply_of (V := ⊤) _ b.contDiff_normed b.hasCompactSupport_normed
      (fun _ _ => trivial)
  have he : (asTest ⊤ (b.normed volume) : ℂ → ℝ) = b.normed volume := funext h
  refine ⟨asTest ⊤ (b.normed volume), ?_, ?_⟩
  · unfold IGBlueprint.mass
    rw [he]
    exact b.integral_normed
  · rw [he, b.tsupport_normed_eq]

/-- Nonzero integral of a Gaussian profile with constant phase. -/
theorem integral_ne {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : Set X}
    (hE : MeasurableSet E) (h0 : μ E ≠ 0) (hfin : μ E < ∞) {G : X → ℝ} (hG : Measurable G)
    {m a b : ℝ} (hab : ∀ x ∈ E, a ≤ G x ∧ G x ≤ b) :
    ∫ x in E, charGaussian m (G x) ∂μ ≠ 0 := by
  have : IsFiniteMeasure (μ.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have e : ∀ x, charGaussian m (G x) = cis m * ((Real.exp (-(G x / 2)) : ℝ) : ℂ) := by
    intro x
    unfold charGaussian cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, integral_complex_ofReal]
  refine mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (ne_of_gt ?_))
  have hm : Measurable fun x => Real.exp (-(G x / 2)) := (hG.div_const 2).neg.exp
  have hi : Integrable (fun x => Real.exp (-(G x / 2))) (μ.restrict E) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (-(a / 2))) ?_
    filter_upwards [ae_restrict_mem hE] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith [(hab x hx).1])
  have h1 : ∫ _ in E, Real.exp (-(b / 2)) ∂μ ≤ ∫ x in E, Real.exp (-(G x / 2)) ∂μ := by
    refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [ae_restrict_mem hE] with x hx
    exact Real.exp_le_exp.2 (by linarith [(hab x hx).2])
  refine lt_of_lt_of_le ?_ h1
  rw [setIntegral_const, smul_eq_mul]
  exact mul_pos (ENNReal.toReal_pos h0 hfin.ne) (Real.exp_pos _)

theorem char_window {M : Measure PalmSample} (h : SideGaussian M) {B : Set S10.Wall}
    (hB : MeasurableSet B) (hfin : M (Prod.snd ⁻¹' B) < ∞) {φ : PlaneTest}
    (hφ : ∀ W ∈ B, tsupport φ ⊆ points (sideWindow W .left)) {l : ℤ} (hl : ∀ W ∈ B, W.level = l)
    {a b : ℝ} (hab : ∀ W ∈ B, a ≤ greenCov (points (sideWindow W .left)) φ φ ∧
      greenCov (points (sideWindow W .left)) φ φ ≤ b) :
    AEMeasurable (fun x : PalmSample => cis (liftAtWall x.1.1 x.2 φ))
      (M.restrict (Prod.snd ⁻¹' B)) := by
  have hBs : MeasurableSet (Prod.snd ⁻¹' B : Set PalmSample) := measurable_snd hB
  by_cases h0 : M (Prod.snd ⁻¹' B) = 0
  · rw [Measure.restrict_eq_zero.2 h0]
    exact aemeasurable_zero_measure
  have h1 := h B hB hfin φ 0 fun W hW => ⟨hφ W hW, by
    have : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
      rw [tsupport_eq_empty_iff]; rfl
    rw [this]; exact empty_subset _⟩
  simp only [map_zero, add_zero] at h1
  have hc : ((0 : PlaneTest) : ℂ → ℝ) = 0 := rfl
  have hm : mass (0 : PlaneTest) = 0 := by
    unfold IGBlueprint.mass; rw [hc]; simp
  have h2 : ∫ x in Prod.snd ⁻¹' B, charGaussian (x.2.datum .left * mass φ +
      x.2.datum .right * mass (0 : PlaneTest))
        (greenCov (points (sideWindow x.2 .left)) φ φ +
          greenCov (points (sideWindow x.2 .right)) (0 : PlaneTest) (0 : PlaneTest)) ∂M =
      ∫ x in Prod.snd ⁻¹' B, charGaussian (sideHeight (integerHeight l) .left * mass φ)
        (greenCov (points (sideWindow x.2 .left)) φ φ) ∂M := by
    refine setIntegral_congr_fun hBs fun x hx => ?_
    simp only [hm, hc, green_zero, mul_zero, add_zero, S10.Wall.datum, hl x.2 hx]
  rw [h2] at h1
  have h3 := integral_ne hBs h0 hfin (G := fun x : PalmSample =>
    greenCov (points (sideWindow x.2 .left)) φ φ) ((measurable_green_left φ φ).comp measurable_snd)
    (m := sideHeight (integerHeight l) .left * mass φ) (a := a) (b := b)
    (fun x hx => hab x.2 hx)
  rw [← h1] at h3
  exact (not_imp_comm.1 integral_undef h3).aestronglyMeasurable.aemeasurable

/-- Characters of the selected lift, on the walls whose left side contains the test. -/
theorem char_aem {M : Measure PalmSample} (h : SideGaussian M) (hs : SigmaFinite (M.map Prod.snd))
    (φ : PlaneTest) : AEMeasurable (fun x : PalmSample => cis (liftAtWall x.1.1 x.2 φ))
      (M.restrict (Prod.snd ⁻¹' {W | tsupport φ ⊆ points (sideWindow W .left)})) := by
  set G : S10.Wall → ℝ := fun W => greenCov (points (sideWindow W .left)) φ φ with hG
  have hGm : Measurable G := measurable_green_left φ φ
  set A : Set S10.Wall := {W | tsupport φ ⊆ points (sideWindow W .left)} with hA
  have hAm : MeasurableSet A := measurableSet_left φ.hasCompactSupport
  let T : ℕ × ℤ × ℤ → Set S10.Wall := fun i =>
    ((A ∩ spanningSets (M.map Prod.snd) i.1) ∩ {W | W.level = i.2.1}) ∩ (fun W => ⌊G W⌋) ⁻¹' {i.2.2}
  have hT : ∀ i, MeasurableSet (T i) := fun i =>
    ((hAm.inter (measurableSet_spanningSets _ _)).inter
      (P206.measurable_wallCode.snd.snd (measurableSet_singleton i.2.1))).inter
      (hGm.floor (measurableSet_singleton _))
  have hU : (Prod.snd ⁻¹' A : Set PalmSample) = ⋃ i, Prod.snd ⁻¹' T i := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hx
      have h1 : x.2 ∈ ⋃ n, spanningSets (M.map Prod.snd) n := by
        rw [iUnion_spanningSets]; trivial
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact ⟨(n, x.2.level, ⌊G x.2⌋), ⟨⟨hx, hn⟩, rfl⟩, rfl⟩
    · rintro ⟨i, hi⟩
      exact hi.1.1.1
  rw [hU, aemeasurable_iUnion_iff]
  intro i
  refine char_window h (hT i) ?_ (fun W hW => hW.1.1.1) (l := i.2.1) (fun W hW => hW.1.2)
    (a := i.2.2) (b := i.2.2 + 1) fun W hW => ?_
  · refine lt_of_le_of_lt (measure_mono (t := Prod.snd ⁻¹' spanningSets (M.map Prod.snd) i.1)
      fun x hx => hx.1.1.2) ?_
    rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ _)]
    exact measure_spanningSets_lt_top _ _
  · have h2 : ⌊G W⌋ = i.2.2 := hW.2
    rw [← h2]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

end CriticalFK.P205
