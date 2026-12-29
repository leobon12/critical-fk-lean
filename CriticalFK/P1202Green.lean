import CriticalFK.P201GreenB
import IGBlueprint.Lib.N33_1FinFieChar

/-! P1202: the variance of a test which keeps off one piece of a domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3
namespace CriticalFK.P1202
open P201

/-- Disjoint pieces are independent, in every admissible window. -/
theorem gv_union {U : Window} (hU : ZBAdmissible U) {A B : Window}
    (hd : Disjoint (A : Set ℂ) (B : Set ℂ)) (hA : A ≤ U) (hB : B ≤ U)
    (φ : Test U) : gv ((A : Set ℂ) ∪ B) φ = gv (A : Set ℂ) φ + gv (B : Set ℂ) φ := by
  have hAB : A ⊔ B ≤ U := sup_le hA hB
  have hc := φ.continuous
  have e : ((A ⊔ B : Window) : Set ℂ) = (A : Set ℂ) ∪ B := rfl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hAB φ hε
    rw [e] at hf h
    obtain ⟨h1, h2, h3, h4⟩ := zs_split A.isOpen B.isOpen hd hf
    have i1 := Adm.dual_le hU hA φ h1
    have i2 := Adm.dual_le hU hB φ h2
    have i3 : ∫ z, f z * φ z = (∫ z, (A : Set ℂ).indicator f z * φ z) +
        ∫ z, (B : Set ℂ).indicator f z * φ z := by
      rw [← integral_add (zs_int h1 hc) (zs_int h2 hc)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show f z * φ z = _
      conv_lhs => rw [h3]
      simp [add_mul]
    linarith
  · obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hA φ (half_pos hε)
    obtain ⟨g, hg, h'⟩ := Adm.dual_ge hU hB φ (half_pos hε)
    have hDN := isDNSpace_zeroSpace ((A : Set ℂ) ∪ B)
    have hf' := zs_mono (subset_union_left (t := (B : Set ℂ))) hf
    have hg' := zs_mono (subset_union_right (s := (A : Set ℂ))) hg
    have hfg : f + g ∈ zeroSpace ((A : Set ℂ) ∪ B) := hDN.add_mem _ hf' _ hg'
    have i1 := Adm.dual_le (W := A ⊔ B) hU hAB φ hfg
    obtain ⟨-, -, -, h4⟩ := zs_split A.isOpen B.isOpen hd hfg
    have zf : ∀ z ∉ (A : Set ℂ), f z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
    have zg : ∀ z ∉ (B : Set ℂ), g z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hg.2.2 h)
    have hd' : ∀ z, z ∈ (A : Set ℂ) → z ∉ (B : Set ℂ) := fun z h1 h2 => hd.le_bot ⟨h1, h2⟩
    have e1 : (A : Set ℂ).indicator (f + g) = f := by
      funext z; by_cases h1 : z ∈ (A : Set ℂ)
      · simp [h1, zg z (hd' z h1)]
      · simp [h1, zf z h1]
    have e2 : (B : Set ℂ).indicator (f + g) = g := by
      funext z; by_cases h1 : z ∈ (B : Set ℂ)
      · simp [h1, zf z fun h => hd' z h h1]
      · simp [h1, zg z h1]
    rw [e1, e2] at h4
    have i3 : ∫ z, (f + g) z * φ z = (∫ z, f z * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (zs_int hf hc) (zs_int hg hc)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp [add_mul])
    rw [e] at i1
    rw [h4, i3] at i1
    linarith

theorem green_union {U : Window} (hU : ZBAdmissible U) {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) (hAU : A ⊆ points U) (hBU : B ⊆ points U) {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points U) :
    greenCov (A ∪ B) φ φ = greenCov A φ φ + greenCov B φ φ :=
  gv_union (U := U) hU (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) hd hAU hBU
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩

theorem green_off {A : Set ℂ} (hA : IsOpen A) {φ : PlaneTest}
    (h : Disjoint (tsupport (φ : ℂ → ℝ)) A) : greenCov A φ φ = 0 :=
  Lib.N33_1FinFie.green_zero hA fun _ hz =>
    image_eq_zero_of_notMem_tsupport fun hz' => h.le_bot ⟨hz', hz⟩

/-- A piece on which the test vanishes does not count. -/
theorem green_drop {G I : Set ℂ} (hG : IsOpen G) (hI : IsOpen I) (hd : Disjoint G I) {φ : ℂ → ℝ}
    (h : ∀ z ∈ I, φ z = 0) : greenCov (G ∪ I) φ φ = greenCov G φ φ := by
  have a := LQGMetric.GM.testMeasPos_eq_zero_of_eqOn hI.measurableSet h
  have b := LQGMetric.GM.testMeasNeg_eq_zero_of_eqOn hI.measurableSet h
  have k1 : ∀ {μ : Measure ℂ}, μ I = 0 →
      dualNormSq (G ∪ I) (zeroSpace (G ∪ I)) μ = dualNormSq G (zeroSpace G) μ := by
    intro μ h1
    rw [dualNormSq_union_of_disjoint hG hI hd μ,
      LQGMetric.GM.dualNormSq_eq_zero_of_measure_eq_zero h1, add_zero]
  have key : ∀ {μ ν : Measure ℂ}, μ I = 0 → ν I = 0 →
      dualCov (G ∪ I) (zeroSpace (G ∪ I)) μ ν = dualCov G (zeroSpace G) μ ν := by
    intro μ ν h1 h2
    have h3 : (μ + ν) I = 0 := by rw [Measure.add_apply, h1, h2, add_zero]
    unfold dualCov
    rw [k1 h1, k1 h2, k1 h3]
  show zeroGFFTestCov (G ∪ I) φ φ = zeroGFFTestCov G φ φ
  unfold zeroGFFTestCov
  rw [key a a, key a b, key b a, key b b]

/-- The test sees only the pieces which it meets: `F` is the far piece, `G` are the other pieces
which it may meet, and it avoids `I`. -/
theorem green_exchange {U : Window} (hU : ZBAdmissible U) {F G I : Set ℂ}
    (hF : IsOpen F) (hG : IsOpen G) (hI : IsOpen I) (hFG : Disjoint F G) (hGI : Disjoint G I)
    (hFU : F ⊆ points U) (hGU : G ⊆ points U) {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ F ∪ G) (hFI : Disjoint F I) :
    greenCov (F ∪ G) φ φ = greenCov (G ∪ I) φ φ + greenCov F φ φ := by
  rw [green_union hU hF hG hFG hFU hGU (hφ.trans (union_subset hFU hGU)),
    green_drop hG hI hGI fun z hz => image_eq_zero_of_notMem_tsupport fun h =>
      (hφ h).elim (fun h' => hFI.le_bot ⟨h', hz⟩) fun h' => hGI.le_bot ⟨h', hz⟩, add_comm]

end CriticalFK.P1202
