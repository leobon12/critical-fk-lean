import CriticalFK.P467CI
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Independence.Basic
import MoT.POIAB

/-! P769, part 1: conditional independence with free tests over a sigma-finite family of laws holds for almost every member of the family, for
all tests at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace CriticalFK.P769

variable {X W L B ι : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace L] [MeasurableSpace B] [Fintype ι]

/-- Independent coordinates with the laws `κ i l`. -/
def piK (κ : ι → Kernel L B) [∀ i, IsMarkovKernel (κ i)] : Kernel L (ι → B) :=
  ⟨fun l => Measure.pi fun i => κ i l, by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ => (κ i).measurable_coe (hs i (mem_univ i))⟩

instance (κ : ι → Kernel L B) [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (piK κ) :=
  ⟨fun l => by change IsProbabilityMeasure (Measure.pi fun i => κ i l); infer_instance⟩

theorem lint_pi (κ : ι → Kernel L B) [∀ i, IsMarkovKernel (κ i)] (l : L) {φ : ι → B → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ y, ∏ i, φ i (y i) ∂piK κ l = ∏ i, ∫⁻ b, φ i b ∂κ i l :=
  MoT.POIA.lintegral_pi_prod (fun i => κ i l) hφ

section
variable (P : Kernel X W) {Λ : W → L} (hΛ : Measurable Λ) {R : ι → W → B} (hR : ∀ i, Measurable (R i))
  (κ : ι → Kernel L B) [∀ i, IsMarkovKernel (κ i)]

/-- The joint law. -/
def jK (Λ : W → L) (R : ι → W → B) : Kernel X (L × (ι → B)) := P.map fun w => (Λ w, fun i => R i w)
/-- The law with independent coordinates given `Λ`. -/
def iK : Kernel X (L × (ι → B)) := (Kernel.deterministic Λ hΛ ×ₖ (piK κ).comap Λ hΛ) ∘ₖ P

omit [Fintype ι] in
include hΛ hR in
theorem lint_jK (x : X) {H : L × (ι → B) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂jK P Λ R x = ∫⁻ w, H (Λ w, fun i => R i w) ∂P x := by
  have hm : Measurable fun w => (Λ w, fun i => R i w) := hΛ.prodMk (measurable_pi_iff.2 hR)
  rw [jK, Kernel.map_apply _ hm, lintegral_map hH hm]

theorem lint_iK (x : X) {g : L → ℝ≥0∞} (hg : Measurable g) {φ : ι → B → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ y, g y.1 * ∏ i, φ i (y.2 i) ∂iK P hΛ κ x = ∫⁻ w, g (Λ w) * ∏ i, ∫⁻ b, φ i b ∂κ i (Λ w) ∂P x := by
  have m2 : Measurable fun y : ι → B => ∏ i, φ i (y i) :=
    Finset.measurable_fun_prod _ fun i _ => (hφ i).comp (measurable_pi_apply i)
  have hH : Measurable fun y : L × (ι → B) => g y.1 * ∏ i, φ i (y.2 i) := (hg.comp measurable_fst).mul (m2.comp measurable_snd)
  rw [iK, Kernel.lintegral_comp _ _ _ hH]
  refine lintegral_congr fun w => ?_
  rw [Kernel.lintegral_prod _ _ _ hH, Kernel.deterministic_apply, lintegral_dirac' _ hH.lintegral_prod_right', Kernel.comap_apply]
  show ∫⁻ y, g (Λ w) * ∏ i, φ i (y i) ∂piK κ (Λ w) = _
  rw [lintegral_const_mul _ m2, lint_pi κ _ hφ]

include hΛ hR in
/-- **All tests at almost every `x`.** -/
theorem ae_ci (μ : Measure X) [SigmaFinite μ] [IsFiniteKernel P]
    [StandardBorelSpace L] [StandardBorelSpace B]
    (h : ∀ g : X × L → ℝ≥0∞, Measurable g → ∀ φ : ι → B → ℝ≥0∞, (∀ i, Measurable (φ i)) →
      ∫⁻ x, ∫⁻ w, g (x, Λ w) * ∏ i, φ i (R i w) ∂P x ∂μ =
        ∫⁻ x, ∫⁻ w, g (x, Λ w) * ∏ i, ∫⁻ b, φ i b ∂κ i (Λ w) ∂P x ∂μ) :
    ∀ᵐ x ∂μ, ∀ g : L → ℝ≥0∞, Measurable g → ∀ φ : ι → B → ℝ≥0∞, (∀ i, Measurable (φ i)) →
      ∫⁻ w, g (Λ w) * ∏ i, φ i (R i w) ∂P x = ∫⁻ w, g (Λ w) * ∏ i, ∫⁻ b, φ i b ∂κ i (Λ w) ∂P x := by
  obtain ⟨r, hr0, hrm, hri⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hrm' : Measurable fun x => (r x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hrm
  let μ' := μ.withDensity fun x => (r x : ℝ≥0∞)
  have : IsFiniteMeasure μ' := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hri.trans ENNReal.one_lt_top⟩
  have : IsFiniteKernel (jK P Λ R) := by unfold jK; infer_instance
  have : IsFiniteKernel (iK P hΛ κ) := by unfold iK; infer_instance
  have key : μ' ⊗ₘ jK P Λ R = μ' ⊗ₘ iK P hΛ κ := by
    refine (MeasurableEquiv.prodAssoc (α := X) (β := L) (γ := ι → B)).symm.map_measurableEquiv_injective ?_
    refine P467.ext_box fun A I C hA hC => ?_
    let ψ : ι → B → ℝ≥0∞ := fun i => if i ∈ I then (C i).indicator 1 else 1
    have hψ : ∀ i, Measurable (ψ i) := fun i => by
      by_cases hi : i ∈ I
      · simp only [ψ, hi, ite_true]; exact measurable_one.indicator (hC i)
      · simp only [ψ, hi, ite_false]; exact measurable_one
    have mBx : MeasurableSet (A ×ˢ (I : Set ι).pi C) := hA.prod (MeasurableSet.pi I.countable_toSet fun i _ => hC i)
    have e : ∀ (x : X) (y : L × (ι → B)), (A ×ˢ (I : Set ι).pi C).indicator (1 : (X × L) × (ι → B) → ℝ≥0∞) ((x, y.1), y.2) =
        A.indicator 1 (x, y.1) * ∏ i, ψ i (y.2 i) := fun x y => by
      by_cases h1 : (x, y.1) ∈ A
      · by_cases h2 : ∀ i ∈ I, y.2 i ∈ C i
        · rw [indicator_of_mem (show ((x, y.1), y.2) ∈ A ×ˢ (I : Set ι).pi C from ⟨h1, h2⟩), indicator_of_mem h1,
            Finset.prod_eq_one fun i _ => ?_]
          · simp
          · by_cases hi : i ∈ I
            · simp only [ψ, hi, ite_true]; exact indicator_of_mem (h2 i hi) _
            · simp only [ψ, hi, ite_false, Pi.one_apply]
        · rw [indicator_of_notMem fun hh : ((x, y.1), y.2) ∈ A ×ˢ (I : Set ι).pi C => h2 hh.2]
          push Not at h2
          obtain ⟨i, hi, h2⟩ := h2
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [ψ, hi, ite_true]; exact indicator_of_notMem h2 _), mul_zero]
      · rw [indicator_of_notMem fun hh : ((x, y.1), y.2) ∈ A ×ˢ (I : Set ι).pi C => h1 hh.1, indicator_of_notMem h1, zero_mul]
    have val : ∀ (k : Kernel X (L × (ι → B))) [IsFiniteKernel k],
        (μ' ⊗ₘ k).map (MeasurableEquiv.prodAssoc (α := X) (β := L) (γ := ι → B)).symm (A ×ˢ (I : Set ι).pi C) =
          ∫⁻ x, r x * ∫⁻ y, A.indicator 1 (x, y.1) * ∏ i, ψ i (y.2 i) ∂k x ∂μ := fun k _ => by
      have mI : Measurable fun p : X × (L × (ι → B)) => (A ×ˢ (I : Set ι).pi C).indicator (1 : (X × L) × (ι → B) → ℝ≥0∞) ((p.1, p.2.1), p.2.2) :=
        (measurable_one.indicator mBx).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
      rw [← lintegral_indicator_one mBx, lintegral_map (measurable_one.indicator mBx) (MeasurableEquiv.measurable _)]
      refine (Measure.lintegral_compProd mI).trans ?_
      rw [lintegral_withDensity_eq_lintegral_mul _ hrm' (mI.lintegral_kernel_prod_right' (κ := k))]
      exact lintegral_congr fun x => by simp only [Pi.mul_apply, e]
    rw [val, val]
    have hg : Measurable fun p : X × L => (r p.1 : ℝ≥0∞) * A.indicator 1 p := (hrm'.comp measurable_fst).mul (measurable_one.indicator hA)
    have H := h _ hg ψ hψ
    have mA : ∀ x, Measurable fun l : L => A.indicator (1 : X × L → ℝ≥0∞) (x, l) := fun x =>
      (measurable_one.indicator hA).comp measurable_prodMk_left
    have m2 : Measurable fun y : ι → B => ∏ i, ψ i (y i) := Finset.measurable_fun_prod _ fun i _ => (hψ i).comp (measurable_pi_apply i)
    simp only [mul_assoc] at H
    simp only [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at H
    refine Eq.trans (lintegral_congr fun x => ?_) (H.trans (lintegral_congr fun x => ?_))
    · rw [lint_jK P hΛ hR x (H := fun y => A.indicator 1 (x, y.1) * ∏ i, ψ i (y.2 i)) (((mA x).comp measurable_fst).mul (m2.comp measurable_snd))]
    · rw [lint_iK P hΛ κ x (g := fun l => A.indicator 1 (x, l)) (mA x) hψ]
  have hae := (withDensity_absolutelyContinuous' hrm'.aemeasurable (ae_of_all μ fun x => ENNReal.coe_ne_zero.2 (hr0 x).ne')).ae_le
    (Kernel.ae_eq_of_compProd_eq key)
  filter_upwards [hae] with x hx g hg φ hφ
  have m2 : Measurable fun y : L × (ι → B) => g y.1 * ∏ i, φ i (y.2 i) :=
    (hg.comp measurable_fst).mul ((Finset.measurable_fun_prod _ fun i _ => (hφ i).comp (measurable_pi_apply i)).comp measurable_snd)
  rw [← lint_iK P hΛ κ x hg hφ, ← hx, lint_jK P hΛ hR x (H := fun y => g y.1 * ∏ i, φ i (y.2 i)) m2]

end

end CriticalFK.P769

#print axioms CriticalFK.P769.ae_ci
