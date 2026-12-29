import CriticalFK.P201GreenC
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N29_7TerminalLimit

/-! P201: cutoffs in an open set, and the limits of the Green variances along them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint

namespace CriticalFK.P201

/-- Product of a test with a smooth function. -/
def mulT {U : Window} (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (φ : Test U) : Test U :=
  ⟨fun z => χ z * φ z, hχ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right).trans φ.tsupport_subset⟩

@[simp] theorem mulT_apply {U : Window} (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (φ : Test U) (z : ℂ) :
    mulT χ hχ φ z = χ z * φ z := rfl

/-- Smooth cutoffs which exhaust `V`. -/
structure Cut (V : Window) (χ : ℕ → ℂ → ℝ) : Prop where
  smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j)
  supp : ∀ j, tsupport (χ j) ⊆ (V : Set ℂ)
  nonneg : ∀ j z, 0 ≤ χ j z
  le_one : ∀ j z, χ j z ≤ 1
  event : ∀ z ∈ (V : Set ℂ), ∀ᶠ j in atTop, χ j z = 1

theorem gv_smul {U : Window} (W : Set ℂ) (φ : Test U) (c : ℝ) : gv W (c • φ) = c ^ 2 * gv W φ :=
  Lib.N29_7.Limit.zeroGFFTestCov_smul_any W φ c

theorem gv_neg {U : Window} (W : Set ℂ) (φ : Test U) : gv W (-φ) = gv W φ := by
  have := gv_smul W φ (-1); rwa [neg_one_smul, neg_one_sq, one_mul] at this

/-- The variance on `W` depends only on the values on `W`. -/
theorem gv_congr {U : Window} (W : Window) {φ ψ : Test U} (h : ∀ z ∈ (W : Set ℂ), φ z = ψ z) :
    gv (W : Set ℂ) φ = gv (W : Set ℂ) ψ := by
  show QuantumZipper.zeroGFFTestCov (W : Set ℂ) φ φ = QuantumZipper.zeroGFFTestCov (W : Set ℂ) ψ ψ
  rw [← InteractingSLE.GFF.zeroGFFTestCov_indicator W φ.continuous φ.hasCompactSupport
      φ.continuous φ.hasCompactSupport, ← InteractingSLE.GFF.zeroGFFTestCov_indicator W ψ.continuous
      ψ.hasCompactSupport ψ.continuous ψ.hasCompactSupport]
  have : (W : Set ℂ).indicator φ = (W : Set ℂ).indicator ψ := by
    funext z; by_cases hz : z ∈ (W : Set ℂ)
    · simp [hz, h z hz]
    · simp [hz]
  rw [this]

section
variable {U : Window} (hU : Bornology.IsBounded (points U))
include hU

/-- Perturbations with small variance do not change the limit. -/
theorem gv_tendsto {W : Window} (hW : W ≤ U) (φ : Test U) {δ : ℕ → Test U}
    (h : Tendsto (fun n => gv (W : Set ℂ) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n => gv (W : Set ℂ) (δ n + φ)) atTop (𝓝 (gv (W : Set ℂ) φ)) := by
  have e : ∀ ψ : Test U, gv (W : Set ℂ) ψ = ‖Lib.N30_2AmbientCov.ambientRiesz W ψ‖ ^ 2 := fun ψ => by
    rw [← real_inner_self_eq_norm_sq, ← Lib.N26_1Fin.greenCov_eq (adm hU) hW]; rfl
  have h1 : Tendsto (fun n => Lib.N30_2AmbientCov.ambientRiesz W (δ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (Real.continuous_sqrt.tendsto _).comp h
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun n => ?_
    rw [Function.comp_apply, e, Real.sqrt_sq (norm_nonneg _)]
  simp only [e, Lib.N26_1Fin.ambientRiesz_add (adm hU) hW]
  have h3 := (h1.add_const (Lib.N30_2AmbientCov.ambientRiesz W φ)).norm.pow 2
  rwa [zero_add] at h3

end

/-- Cutoffs exist. -/
theorem exists_cut (V : Window) : ∃ χ, Cut V χ := by
  have h : ∀ n, ∃ g : Test V, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∀ z ∈ (LQGMetric.exhaustK V n : Set ℂ), g z = 1 := fun n => by
    obtain ⟨g, h1, h2⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := V)
      (LQGMetric.exhaustK V n).isCompact (LQGMetric.exhaustK_subset V n)
    exact ⟨g, h1, fun z hz => h2 hz⟩
  choose g h1 h2 using h
  refine ⟨fun n => g n, fun j => (g j).contDiff, fun j => (g j).tsupport_subset,
    fun j z => (h1 j z).1, fun j z => (h1 j z).2, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset V isCompact_singleton
    (singleton_subset_iff.2 hz)
  have hm : ∀ m, n ≤ m → z ∈ (LQGMetric.exhaustK V m : Set ℂ) := fun m hm => by
    obtain ⟨x, hx, rfl⟩ := hn rfl
    exact ⟨x, (CompactExhaustion.choice V).subset hm hx, rfl⟩
  filter_upwards [eventually_ge_atTop n] with m hnm using h2 m z (hm m hnm)

end CriticalFK.P201
