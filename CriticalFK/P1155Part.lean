import CriticalFK.P1155Cuts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-! P1155: partitions of unity for finitely many bounded open sets, and the
pairing bound used for small errors. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace CriticalFK.P1155

theorem exists_partition (t : Finset ℂ) (O : ℂ → Set ℂ) (hO : ∀ j, IsOpen (O j))
    (hOb : ∀ j, Bornology.IsBounded (O j)) {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ ⋃ j ∈ t, O j) :
    ∃ χ : ℂ → ℂ → ℝ, (∀ j, ContDiff ℝ ∞ (χ j)) ∧ (∀ j, HasCompactSupport (χ j)) ∧
      (∀ j z, 0 ≤ χ j z) ∧ (∀ z, ∑ j ∈ t, χ j z ≤ 1) ∧ (∀ j ∈ t, tsupport (χ j) ⊆ O j) ∧
      ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ ∀ y ∈ W, ∑ j ∈ t, χ j y = 1 := by
  classical
  obtain ⟨K2, h1, h2, h3⟩ := exists_compact_between hK (isOpen_biUnion fun j _ => hO j) hKO
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) h1.isClosed
    (fun j : t => O j) (fun j => hO j) (h3.trans fun z hz => by
      obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hz⟩)
  let χ : ℂ → ℂ → ℝ := fun j => if h : j ∈ t then f ⟨j, h⟩ else fun _ => 0
  have e : ∀ j (h : j ∈ t), χ j = f ⟨j, h⟩ := fun j h => dite_eq_left h
  have e0 : ∀ j, j ∉ t → χ j = fun _ => 0 := fun j h => dite_eq_right h
  have hs : ∀ z, ∑ j ∈ t, χ j z = ∑ᶠ j, f j z := by
    intro z
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl fun j _ => by rw [e j j.2]
  refine ⟨χ, fun j => ?_, fun j => ?_, fun j z => ?_, fun z => ?_, fun j hj => ?_, interior K2,
    isOpen_interior, h2, fun y hy => ?_⟩
  · by_cases h : j ∈ t
    · rw [e j h]; exact (f ⟨j, h⟩).contMDiff.contDiff
    · rw [e0 j h]; exact contDiff_const
  · by_cases h : j ∈ t
    · rw [e j h]
      exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hOb j).subset (hf ⟨j, h⟩))
    · rw [e0 j h]; exact HasCompactSupport.zero
  · by_cases h : j ∈ t
    · rw [e j h]; exact f.nonneg _ _
    · rw [e0 j h]
  · rw [hs]; exact f.sum_le_one z
  · rw [e j hj]; exact hf ⟨j, hj⟩
  · rw [hs]; exact f.sum_eq_one (interior_subset hy)

/-- Small mean square gives a small pairing. -/
theorem pairing_small {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ h : ℂ → ℝ, Continuous h → HasCompactSupport h → ∫ z, h z ^ 2 ≤ τ →
      |∫ z, h z * φ z| ≤ ε := by
  have hI : 0 ≤ ∫ z, φ z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨ε ^ 2 / ((∫ z, φ z ^ 2) + 1), by positivity, fun h hh hhc hb => ?_⟩
  have a1 : ∀ s : ℝ, 0 < s → |∫ z, h z * φ z| ≤ s / 2 * (∫ z, φ z ^ 2) + 1 / (2 * s) * ∫ z, h z ^ 2 := by
    intro s hs
    have i1 := (int_sq hφ hc).const_mul (s / 2)
    have i2 := (int_sq hh hhc).const_mul (1 / (2 * s))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (i1.add i2) (ae_of_all _ fun z => ?_))
    show |h z * φ z| ≤ s / 2 * φ z ^ 2 + 1 / (2 * s) * h z ^ 2
    have e : s / 2 * φ z ^ 2 + 1 / (2 * s) * h z ^ 2 - |h z * φ z| = (s * |φ z| - |h z|) ^ 2 / (2 * s) := by
      rw [abs_mul, ← sq_abs (φ z), ← sq_abs (h z)]; field_simp; ring
    linarith [show 0 ≤ (s * |φ z| - |h z|) ^ 2 / (2 * s) by positivity]
  set I := (∫ z, φ z ^ 2) + 1 with hId
  have hI1 : 0 < I := by positivity
  refine (a1 (ε / I) (by positivity)).trans ?_
  have b1 : ε / I / 2 * (∫ z, φ z ^ 2) ≤ ε / 2 := by
    rw [show ε / I / 2 * (∫ z, φ z ^ 2) = ε / 2 * ((∫ z, φ z ^ 2) / I) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hI1).2 (by linarith))
  have b2 : 1 / (2 * (ε / I)) * ∫ z, h z ^ 2 ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    field_simp
  linarith

/-- A cutoff between a compact set and an open neighborhood. -/
theorem exists_theta {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (h : K ⊆ O) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ z, 0 ≤ θ z) ∧ (∀ z, θ z ≤ 1) ∧
      tsupport θ ⊆ O ∧ (∀ z ∈ K, θ z = 1) ∧ (∀ z ∈ K, fderiv ℝ θ z = 0) := by
  obtain ⟨g, h1, h2⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := ⟨O, hO⟩) hK h
  refine ⟨g, g.contDiff, g.hasCompactSupport, fun z => (h1 z).1, fun z => (h1 z).2, g.tsupport_subset,
    fun z hz => h2 hz, fun z hz => ?_⟩
  exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => by rw [h2 hz]; exact (h1 y).2)

end CriticalFK.P1155
