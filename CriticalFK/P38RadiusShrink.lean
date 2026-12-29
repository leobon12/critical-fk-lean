import CriticalFK.P38RadiusOccupation
import CriticalFK.P38GeometricOvershoot

/-! Uniform shrinking in conformal radius. The expected occupation of
finitely many scale bands controls the probability of remaining above a
fixed fraction of the initial upper bound after many generations. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10

theorem radiusScale_mono {L q : ℝ} (hL : 0 ≤ L) (hq0 : 0 < q) (hq1 : q < 1) :
    Monotone (radiusScale L q) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_lt_inv₀ hq0 |>.2 hq1).le hij) hL

theorem radiusScale_mul (L a q : ℝ) (j : ℕ) :
    radiusScale (L * a) q j = a * radiusScale L q j := by unfold radiusScale; ring

theorem exists_finite_scale_cover {δ q : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ J : ℕ, ∀ a : ℝ, 0 < a → ∀ x : ℝ, δ * a ≤ x → x ≤ a →
      ∃ j : Fin J, radiusScale (δ * a) q j.val ≤ x ∧
        x < radiusScale (δ * a) q (j.val + 1) := by
  obtain ⟨J, _, hJ⟩ := exists_radiusScale hδ hq0 hq1 hδ1.le
  refine ⟨J + 1, ?_⟩
  intro a ha x hx hx'
  obtain ⟨j, hj, hj'⟩ := exists_radiusScale hδ hq0 hq1 ((le_div_iff₀ ha).2 hx)
  have hmax : j < J + 1 := by
    by_contra! hle
    have hh := (radiusScale_mono hδ.le hq0 hq1 hle).trans hj
    have hx1 := (div_le_one ha).2 hx'
    exact not_lt_of_ge (hh.trans hx1) hJ
  refine ⟨⟨j, hmax⟩, ?_, ?_⟩
  · rw [radiusScale_mul, mul_comm a]
    exact (le_div_iff₀ ha).1 hj
  · rw [radiusScale_mul, mul_comm a]
    exact (div_lt_iff₀ ha).1 hj'

theorem finite_band_occupation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {l b q : ℝ} {J : ℕ} {C : ℝ≥0∞}
    (hcover : ∀ x : ℝ, l ≤ x → x ≤ b → ∃ j : Fin J,
      radiusScale l q j.val ≤ x ∧ x < radiusScale l q (j.val + 1))
    (hocc : ∀ j : Fin J, (∑' n, μ {ω | radiusScale l q j.val ≤ X n ω ∧
      X n ω < radiusScale l q (j.val + 1)}) ≤ C) :
    (∑' n, μ {ω | l ≤ X n ω ∧ X n ω ≤ b}) ≤ (J : ℝ≥0∞) * C := by
  calc
    _ ≤ ∑' n, ∑' j : Fin J, μ {ω | radiusScale l q j.val ≤ X n ω ∧
          X n ω < radiusScale l q (j.val + 1)} := by
      apply ENNReal.tsum_le_tsum
      intro n
      apply (measure_mono ?_).trans (measure_iUnion_le _)
      rintro ω ⟨hl, hb⟩
      obtain ⟨j, hj⟩ := hcover (X n ω) hl hb
      exact mem_iUnion.2 ⟨j, hj⟩
    _ = ∑' j : Fin J, ∑' n, μ {ω | radiusScale l q j.val ≤ X n ω ∧
          X n ω < radiusScale l q (j.val + 1)} := ENNReal.tsum_comm
    _ ≤ ∑' _j : Fin J, C := ENNReal.tsum_le_tsum hocc
    _ = (J : ℝ≥0∞) * C := by simp

theorem occupation_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {l b : ℝ} {C : ℝ≥0∞}
    (hX : ∀ᵐ ω ∂μ, Antitone (fun n => X n ω) ∧ X 0 ω ≤ b)
    (hocc : (∑' n, μ {ω | l ≤ X n ω ∧ X n ω ≤ b}) ≤ C) (N : ℕ) :
    (N : ℝ≥0∞) * μ {ω | l ≤ X N ω} ≤ C := by
  calc
    _ = ∑ _n ∈ Finset.range N, μ {ω | l ≤ X N ω} := by simp
    _ ≤ ∑ n ∈ Finset.range N, μ {ω | l ≤ X n ω ∧ X n ω ≤ b} := by
      apply Finset.sum_le_sum
      intro n hn
      apply measure_mono_ae
      filter_upwards [hX] with ω hω hbad
      exact ⟨hbad.trans (hω.1 (Finset.mem_range.1 hn).le),
        (hω.1 (Nat.zero_le n)).trans hω.2⟩
    _ ≤ ∑' n, μ {ω | l ≤ X n ω ∧ X n ω ≤ b} := ENNReal.sum_le_tsum _
    _ ≤ C := hocc

theorem uniform_pointRadius_shrink (h : S43.U6_1a) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ a : ℝ, 0 < a → ∀ U : Window, S43.BoundedDisk U →
      ∀ z ∈ points U, conformalRadius U z ≤ a → ∀ c : ℝ,
      (gffLaw U (fun _ => c)) {k | δ * a ≤ pointRadius U c z N k} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, hq0, hq1, p, hp0, _, hocc⟩ := exists_uniform_scale_occupation h
  obtain ⟨J, hcover⟩ := exists_finite_scale_cover hδ hδ1 hq0 hq1
  have hC : (J : ℝ≥0∞) * p⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.2 hp0.ne')
  obtain ⟨N, hN, hlarge⟩ := ENNReal.exists_nat_pos_mul_gt
    (ENNReal.ofReal_pos.2 hε).ne' hC
  refine ⟨N, ?_⟩
  intro a ha U hU z hz hroot c
  have ht := finite_band_occupation (X := pointRadius U c z) (hcover a ha)
    (fun j => hocc U hU z hz c _ _ (radiusScale_step hq0.ne' j.val).le)
  have he := occupation_tail_bound
    ((ae_pointRadius_pos_antitone h hU c hz).mono fun k hk => ⟨hk.2, hroot⟩) ht N
  have hle := he.trans hlarge.le
  exact (ENNReal.mul_le_mul_iff_right
    (by exact_mod_cast hN.ne' : (N : ℝ≥0∞) ≠ 0) (by finiteness)).1 hle

#print axioms uniform_pointRadius_shrink
end CriticalFK.P38
