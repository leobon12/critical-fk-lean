import CriticalFK.S19StatementsGeometry
import CriticalFK.S03StatementsVolume
import CriticalFK.P71Disks
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Integrating the volume of the opposite disk out of the constrained pair. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P388
open S03

theorem critical_univ_le (p : ℕ) : criticalDisk p univ ≤ 1 := by
  unfold criticalDisk
  rw [P71.boltzmann_univ]
  exact ENNReal.inv_mul_le_one _

instance critical_finite (p : ℕ) : IsFiniteMeasure (criticalDisk p) :=
  ⟨(critical_univ_le p).trans_lt ENNReal.one_lt_top⟩

theorem h_le (y : ℝ) : h y ≤ 2 := by
  unfold h d
  split_ifs with hy
  · obtain ⟨s, hs⟩ : ∃ s, s = (Real.pi / Real.sqrt 8) ^ 2 := ⟨_, rfl⟩
    have h1 : 1 ≤ s := by
      rw [hs, div_pow, Real.sq_sqrt (by norm_num)]
      have := Real.pi_gt_three
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    rw [← hs]
    have h2 := Real.quadratic_le_exp_of_nonneg (x := s / y) (by positivity)
    have h3 : (s / y) ^ 2 / 2 ≤ Real.exp (s / y) := by
      have : 0 < s / y := by positivity
      linarith
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h4 : s / y ^ 2 ≤ (s / y) ^ 2 := by
      rw [div_pow]; gcongr; nlinarith
    linarith
  · norm_num

/-- The volume atoms are at most `6 v p`, for every integer. -/
theorem atom_le (hE : S03.E3_8) : ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P, ∀ j : ℤ,
    volumeMass p j ≤ 6 * v p := by
  obtain ⟨P, hP, H⟩ := hE 1 one_pos
  refine ⟨P, hP, fun p hp j => ?_⟩
  have hv : 0 < v p := by
    have : (1 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hP.trans hp)
    have := Real.log_pos this
    unfold v; positivity
  by_cases hj : j % 2 = (p : ℤ) % 2
  · have h1 := (abs_le.1 (H p hp j hj)).2
    have h2 := h_le (v p * j)
    have h3 : volumeMass p j / (2 * v p) ≤ 3 := by linarith
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  · rw [P71.volume_parity_of p j (Or.inr hj)]; positivity

theorem atom_measure (p : ℕ) (j : ℤ) :
    criticalDisk p {D | (diskVolume D : ℤ) = j} = ENNReal.ofReal (volumeMass p j) := by
  have hm : Measurable (fun D : Disk p => (diskVolume D : ℤ)) := measurable_of_countable _
  unfold volumeMass volumeLaw
  rw [Measure.map_apply hm (measurableSet_singleton j), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem constraint_measurable (n k l : ℕ) : MeasurableSet (volumeConstraint n k l) := by
  refine measurableSet_eq_fun ?_ measurable_const
  have h1 : Measurable (fun D : Disk k => (diskVolume D : ℤ)) := measurable_of_countable _
  have h2 : Measurable (fun D : Disk l => (diskVolume D : ℤ)) := measurable_of_countable _
  exact (h1.comp measurable_fst).add (h2.comp measurable_snd)

theorem first_le (n k l : ℕ) (c : ℝ) (hc : ∀ j, volumeMass l j ≤ c) (F : Disk k → ℝ≥0∞) :
    ∫⁻ D, F D.1 ∂ constrainedPair n k l ≤ ENNReal.ofReal c * ∫⁻ D, F D ∂ criticalDisk k := by
  have hF : Measurable F := measurable_of_countable _
  have hG : Measurable ((volumeConstraint n k l).indicator
      (fun D : Disk k × Disk l => F D.1)) :=
    Measurable.indicator (f := fun D : Disk k × Disk l => F D.1)
      (hF.comp measurable_fst) (constraint_measurable n k l)
  unfold constrainedPair independentDisks
  rw [← lintegral_indicator (constraint_measurable n k l), lintegral_prod _ hG.aemeasurable,
    ← lintegral_const_mul _ hF]
  refine lintegral_mono fun D => ?_
  have h1 : (fun E => (volumeConstraint n k l).indicator (fun D : Disk k × Disk l => F D.1) (D, E)) =
      {E : Disk l | (diskVolume E : ℤ) = remainingVolume n k l - diskVolume D}.indicator
        (fun _ => F D) := by
    funext E
    have : (D, E) ∈ volumeConstraint n k l ↔
        E ∈ {E : Disk l | (diskVolume E : ℤ) = remainingVolume n k l - diskVolume D} := by
      change (diskVolume D : ℤ) + diskVolume E = remainingVolume n k l ↔
        (diskVolume E : ℤ) = remainingVolume n k l - diskVolume D
      omega
    simp only [indicator, this]
  rw [h1, lintegral_indicator_const (.of_discrete), atom_measure, mul_comm]
  gcongr
  exact hc _

theorem second_le (n k l : ℕ) (c : ℝ) (hc : ∀ j, volumeMass k j ≤ c) (F : Disk l → ℝ≥0∞) :
    ∫⁻ D, F D.2 ∂ constrainedPair n k l ≤ ENNReal.ofReal c * ∫⁻ D, F D ∂ criticalDisk l := by
  have hF : Measurable F := measurable_of_countable _
  refine le_trans (le_of_eq ?_) (first_le n l k c hc F)
  have h1 : constrainedPair n l k = (constrainedPair n k l).map Prod.swap := by
    unfold constrainedPair independentDisks
    rw [← Measure.prod_swap (μ := criticalDisk k) (ν := criticalDisk l),
      Measure.restrict_map measurable_swap (constraint_measurable n l k)]
    congr 2
    ext D
    change (diskVolume D.2 : ℤ) + diskVolume D.1 = remainingVolume n l k ↔
      (diskVolume D.1 : ℤ) + diskVolume D.2 = remainingVolume n k l
    unfold remainingVolume; omega
  have hG : Measurable (fun D : Disk l × Disk k => F D.1) := hF.comp measurable_fst
  rw [h1, lintegral_map hG measurable_swap]
  rfl

theorem B_tendsto : Tendsto B atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (h1.const_mul_atTop (by positivity : 0 < 2 / Real.pi)).atTop_mul_atTop₀ h2

theorem window_v (a b : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, ∀ l,
    S19.PerimeterWindow a b n l → n * v l ≤ 9 * Real.pi ^ 2 / (4 * a ^ 2) := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop ⌈b⌉₊] with n hn hnb l ⟨hl, h1, h2⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : b ≤ n := (Nat.le_ceil b).trans (by exact_mod_cast hnb)
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hl' : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hπ : 0 < Real.pi := Real.pi_pos
  have hBn : 0 ≤ B n := by unfold B; positivity
  have hBn2 : B n ≤ (n : ℝ) ^ 2 := by
    unfold B
    have e1 : 2 / Real.pi ≤ 1 := by rw [div_le_one hπ]; linarith [Real.pi_gt_three]
    have e2 : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have e3 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc 2 / Real.pi * Real.sqrt n * Real.log n ≤ 1 * n * n := by gcongr
      _ = _ := by ring
  have hlog2 : Real.log l ≤ 3 * Real.log n := by
    have : (l : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (l : ℝ) ≤ b * B n := h2
        _ ≤ n * (n : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    have := Real.log_le_log hl' this
    rwa [Real.log_pow] at this
  have hlog0 : 0 ≤ Real.log l := Real.log_nonneg hl1
  have h3 : 0 < a * B n := by unfold B; positivity
  unfold v
  calc (n : ℝ) * (Real.log l ^ 2 / (l : ℝ) ^ 2)
      ≤ n * ((3 * Real.log n) ^ 2 / (a * B n) ^ 2) := by gcongr
    _ = _ := by
      unfold B
      have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
      have : (a * (2 / Real.pi * Real.sqrt n * Real.log n)) ^ 2 =
          a ^ 2 * (4 / Real.pi ^ 2) * n * Real.log n ^ 2 := by
        have e : (a * (2 / Real.pi * Real.sqrt n * Real.log n)) ^ 2 =
            a ^ 2 * (4 / Real.pi ^ 2) * Real.sqrt n ^ 2 * Real.log n ^ 2 := by ring
        rw [e, hs]
      rw [this]; field_simp; ring

/-- The marginals of the constrained pair, from the uniform local limit (3.8). -/
theorem MarginalVolumeTransfer_of (h : S03.E3_8) : CriticalFK.S19.MarginalVolumeTransfer := by
  intro a b ha hab
  obtain ⟨P, hP, H⟩ := atom_le h
  refine ⟨6 * (9 * Real.pi ^ 2 / (4 * a ^ 2)), by positivity, ?_⟩
  have hB := (B_tendsto.const_mul_atTop ha).eventually_ge_atTop (P : ℝ)
  filter_upwards [hB, window_v a b ha] with n hn hv k l hk hl
  have key : ∀ q, S19.PerimeterWindow a b n q → ∀ I : ℝ≥0∞,
      (n : ℝ≥0∞) * (ENNReal.ofReal (6 * v q) * I) ≤
        ENNReal.ofReal (6 * (9 * Real.pi ^ 2 / (4 * a ^ 2))) * I := by
    intro q hq I
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have := hv q hq
    linarith
  have big : ∀ q, S19.PerimeterWindow a b n q → P ≤ q := fun q hq => by
    exact_mod_cast hn.trans hq.2.1
  exact ⟨fun F _ => (mul_le_mul_right (first_le n k l _ (H l (big l hl)) F) _).trans (key l hl _),
    fun F _ => (mul_le_mul_right (second_le n k l _ (H k (big k hk)) F) _).trans (key k hk _)⟩

#print axioms MarginalVolumeTransfer_of
end CriticalFK.P388
