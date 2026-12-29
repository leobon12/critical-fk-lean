import CriticalFK.F14SourceProfile
import CriticalFK.F14PointedReal

namespace CriticalFK.F14
open Real Filter
open scoped Topology ENNReal

noncomputable def childWindow (p q : ℕ) : ℝ :=
  if p ≤ 16 * q ∧ 8 * q ≤ p then 1 else 0

lemma childWindow_bounds (p q : ℕ) : 0 ≤ childWindow p q ∧ childWindow p q ≤ 1 := by
  unfold childWindow
  split_ifs <;> norm_num

lemma detached_source_lower : ∀ᶠ p : ℕ in atTop, ∀ s, InBand p s →
    (1 / (1024 * π ^ 2)) / logClock p ≤
      ∑' a, (detachedCoefficient s a).toReal * childWindow p a.child := by
  filter_upwards [criticalF_band_lower, eventually_ge_atTop 64] with p hp hp64 s hs
  classical
  have hspos : 0 < s := by have := hs.1; omega
  let idx : ℕ → Step := fun k => .bridge .left (p / 16 + k + 1)
  have hi : Function.Injective idx := by
    intro k l h
    have he : p / 16 + k + 1 = p / 16 + l + 1 := Step.bridge.inj h |>.2
    omega
  have hprops (k : ℕ) (hk : k ∈ Finset.range (p / 32)) :
      (idx k).Valid s ∧ childWindow p (idx k).child = 1 ∧
      p ≤ 4 * (idx k).next s ∧ (idx k).next s ≤ 2 * p := by
    have hk' := Finset.mem_range.mp hk
    have hslo := hs.1
    have hshi := hs.2
    have hv : (idx k).Valid s := by
      change p / 16 + k + 1 + 2 ≤ s ∧ p / 16 + k + 1 ≤ s - (p / 16 + k + 1) - 2 ∧ _
      exact ⟨by omega, by omega, fun _ => rfl⟩
    refine ⟨hv, ?_, ?_, ?_⟩
    · change childWindow p (p / 16 + k + 1) = 1
      have hw : p ≤ 16 * (p / 16 + k + 1) ∧ 8 * (p / 16 + k + 1) ≤ p := by constructor <;> omega
      simp only [childWindow, if_pos hw]
    · change p ≤ 4 * (s - (p / 16 + k + 1) - 2)
      omega
    · change s - (p / 16 + k + 1) - 2 ≤ 2 * p
      omega
  have hsumm := (coefficient_bounded_test (detachedCoefficient s) (detached_sum_le_one s hspos)
    (fun a => childWindow p a.child) (fun a => childWindow_bounds _ _)).1
  have hsum : (∑ k ∈ Finset.range (p / 32),
      (detachedCoefficient s (idx k)).toReal * childWindow p (idx k).child) ≤
      ∑' a, (detachedCoefficient s a).toReal * childWindow p a.child := by
    calc
      _ = ∑ a ∈ (Finset.range (p / 32)).image idx,
          (detachedCoefficient s a).toReal * childWindow p a.child := by
        rw [Finset.sum_image]
        exact fun k _ l _ h => hi h
      _ ≤ _ := hsumm.sum_le_tsum _ (fun a _ => mul_nonneg ENNReal.toReal_nonneg (childWindow_bounds _ _).1)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (p / 32)) :
      log (p : ℝ) / (16 * π ^ 2 * (p : ℝ) ^ 2) ≤
        (detachedCoefficient s (idx k)).toReal * childWindow p (idx k).child := by
    obtain ⟨hv, hw, hlo, hhi⟩ := hprops k hk
    rw [hw, mul_one, detachedCoefficient, if_pos hv]
    simp only [idx, Step.exposure, pow_zero, mul_one, bridgeScale_eq,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      normalizedPartition, ENNReal.toReal_ofReal (criticalF_pos partition_finite _).le]
    have h := mul_le_mul_of_nonneg_left (hp _ hlo hhi) (by norm_num : (0 : ℝ) ≤ 8⁻¹)
    calc
      _ = (8 : ℝ)⁻¹ * (log (p : ℝ) / (2 * π ^ 2 * (p : ℝ) ^ 2)) := by ring
      _ ≤ _ := h
  have hbound := Finset.sum_le_sum (fun k hk => hterm k hk)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  apply le_trans _ (hbound.trans hsum)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlog := log_nat_ge_one (show 4 ≤ p by omega)
  have hfloor : (p : ℝ) ≤ 64 * (p / 32 : ℕ) := by
    exact_mod_cast (show p ≤ 64 * (p / 32) by omega)
  have hm := mul_le_mul_of_nonneg_right hfloor (show 0 ≤ log (p : ℝ) by linarith)
  unfold logClock
  have hpi : π ≠ 0 := pi_pos.ne'
  field_simp
  nlinarith

end CriticalFK.F14
