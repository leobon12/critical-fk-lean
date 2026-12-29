import CriticalFK.P660Length

/-! P1490, fifth part: at least half of the ring kernel of a large perimeter `p` sits at the
perimeters `s` with `p ≤ s ≤ 2p` which are central for both orders. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1490
open S03

/-- The banker's identity. -/
theorem half_sum (l : ℕ) : ∑ k ∈ Finset.range (l+1), (Nat.choose (l+k) k : ℝ) * (1/2)^k = 2^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    set S := ∑ k ∈ Finset.range (l+1+1), (Nat.choose (l+1+k) k : ℝ) * (1/2)^k with hS
    have h1 : S = ∑ k ∈ Finset.range (l+1), (Nat.choose (l+1+(k+1)) (k+1) : ℝ) * (1/2)^(k+1) + 1 := by
      rw [hS, Finset.sum_range_succ']; simp
    have h2 : ∀ k, (Nat.choose (l+1+(k+1)) (k+1) : ℝ) * (1/2)^(k+1) =
        1/2 * ((Nat.choose (l+1+k) k : ℝ) * (1/2)^k) + (Nat.choose (l+(k+1)) (k+1) : ℝ) * (1/2)^(k+1) := by
      intro k
      have : Nat.choose (l+1+(k+1)) (k+1) = Nat.choose (l+1+k) k + Nat.choose (l+(k+1)) (k+1) := by
        rw [show l+1+(k+1) = (l+1+k)+1 by ring, Nat.choose_succ_succ, show l+(k+1) = l+1+k by ring]
      rw [this]; push_cast; ring
    have h3 : ∑ k ∈ Finset.range (l+1), (Nat.choose (l+(k+1)) (k+1) : ℝ) * (1/2)^(k+1) + 1 =
        2^l + (Nat.choose (l+(l+1)) (l+1) : ℝ) * (1/2)^(l+1) := by
      rw [← ih, ← Finset.sum_range_succ (fun k => (Nat.choose (l+k) k : ℝ) * (1/2)^k),
        Finset.sum_range_succ' (fun k => (Nat.choose (l+k) k : ℝ) * (1/2)^k)]
      simp
    have h4 : S = ∑ k ∈ Finset.range (l+1), (Nat.choose (l+1+k) k : ℝ) * (1/2)^k +
        (Nat.choose (l+1+(l+1)) (l+1) : ℝ) * (1/2)^(l+1) := by rw [hS, Finset.sum_range_succ]
    have h5 : (Nat.choose (l+1+(l+1)) (l+1) : ℝ) = 2 * (Nat.choose (l+(l+1)) (l+1) : ℝ) := by
      have a : Nat.choose (l+1+(l+1)) (l+1) = Nat.choose (l+(l+1)) l + Nat.choose (l+(l+1)) (l+1) := by
        rw [show l+1+(l+1) = (l+(l+1))+1 by ring, Nat.choose_succ_succ]
      have b : Nat.choose (l+(l+1)) l = Nat.choose (l+(l+1)) (l+1) := Nat.choose_symm_add
      rw [a, b]; push_cast; ring
    simp only [h2] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc, h3] at h1
    rw [h5] at h4
    rw [pow_succ]
    linarith

/-- The perimeters used for the other disk. -/
def Mate (p s : ℕ) : Prop := p ≤ s ∧ centralWindow p s

theorem Mate.swap {p s : ℕ} (h : Mate p s) : centralWindow s p := by
  have h2 := h.2
  unfold centralWindow at h2 ⊢
  rw [abs_sub_comm]
  exact h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h.1) (by norm_num))

theorem Mate.le {p s : ℕ} (hp : 0 < p) (h : Mate p s) : s ≤ 2 * p := by
  have h3 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h4 : (p : ℝ) ^ (3/4 : ℝ) ≤ p :=
    (Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)).trans_eq (Real.rpow_one _)
  have h5 := (abs_le.1 h.2).2
  have : (s : ℝ) ≤ 2 * p := by linarith
  exact_mod_cast this

theorem below_mass (p : ℕ) : (∑' s : ℕ, if s < p then ENNReal.ofReal (ringKernel p s) else 0) ≤ 1 := by
  rw [tsum_eq_sum (s := Finset.range (p+1)) fun s hs => ite_eq_right (by simp at hs; omega)]
  calc _ ≤ ∑ s ∈ Finset.range (p+1), ENNReal.ofReal (ringKernel p s) :=
        Finset.sum_le_sum fun s _ => by split_ifs <;> simp
    _ = ENNReal.ofReal (∑ s ∈ Finset.range (p+1), ringKernel p s) :=
        (ENNReal.ofReal_sum_of_nonneg fun s _ => by unfold ringKernel; positivity).symm
    _ = 1 := by
        rw [← ENNReal.ofReal_one]
        congr 1
        have h : ∀ s, ringKernel p s = (1/2)^p * ((Nat.choose (p+s) s : ℝ) * (1/2)^s) := by
          intro s
          unfold ringKernel
          rw [Nat.choose_symm_add, pow_add]; ring
        simp only [h]
        rw [← Finset.mul_sum, half_sum, ← mul_pow]; norm_num

theorem mate_mass : ∀ᶠ p : ℕ in atTop, ENNReal.ofReal (1/2) ≤
    ∑' s : ℕ, if Mate p s then ENNReal.ofReal (ringKernel p s) else 0 := by
  have h0 : (0:ℝ≥0∞) < ENNReal.ofReal (1/2) := ENNReal.ofReal_pos.2 (by norm_num)
  filter_upwards [P660.far_tendsto.eventually (ge_mem_nhds h0)] with p hp
  set X := ∑' s : ℕ, if Mate p s then ENNReal.ofReal (ringKernel p s) else 0
  have h : (2:ℝ≥0∞) ≤ X + (1 + ENNReal.ofReal (1/2)) := by
    calc (2:ℝ≥0∞) = ∑' s, ENNReal.ofReal (ringKernel p s) := (P660.rk_sum p).symm
      _ ≤ ∑' s, ((if Mate p s then ENNReal.ofReal (ringKernel p s) else 0) +
          ((if s < p then ENNReal.ofReal (ringKernel p s) else 0) +
            if ¬ centralWindow p s then P660.rk p s else 0)) := by
          refine ENNReal.tsum_le_tsum fun s => ?_
          by_cases h1 : s < p
          · rw [ite_eq_left h1]; exact le_add_left (le_add_right le_rfl)
          · by_cases h2 : centralWindow p s
            · rw [ite_eq_left (show Mate p s from ⟨not_lt.1 h1, h2⟩)]; exact le_add_right le_rfl
            · rw [ite_eq_left h2, P660.rk]; exact le_add_left (le_add_left le_rfl)
      _ ≤ _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add]
          exact add_le_add le_rfl (add_le_add (below_mass p) hp)
  have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal (1/2) + (1 + ENNReal.ofReal (1/2)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [h4] at h
  exact (ENNReal.add_le_add_iff_right (by finiteness)).1 h

end CriticalFK.P1490

#print axioms CriticalFK.P1490.mate_mass
