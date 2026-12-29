import CriticalFK.P420CoarseBins
import CriticalFK.P419Allocation
import CriticalFK.P421Scale

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P420
open F10

def allocation (s m : ℕ) : ℝ≥0∞ := (s.choose m : ℝ≥0∞)*(1/2)^s

theorem allocation_sum (s : ℕ) : ∑ m ∈ Finset.range (s+1), allocation s m = 1 := by
  unfold allocation
  rw [← Finset.sum_mul]
  have h : (∑ m ∈ Finset.range (s+1), (s.choose m : ℝ≥0∞)) = 2^s := by
    exact_mod_cast Nat.sum_range_choose s
  rw [h, ← mul_pow]
  rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by finiteness), one_pow]

def pairChunkMass (s : ℕ) (y : Fin 2 → ℤ) (k : Fin 2 → ℕ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (s+1), allocation s m *
    (chunkMass s m (y 0) (k 0) * chunkMass s (s-m) (y 1) (k 1))

def binPower (β : ℝ) (k : Fin 2 → ℕ) : ℝ≥0∞ :=
  ∏ a, ENNReal.ofReal (((2 : ℝ)^k a)^(-1-β))

theorem pairChunkMass_coarse {s : ℕ} {y : Fin 2 → ℤ} {k : Fin 2 → ℕ}
    {C β : ℝ} (hC : 0 ≤ C)
    (h : ∀ n ≤ s, ∀ a, chunkMass s n (y a) (k a) ≤
      ENNReal.ofReal (C*((2 : ℝ)^k a)^(-1-β))) :
    pairChunkMass s y k ≤ ENNReal.ofReal (C^2) * binPower β k := by
  unfold pairChunkMass
  calc
    _ ≤ ∑ m ∈ Finset.range (s+1), allocation s m *
        (ENNReal.ofReal (C^2)*binPower β k) := by
      refine Finset.sum_le_sum fun m hm => mul_le_mul' le_rfl ?_
      have hm' : m ≤ s := by simpa using Finset.mem_range.mp hm
      refine (mul_le_mul' (h m hm' 0) (h (s-m) (Nat.sub_le _ _) 1)).trans_eq ?_
      simp only [binPower, Fin.prod_univ_two, ENNReal.ofReal_mul hC, pow_two,
        ENNReal.ofReal_mul hC, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [← Finset.sum_mul, allocation_sum, one_mul]

theorem pairChunkMass_typical {s : ℕ} {y : Fin 2 → ℤ} {k : Fin 2 → ℕ}
    {C D β : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : 4 ≤ s)
    (h : ∀ n ≤ s, ∀ a, chunkMass s n (y a) (k a) ≤
      ENNReal.ofReal (D*((2 : ℝ)^k a)^(-1-β)))
    (ht : ∀ n, s ≤ 4*n → 4*n ≤ 3*s → ∀ a, chunkMass s n (y a) (k a) ≤
      ENNReal.ofReal (C*(chunkScale s)⁻¹*((2 : ℝ)^k a)^(-1-β))) :
    pairChunkMass s y k ≤
      (ENNReal.ofReal ((C*(chunkScale s)⁻¹)^2) +
        atypicalAllocationMass s * ENNReal.ofReal (D^2)) * binPower β k := by
  let X := ENNReal.ofReal ((C*(chunkScale s)⁻¹)^2)*binPower β k
  let Y := ENNReal.ofReal (D^2)*binPower β k
  have hscale : 0 < chunkScale s := by
    unfold chunkScale
    have : 0 < Real.log s := Real.log_pos (by exact_mod_cast (show 1 < s by omega))
    positivity
  have hmain : pairChunkMass s y k ≤ X + atypicalAllocationMass s * Y := by
    calc
      _ ≤ ∑ m ∈ Finset.range (s+1), (allocation s m * X +
          (if 4*m < s ∨ 3*s < 4*m then allocation s m else 0)*Y) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : m ≤ s := by simpa using Finset.mem_range.mp hm
        by_cases he : 4*m < s ∨ 3*s < 4*m
        · rw [if_pos he]
          refine le_trans (mul_le_mul' le_rfl
            (mul_le_mul' (h m hm' 0) (h (s-m) (Nat.sub_le _ _) 1))) ?_
          have hid : ENNReal.ofReal (D*((2 : ℝ)^k 0)^(-1-β)) *
              ENNReal.ofReal (D*((2 : ℝ)^k 1)^(-1-β)) = Y := by
            simp [Y, binPower, Fin.prod_univ_two, ENNReal.ofReal_mul hD, pow_two,
              mul_assoc, mul_left_comm, mul_comm]
          rw [hid]
          exact le_add_left le_rfl
        · rw [if_neg he, zero_mul, add_zero]
          have h1 : s ≤ 4*m := by omega
          have h2 : 4*m ≤ 3*s := by omega
          have h3 : s ≤ 4*(s-m) := by omega
          have h4 : 4*(s-m) ≤ 3*s := by omega
          apply mul_le_mul' le_rfl
          refine (mul_le_mul' (ht m h1 h2 0) (ht (s-m) h3 h4 1)).trans_eq ?_
          have hCs : 0 ≤ C*(chunkScale s)⁻¹ := by positivity
          change ENNReal.ofReal ((C*(chunkScale s)⁻¹)*_) *
            ENNReal.ofReal ((C*(chunkScale s)⁻¹)*_) =
            ENNReal.ofReal ((C*(chunkScale s)⁻¹)^2)*binPower β k
          rw [ENNReal.ofReal_mul hCs, ENNReal.ofReal_mul hCs, pow_two,
            ENNReal.ofReal_mul hCs]
          simp only [binPower, Fin.prod_univ_two]
          ring
      _ = X + atypicalAllocationMass s * Y := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, allocation_sum, one_mul,
          ← Finset.sum_mul]
        rfl
  refine hmain.trans_eq ?_
  dsimp [X, Y]
  ring

/-- Polynomial losses in an atypical allocation are absorbed uniformly. -/
theorem scale_exp_bound : ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 4 ≤ s →
    (chunkScale s)^2 * Real.exp (-(s : ℝ)/8) ≤ K := by
  refine ⟨(32 : ℝ)^4, by norm_num, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hscale : chunkScale s ≤ (s : ℝ)^2 :=
    P421.scale_le_square (by exact_mod_cast (show 1 ≤ s by omega))
  have hscale0 : 0 ≤ chunkScale s := by
    unfold chunkScale
    have : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
    positivity
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hbase := (Real.mul_exp_neg_le_exp_neg_one ((s : ℝ)/32)).trans hexp
  have h0 : 0 ≤ (s : ℝ)/32*Real.exp (-((s : ℝ)/32)) := by positivity
  have hpow := pow_le_pow_left₀ h0 hbase 4
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have he : 4*(-((s : ℝ)/32)) = -(s : ℝ)/8 := by ring
  rw [he, div_pow] at hpow
  have hpoly : (s : ℝ)^4*Real.exp (-(s : ℝ)/8) ≤ (32 : ℝ)^4 := by
    nlinarith
  have hsq : (chunkScale s)^2 ≤ (s : ℝ)^4 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans hpoly

theorem pairChunkMass_bound (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 4 ≤ s → ∀ y k,
      pairChunkMass s y k ≤
        ENNReal.ofReal (C*(chunkScale s)⁻¹^2) * binPower β k := by
  obtain ⟨D, hD, hd⟩ := coarse_bin β hβ hβ1
  obtain ⟨C, hC, s₀, hs₀, hc⟩ := point_mass_range_bin_bound β hβ hβ1
  obtain ⟨K, hK, hk⟩ := scale_exp_bound
  let M := C^2 + 2*K*D^2 + D^2*(s₀ : ℝ)^4 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun s hs y k => ?_⟩
  have hp : 0 < chunkScale s := P421.scale_pos (by exact_mod_cast (show 1 < s by omega))
  have hp0 := hp.ne'
  by_cases hlarge : s₀ ≤ s
  · refine (pairChunkMass_typical hC.le hD.le hs
      (fun n hn a => hd s n hs hn (y a) (k a))
      (fun n hn hn' a => hc s n hlarge hn hn' (y a) (k a))).trans ?_
    apply mul_le_mul' _ le_rfl
    calc
      _ ≤ ENNReal.ofReal ((C*(chunkScale s)⁻¹)^2) +
          ENNReal.ofReal (2*Real.exp (-(s : ℝ)/8))*ENNReal.ofReal (D^2) := by
        gcongr
        exact atypical_allocation_bound s
      _ = ENNReal.ofReal ((C*(chunkScale s)⁻¹)^2 +
          2*Real.exp (-(s : ℝ)/8)*D^2) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
        have he := mul_le_mul_of_nonneg_right (hk s hs) (show 0 ≤ 2*D^2 by positivity)
        have hid : ((C*(chunkScale s)⁻¹)^2+2*Real.exp (-(s : ℝ)/8)*D^2) *
            (chunkScale s)^2 =
            C^2 + 2*D^2*((chunkScale s)^2*Real.exp (-(s : ℝ)/8)) := by
          field_simp
        rw [hid]
        have hid' : (M*(chunkScale s)⁻¹^2)*(chunkScale s)^2 = M := by
          field_simp
        rw [hid']
        dsimp [M]
        nlinarith [sq_nonneg D, pow_nonneg (Nat.cast_nonneg (α := ℝ) s₀) 4]
  · refine (pairChunkMass_coarse hD.le
      (fun n hn a => hd s n hs hn (y a) (k a))).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
    have hs' : (s : ℝ) ≤ s₀ := by exact_mod_cast (show s ≤ s₀ by omega)
    have hsp : (chunkScale s)^2 ≤ (s₀ : ℝ)^4 := by
      have hsc := P421.scale_le_square (T := (s : ℝ))
        (by exact_mod_cast (show 1 ≤ s by omega))
      change chunkScale s ≤ (s : ℝ)^2 at hsc
      have hss := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) s) hs' 2
      have hh := pow_le_pow_left₀ hp.le (hsc.trans hss) 2
      simpa only [← pow_mul] using hh
    have he := mul_le_mul_of_nonneg_right hsp (sq_nonneg D)
    have hid : (M*(chunkScale s)⁻¹^2)*(chunkScale s)^2 = M := by field_simp
    rw [hid]
    dsimp [M]
    nlinarith [sq_nonneg C, mul_nonneg (show 0 ≤ 2*K by positivity) (sq_nonneg D)]

end CriticalFK.P420
