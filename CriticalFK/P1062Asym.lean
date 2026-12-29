import CriticalFK.P1062Harm
import CriticalFK.P483Step

/-! P1062: the disk weights against `log S / i ^ 2`, uniformly, for large `S`. -/
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace CriticalFK.P1062
open P483

/-- The size of the weights at scale `S`. -/
def L (S : ℕ) : ℝ := 8 / Real.pi ^ 2 * Real.log S

lemma log_atTop : Tendsto (fun S : ℕ => Real.log S) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma L_atTop : Tendsto L atTop atTop := log_atTop.const_mul_atTop (by positivity)

lemma weight_near : ∀ᶠ i : ℕ in atTop,
    15 / 16 * L i ≤ S03.f i * (i : ℝ) ^ 2 ∧ S03.f i * (i : ℝ) ^ 2 ≤ 9 / 8 * L i := by
  have h := disk_bounds.2.1
  filter_upwards [h.eventually (Icc_mem_nhds (show (15 / 16 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 9 / 8 by norm_num)),
    eventually_ge_atTop 2] with i hi h2
  have h3 : 0 < Real.log i := Real.log_pos (by exact_mod_cast h2)
  have hpi := Real.pi_pos
  have e : S03.f i * (i : ℝ) ^ 2 = (Real.pi ^ 2 * (i : ℝ) ^ 2 * S03.f i / (8 * Real.log i)) * L i := by
    unfold L; field_simp
  have hL : 0 ≤ L i := by unfold L; positivity
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right hi.1 hL, mul_le_mul_of_nonneg_right hi.2 hL⟩

theorem weight_uniform : ∀ᶠ S : ℕ in atTop,
    (∀ i : ℕ, i ≤ S → S03.f i * (i : ℝ) ^ 2 ≤ 9 / 8 * L S) ∧
      ∀ i : ℕ, (S : ℝ) ^ (15 / 16 : ℝ) ≤ i → 7 / 8 * L S ≤ S03.f i * (i : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 weight_near
  have hp : Tendsto (fun S : ℕ => (S : ℝ) ^ (15 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [L_atTop.eventually_ge_atTop (∑ i ∈ Finset.range N, S03.f i * (i : ℝ) ^ 2),
    hp.eventually_ge_atTop (N : ℝ), eventually_ge_atTop 2] with S h1 h2 h3
  have hS : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hl : 0 < Real.log S := Real.log_pos (by exact_mod_cast h3)
  have hL : 0 ≤ L S := by unfold L; positivity
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hiN : i < N
    · have := Finset.single_le_sum (f := fun i : ℕ => S03.f i * (i : ℝ) ^ 2)
        (fun j _ => mul_nonneg (P161.f_pos recursion j).le (sq_nonneg _)) (Finset.mem_range.2 hiN)
      linarith
    · refine (hN i (not_lt.1 hiN)).2.trans ?_
      unfold L
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp; positivity
      · gcongr
  · have h4 := (hN i (by exact_mod_cast h2.trans hi)).1
    have h5 : 15 / 16 * Real.log S ≤ Real.log i := by
      rw [← Real.log_rpow hS]; exact Real.log_le_log (by positivity) hi
    have h6 : 15 / 16 * L S ≤ L i := by
      unfold L
      calc 15 / 16 * (8 / Real.pi ^ 2 * Real.log S) = 8 / Real.pi ^ 2 * (15 / 16 * Real.log S) := by ring
        _ ≤ _ := by gcongr
    linarith

/-- The cut below which the lower bound of the weights is not used. -/
def cut (S : ℕ) : ℕ := ⌈(S : ℝ) ^ (15 / 16 : ℝ)⌉₊

theorem cut_small : ∀ᶠ S : ℕ in atTop, 1 ≤ cut S ∧ ∀ R, S = R + 2 → (cut S : ℝ) * (2 * H (2 * R) + 1) ≤ R := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := h.bound (show (0 : ℝ) < 1 / 100 by norm_num)
  filter_upwards [h1, log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 4] with S h2 h3 h4
  have hS4 : (4 : ℝ) ≤ S := by exact_mod_cast h4
  have hS : (0 : ℝ) < S := by linarith
  have hu : 1 ≤ (S : ℝ) ^ (15 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hc : (cut S : ℝ) ≤ 2 * (S : ℝ) ^ (15 / 16 : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (S : ℝ) ^ (15 / 16 : ℝ) by positivity)
    unfold cut; linarith
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), fun R hR => ?_⟩
  have hR' : (S : ℝ) = R + 2 := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  simp only [Function.comp_apply, Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)] at h2
  have h5 : H (2 * R) ≤ 2 + Real.log S := by
    refine (H_le _).trans ?_
    have h6 : Real.log ((2 * R : ℕ) : ℝ) ≤ Real.log (2 * S) :=
      Real.log_le_log (by push_cast; positivity) (by push_cast; linarith)
    rw [Real.log_mul (by norm_num) hS.ne'] at h6
    have := Real.log_two_lt_d9
    linarith
  have h7 : 2 * H (2 * R) + 1 ≤ 7 / 100 * (S : ℝ) ^ (1 / 16 : ℝ) := by linarith
  calc (cut S : ℝ) * (2 * H (2 * R) + 1)
      ≤ (2 * (S : ℝ) ^ (15 / 16 : ℝ)) * (7 / 100 * (S : ℝ) ^ (1 / 16 : ℝ)) := by
        have := H_nonneg (2 * R)
        gcongr
    _ = 14 / 100 * ((S : ℝ) ^ (15 / 16 : ℝ) * (S : ℝ) ^ (1 / 16 : ℝ)) := by ring
    _ = 14 / 100 * S := by rw [← Real.rpow_add hS]; norm_num
    _ ≤ R := by linarith

end CriticalFK.P1062
