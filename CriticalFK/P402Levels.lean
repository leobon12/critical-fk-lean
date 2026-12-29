import CriticalFK.S21StatementsErasure
import CriticalFK.P402Step

/-! P402: geometric rows and lengths of the boxes. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P402
open CriticalFK.S21

variable {n : ℕ}

theorem r_step (s : Scales) (hR : 2 ≤ s.R) (j : ℕ) : s.r j = s.R * s.r (j + 1) := by
  have : (s.R : ℝ) ≠ 0 := by positivity
  unfold Scales.r; rw [pow_succ]; field_simp

theorem r_lower (s : Scales) (hR : 2 ≤ s.R) {t : ℝ} (ht : 0 < t) {N : ℕ} (h : t ≤ s.r N)
    {j : ℕ} (hj : j ≤ N) : t ≤ s.r j := by
  induction N, hj using Nat.le_induction with
  | base => exact h
  | succ N hN ih =>
    refine ih ?_
    rw [r_step s hR N]
    have : (1 : ℝ) ≤ s.R := by exact_mod_cast (by omega : 1 ≤ s.R)
    nlinarith

theorem P_step (s : Scales) (hR : 2 ≤ s.R) {j : ℕ} (h : Real.exp 8 ≤ s.r (j + 1)) :
    2 * s.P (j + 1) ≤ s.P j := by
  have h0 : 0 < s.r (j + 1) := (Real.exp_pos _).trans_le h
  have hR' : (2 : ℝ) ≤ s.R := by exact_mod_cast hR
  have h2 : 2 * s.r (j + 1) ≤ s.r j := by rw [r_step s hR j]; gcongr
  have hl : Real.log (s.r (j + 1)) ≤ Real.log (s.r j) := Real.log_le_log h0 (by linarith)
  have hl0 := (cut_bounds h).2.2.1
  unfold Scales.P
  calc _ = 2 / Real.pi ^ 2 * (2 * s.r (j + 1)) * Real.log (s.r (j + 1)) := by ring
    _ ≤ _ := by
      have : 0 ≤ s.r j := by linarith
      gcongr

theorem P_antitone (s : Scales) (hR : 2 ≤ s.R) {N : ℕ} (h : Real.exp 8 ≤ s.r N)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : s.P j ≤ s.P i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := r_lower s hR (Real.exp_pos 8) h hj
    have h2 : 0 ≤ s.P (j + 1) := by linarith [show (1 : ℝ) ≤ s.P (j + 1) from (cut_bounds h1).1]
    linarith [ih (by omega), P_step s hR h1]

/-- A size is paid only a bounded number of times by the coarser rows. -/
theorem level_sum (s : Scales) (hR : 2 ≤ s.R) {N : ℕ} (h : Real.exp 8 ≤ s.r N) {v : ℝ}
    (hv : 0 ≤ v) {M : ℕ} (hM : M ≤ N) :
    ∑ j ∈ Finset.range (M + 1), (if v ≤ s.P j then v / s.P j else 0) ≤ 2 := by
  have hP : ∀ j ≤ N, 0 < s.P j := fun j hj => by
    linarith [show (1 : ℝ) ≤ s.P j from (cut_bounds (r_lower s hR (Real.exp_pos 8) h hj)).1]
  have geo : ∀ M ≤ N, ∑ j ∈ Finset.range (M + 1), v / s.P j ≤ 2 * (v / s.P M) := by
    intro M
    induction M with
    | zero => intro hM; simp; linarith [div_nonneg hv (hP 0 hM).le]
    | succ M ih =>
      intro hM
      rw [Finset.sum_range_succ]
      have h1 : v / s.P M ≤ v / (2 * s.P (M + 1)) := by
        have := hP (M + 1) hM
        exact div_le_div_of_nonneg_left hv (by positivity)
          (P_step s hR (r_lower s hR (Real.exp_pos 8) h hM))
      have h2 : v / (2 * s.P (M + 1)) = v / s.P (M + 1) / 2 := by rw [mul_comm, div_mul_eq_div_div]
      linarith [ih (by omega)]
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    split_ifs with h0
    · linarith [(div_le_one (hP 0 hM)).2 h0]
    · norm_num
  | succ M ih =>
    by_cases h0 : v ≤ s.P (M + 1)
    · refine (Finset.sum_le_sum fun j hj => ?_).trans ((geo (M + 1) hM).trans ?_)
      · split_ifs
        · exact le_rfl
        · exact div_nonneg hv (hP j (by have := Finset.mem_range.1 hj; omega)).le
      · linarith [(div_le_one (hP _ hM)).2 h0]
    · rw [Finset.sum_range_succ]
      simp only [h0, ite_false, add_zero]
      exact ih (by omega)

theorem row_sum (s : Scales) (hR : 2 ≤ s.R) (h : Real.exp 8 ≤ s.r (s.J + 1)) {v : ℝ} (hv : 0 ≤ v)
    {m D : ℕ} (depth : Fin m → ℕ) (hd : ∀ e, depth e ≤ s.J)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) :
    ∑ e, (if v ≤ s.P (depth e) then v / s.P (depth e) else 0) ≤ 2 * D := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (s.J + 1))
    (g := depth) (fun e _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hd e)))]
  have hf : ∀ j ∈ Finset.range (s.J + 1), 0 ≤ (if v ≤ s.P j then v / s.P j else 0) := by
    intro j hj
    split_ifs with h0
    · exact div_nonneg hv (hv.trans h0)
    · exact le_rfl
  calc _ ≤ ∑ j ∈ Finset.range (s.J + 1), (D : ℝ) * (if v ≤ s.P j then v / s.P j else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]]
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD j) (hf j hj)
    _ ≤ D * 2 := by
        rw [← Finset.mul_sum]
        gcongr
        exact level_sum s hR h hv (by omega)
    _ = _ := by ring

/-- Lengths of terminal boxes. -/
theorem box_length {m : ℕ} {E : ErasureLayout m} {s : Scales} {U : ℝ}
    (h : E.gridCompatible s U n) (e : Fin m) :
    (E.last e : ℝ) - E.first e ≤ s.r (E.depth e) := by
  obtain ⟨-, -, -, -, k, h1, h2⟩ := h e
  have h3 : ⌈U + k * s.r (E.depth e)⌉ ≤ E.first e := h1 ▸ le_max_right _ _
  have h4 : E.last e ≤ ⌈U + (k + 1) * s.r (E.depth e)⌉ - 1 := h2 ▸ min_le_right _ _
  have h5 := Int.le_ceil (U + k * s.r (E.depth e))
  have h6 := Int.ceil_lt_add_one (U + (k + 1) * s.r (E.depth e))
  have h3' : (⌈U + k * s.r (E.depth e)⌉ : ℝ) ≤ E.first e := by exact_mod_cast h3
  have h4' : (E.last e : ℝ) ≤ ⌈U + (k + 1) * s.r (E.depth e)⌉ - 1 := by exact_mod_cast h4
  linarith

end CriticalFK.P402
