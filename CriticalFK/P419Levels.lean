import CriticalFK.P419Words

/-! Nested integration of forward-origin tests, from the outermost level in. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P419

/-- Last integer time of the window at level `j`. -/
def edge (s : S21.Scales) (j : ℕ) : ℕ := ⌊s.r j⌋₊

/-- The part of a forward-origin test that is read before the time `edge s j`. -/
def Test (s : S21.Scales) (bits : ℕ → S21.Bit) (sing : ℕ → Bool) (C c : ℝ) (j : ℕ)
    {n : ℕ} (w : Word n) : Prop :=
  if sing j then ∃ t ≤ edge s (j + 1), ∃ a, c * s.P j ≤ |(pos w a t : ℝ)|
  else ∀ t, edge s (j + 1) < t → t ≤ edge s j →
    -(C * s.P (j + 1)) ≤ (pos w (bits j).coordinate t : ℝ)

theorem scale_eq (s : S21.Scales) (j : ℕ) : s.P j = P421.scale (s.r j) := rfl

theorem r_succ (s : S21.Scales) (j : ℕ) : s.r (j + 1) = s.r j / s.R := by
  simp only [S21.Scales.r, pow_succ, div_div]

/-- The scales which are used: all are large, and they decrease. -/
structure Good (s : S21.Scales) (t₀ : ℝ) : Prop where
  R : 64 ≤ s.R
  t : 2 ≤ t₀
  last : t₀ ≤ s.r (s.J + 1)

variable {s : S21.Scales} {t₀ : ℝ}

theorem Good.T_pos (h : Good s t₀) : 0 < s.T := by
  have h1 : 0 < s.r (s.J + 1) := by linarith [h.t, h.last]
  have h2 : (0 : ℝ) < (s.R : ℝ) ^ (s.J + 1) := by
    have : (0 : ℝ) < s.R := by exact_mod_cast (show 0 < s.R by have := h.R; omega)
    positivity
  unfold S21.Scales.r at h1
  exact (div_pos_iff_of_pos_right h2).mp h1

theorem Good.anti (h : Good s t₀) {i j : ℕ} (hij : i ≤ j) : s.r j ≤ s.r i := by
  have hR : (1 : ℝ) ≤ s.R := by exact_mod_cast (show 1 ≤ s.R by have := h.R; omega)
  unfold S21.Scales.r
  exact div_le_div_of_nonneg_left h.T_pos.le (by positivity) (pow_le_pow_right₀ hR hij)

theorem Good.large (h : Good s t₀) {j : ℕ} (hj : j ≤ s.J + 1) : t₀ ≤ s.r j :=
  h.last.trans (h.anti hj)

theorem Good.edge_anti (h : Good s t₀) {i j : ℕ} (hij : i ≤ j) : edge s j ≤ edge s i :=
  Nat.floor_le_floor (h.anti hij)

theorem Good.edge_le (h : Good s t₀) {j : ℕ} (hj : j ≤ s.J + 1) : (edge s j : ℝ) ≤ s.r j :=
  Nat.floor_le (by linarith [h.large hj, h.t])

theorem Good.P_pos (h : Good s t₀) {j : ℕ} (hj : j ≤ s.J + 1) : 0 < s.P j :=
  P421.scale_pos (by linarith [h.large hj, h.t])

theorem Good.P_anti (h : Good s t₀) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.J + 1) :
    s.P j ≤ s.P i := by
  have h1 := h.large hj
  have h2 := h.t
  have h3 := h.anti hij
  have h4 := P421.scaleConstant_pos
  have h5 : 0 ≤ Real.log (s.r j) := Real.log_nonneg (by linarith)
  have h6 : Real.log (s.r j) ≤ Real.log (s.r i) := Real.log_le_log (by linarith) h3
  rw [scale_eq, scale_eq]
  unfold P421.scale
  have h7 : 0 ≤ s.r i := by linarith
  gcongr

theorem test_append {bits : ℕ → S21.Bit} {sing : ℕ → Bool} {C c : ℝ} {j m n : ℕ}
    (h1 : edge s (j + 1) ≤ m) (h0 : edge s j ≤ m) (u : Word m) (v : Word n) :
    Test s bits sing C c j (Fin.append u v) ↔ Test s bits sing C c j u := by
  unfold Test
  split_ifs
  · refine exists_congr fun t => and_congr_right fun ht => exists_congr fun a => ?_
    rw [pos_append_left u v a (ht.trans h1)]
  · refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun ht => ?_
    rw [pos_append_left u v _ (ht.trans h0)]

theorem rawIntegral_split (F : ∀ n, Word n → ℝ≥0∞) {N a b : ℕ} (h : N = a + b) :
    S21.rawIntegral N (F N) =
      S21.rawIntegral a fun u => S21.rawIntegral b fun v => F (a + b) (Fin.append u v) := by
  subst h
  exact rawIntegral_append _

theorem rawIntegral_zero (n : ℕ) : S21.rawIntegral n (fun _ => 0) = 0 := by
  simp [S21.rawIntegral]

/-- Weighted mass of the tests in `L`, stopped at the end of the window `m`. -/
def weighted (s : S21.Scales) (bits : ℕ → S21.Bit) (sing : ℕ → Bool) (C c θ : ℝ)
    (L : Finset ℕ) (m n : ℕ) : ℝ≥0∞ :=
  S21.rawIntegral n fun w =>
    if ∀ j ∈ L, Test s bits sing C c j w then S22.momentWeight θ (osc w) (s.P m) else 0

variable {bits : ℕ → S21.Bit} {sing : ℕ → Bool} {C c θ : ℝ}

/-- Removing the untested steps outside the window `j`. -/
theorem gap_step (hg : Good s t₀) (hθ : 0 < θ) {K : ℝ}
    (hK : ∀ T D : ℝ, t₀ ≤ T → 0 ≤ D → ∀ n : ℕ, (n : ℝ) ≤ T →
      S21.rawIntegral n (fun v => S22.momentWeight θ (D + osc v) (P421.scale T)) ≤
        ENNReal.ofReal K * S22.momentWeight θ D (P421.scale T))
    {L : Finset ℕ} {m j : ℕ} (hmj : m ≤ j) (hj : j ≤ s.J + 1) (hL : ∀ i ∈ L, j ≤ i) :
    weighted s bits sing C c θ L m (edge s m) ≤
      ENNReal.ofReal K * weighted s bits sing C c θ L j (edge s j) := by
  have hN : edge s m = edge s j + (edge s m - edge s j) := by have := hg.edge_anti hmj; omega
  unfold weighted
  rw [rawIntegral_split (fun n w => if ∀ j ∈ L, Test s bits sing C c j w then
    S22.momentWeight θ (osc w) (s.P m) else 0) hN, ← rawIntegral_const_mul]
  refine rawIntegral_mono fun u => ?_
  have ht (v : Word (edge s m - edge s j)) :
      (∀ i ∈ L, Test s bits sing C c i (Fin.append u v)) ↔ ∀ i ∈ L, Test s bits sing C c i u :=
    forall_congr' fun i => forall_congr' fun hi =>
      test_append (hg.edge_anti (by have := hL i hi; omega)) (hg.edge_anti (hL i hi)) u v
  simp only [ht]
  split_ifs with hu
  · have hPm := hg.P_pos (hmj.trans hj)
    calc
      _ ≤ S21.rawIntegral (edge s m - edge s j)
          (fun v => S22.momentWeight θ (osc u + osc v) (P421.scale (s.r m))) :=
        rawIntegral_mono fun v => weight_mono hθ.le (osc_nonneg _) (osc_append_le u v) hPm
      _ ≤ ENNReal.ofReal K * S22.momentWeight θ (osc u) (s.P m) := by
        refine hK _ _ (hg.large (hmj.trans hj)) (osc_nonneg u) _ (le_trans ?_
          (hg.edge_le (hmj.trans hj)))
        exact_mod_cast Nat.sub_le _ _
      _ ≤ _ := by
        gcongr
        exact weight_scale hθ.le (osc_nonneg u) (hg.P_pos hj) (hg.P_anti hmj hj)
  · rw [rawIntegral_zero]; exact bot_le

theorem Good.shell_length (h : Good s t₀) (ht : 64 ≤ t₀) {j : ℕ} (hj : j ≤ s.J) :
    s.r j / 2 ≤ (edge s j - edge s (j + 1) : ℕ) ∧
      ((edge s j - edge s (j + 1) : ℕ) : ℝ) ≤ s.r j := by
  have h1 := h.edge_le (show j ≤ s.J + 1 by omega)
  have h2 := h.edge_le (show j + 1 ≤ s.J + 1 by omega)
  have h3 : s.r j < edge s j + 1 := Nat.lt_floor_add_one _
  have h4 := h.large (show j ≤ s.J + 1 by omega)
  have h5 : s.r (j + 1) ≤ s.r j / 64 := by
    rw [r_succ]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by exact_mod_cast h.R)
  rw [Nat.cast_sub (h.edge_anti (Nat.le_succ j))]
  have h6 : (0 : ℝ) ≤ edge s (j + 1) := Nat.cast_nonneg _
  constructor <;> linarith

/-- One tested level. -/
theorem tested_step (hg : Good s t₀) (ht₀ : 64 ≤ t₀) (hθ : 0 < θ) (hC : 0 ≤ C) {B : ℝ}
    (hbit : ∀ (T D : ℝ) (n : ℕ) (a : Fin 2), t₀ ≤ T → 0 ≤ D → T / 2 ≤ n → (n : ℝ) ≤ T →
      S21.rawIntegral n (fun v =>
        if S22.slotSurvives v a 1 (D + C * P421.scale (T / s.R))
        then S22.momentWeight θ (D + osc v) (P421.scale T) else 0) ≤
      ENNReal.ofReal B * S22.momentWeight θ D (P421.scale (T / s.R)))
    (hsing : ∀ (T D : ℝ) (n : ℕ), t₀ ≤ T → T / 2 ≤ n → (n : ℝ) ≤ T → c * P421.scale T ≤ D →
      S21.rawIntegral n (fun v => S22.momentWeight θ (D + osc v) (P421.scale T)) ≤
      ENNReal.ofReal B * S22.momentWeight θ D (P421.scale (T / s.R)))
    {L : Finset ℕ} {j : ℕ} (hj : j ≤ s.J) (hL : ∀ i ∈ L, j < i) :
    weighted s bits sing C c θ (insert j L) j (edge s j) ≤
      ENNReal.ofReal B * weighted s bits sing C c θ L (j + 1) (edge s (j + 1)) := by
  have hN : edge s j = edge s (j + 1) + (edge s j - edge s (j + 1)) := by
    have := hg.edge_anti (show j ≤ j + 1 by omega); omega
  obtain ⟨hl, hu'⟩ := hg.shell_length ht₀ hj
  have hT := hg.large (show j ≤ s.J + 1 by omega)
  have hP := hg.P_pos (show j ≤ s.J + 1 by omega)
  unfold weighted
  rw [rawIntegral_split (fun n w => if ∀ i ∈ insert j L, Test s bits sing C c i w then
    S22.momentWeight θ (osc w) (s.P j) else 0) hN, ← rawIntegral_const_mul]
  refine rawIntegral_mono fun u => ?_
  have ht (v : Word (edge s j - edge s (j + 1))) :
      (∀ i ∈ insert j L, Test s bits sing C c i (Fin.append u v)) ↔
        Test s bits sing C c j (Fin.append u v) ∧ ∀ i ∈ L, Test s bits sing C c i u := by
    rw [Finset.forall_mem_insert]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
      test_append (hg.edge_anti (by have := hL i hi; omega)) (hg.edge_anti (hL i hi)) u v
  simp only [ht]
  by_cases hu : ∀ i ∈ L, Test s bits sing C c i u
  swap
  · simp only [hu, and_false, ite_false]
    rw [rawIntegral_zero]; exact bot_le
  simp only [eq_true hu, and_true]
  have hw (v : Word (edge s j - edge s (j + 1))) :
      S22.momentWeight θ (osc (Fin.append u v)) (s.P j) ≤
        S22.momentWeight θ (osc u + osc v) (P421.scale (s.r j)) :=
    weight_mono hθ.le (osc_nonneg _) (osc_append_le u v) hP
  rw [scale_eq s (j + 1), r_succ]
  by_cases hs : sing j
  · by_cases hD : c * s.P j ≤ osc u
    · refine le_trans (rawIntegral_mono fun v => ?_) (hsing (s.r j) (osc u) _ hT hl hu' hD)
      split_ifs
      · exact hw v
      · exact bot_le
    · have hf (v : Word (edge s j - edge s (j + 1))) :
          ¬ Test s bits sing C c j (Fin.append u v) := by
        unfold Test
        rw [ite_eq_left hs]
        rintro ⟨t, ht, a, h⟩
        rw [pos_append_left u v a ht] at h
        exact hD (h.trans (abs_pos_le u a ht))
      simp only [hf, ite_false]
      rw [rawIntegral_zero]; exact bot_le
  · refine le_trans (rawIntegral_mono fun v => ?_)
      (hbit (s.r j) (osc u) _ (bits j).coordinate hT (osc_nonneg u) hl hu')
    split_ifs with h1 h2 h2
    · exact hw v
    · refine absurd (fun t htn => ?_) h2
      have hp := abs_pos_le u (bits j).coordinate le_rfl
      have hp' := le_abs_self (pos u (bits j).coordinate (edge s (j + 1)) : ℝ)
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · have h0 := pos_zero v (bits j).coordinate
        unfold pos at h0
        have h3 := mul_nonneg hC (hg.P_pos (show j + 1 ≤ s.J + 1 by omega)).le
        rw [scale_eq, r_succ] at h3
        rw [h0, Int.cast_zero]
        linarith [osc_nonneg u]
      · unfold Test at h1
        rw [ite_eq_right hs] at h1
        have h3 := h1 (edge s (j + 1) + t) (by omega) (by omega)
        rw [pos_append_right, Int.cast_add, scale_eq, r_succ] at h3
        change _ ≤ (pos v (bits j).coordinate t : ℝ)
        linarith
    · exact bot_le
    · exact le_rfl

end CriticalFK.P419
