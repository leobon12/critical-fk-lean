import CriticalFK.P421Shell
import CriticalFK.F10WordSplit
import CriticalFK.S21DefsCounting

/-! Splitting raw integrals and oscillations of two-coordinate words, and the
shell estimates for one word read forwards. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P419

theorem natAbs_le_oscillation {n : ℕ} (v : Fin n → ℤ) {t u : ℕ} (ht : t ≤ n) (hu : u ≤ n) :
    ((F10.partialSum v t - F10.partialSum v u).natAbs : ℝ) ≤ F10.oscillation v := by
  unfold F10.oscillation
  exact_mod_cast (Finset.le_sup (f := fun u => (F10.partialSum v t - F10.partialSum v u).natAbs)
    (Finset.mem_range.mpr (by omega : u < n + 1))).trans
    (Finset.le_sup (f := fun t => (Finset.range (n + 1)).sup fun u =>
      (F10.partialSum v t - F10.partialSum v u).natAbs)
      (Finset.mem_range.mpr (by omega : t < n + 1)))

theorem oscillation_le_of {n : ℕ} (v : Fin n → ℤ) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ t ≤ n, ∀ u ≤ n, ((F10.partialSum v t - F10.partialSum v u).natAbs : ℝ) ≤ H) :
    F10.oscillation v ≤ H := by
  unfold F10.oscillation
  apply (Nat.le_floor_iff hH).mp
  refine Finset.sup_le fun t ht => Finset.sup_le fun u hu => Nat.le_floor ?_
  exact h t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))

theorem oscillation_nonneg {n : ℕ} (v : Fin n → ℤ) : 0 ≤ F10.oscillation v := by
  unfold F10.oscillation; positivity

theorem partialSum_append {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) (t : ℕ) :
    F10.partialSum (Fin.append u v) t = F10.partialSum u (min t m) + F10.partialSum v (t - m) := by
  by_cases h : t ≤ m
  · rw [F10.partialSum_append_left u v h, min_eq_left h, Nat.sub_eq_zero_of_le h]
    simp [F10.partialSum]
  · conv_lhs => rw [show t = m + (t - m) by omega, F10.partialSum_append_right]
    rw [min_eq_right (by omega)]

theorem oscillation_append_le {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) :
    F10.oscillation (Fin.append u v) ≤ F10.oscillation u + F10.oscillation v := by
  refine oscillation_le_of _ (add_nonneg (oscillation_nonneg u) (oscillation_nonneg v))
    fun t ht s hs => ?_
  rw [partialSum_append, partialSum_append]
  have h1 := natAbs_le_oscillation u (min_le_right t m) (min_le_right s m)
  have h2 := natAbs_le_oscillation v (show t - m ≤ n by omega) (show s - m ≤ n by omega)
  have h3 := Int.natAbs_add_le (F10.partialSum u (min t m) - F10.partialSum u (min s m))
    (F10.partialSum v (t - m) - F10.partialSum v (s - m))
  rw [show F10.partialSum u (min t m) - F10.partialSum u (min s m) +
    (F10.partialSum v (t - m) - F10.partialSum v (s - m)) =
    F10.partialSum u (min t m) + F10.partialSum v (t - m) -
      (F10.partialSum u (min s m) + F10.partialSum v (s - m)) by ring] at h3
  have h4 : ((F10.partialSum u (min t m) + F10.partialSum v (t - m) -
      (F10.partialSum u (min s m) + F10.partialSum v (s - m))).natAbs : ℝ) ≤
    (F10.partialSum u (min t m) - F10.partialSum u (min s m)).natAbs +
      (F10.partialSum v (t - m) - F10.partialSum v (s - m)).natAbs := by exact_mod_cast h3
  linarith

/-- Signed words. -/
abbrev Word (n : ℕ) := Fin n → Fin 2 × ℤ

/-- Position of one coordinate after `t` steps. -/
def pos {n : ℕ} (w : Word n) (a : Fin 2) (t : ℕ) : ℤ :=
  F10.partialSum (S22.shellCoordinate w a 1) t

/-- Sum of the two coordinate oscillations. -/
def osc {n : ℕ} (w : Word n) : ℝ := ∑ a : Fin 2, F10.oscillation (S22.shellCoordinate w a 1)

theorem osc_nonneg {n : ℕ} (w : Word n) : 0 ≤ osc w :=
  Finset.sum_nonneg fun _ _ => oscillation_nonneg _

theorem coordinate_append {m n : ℕ} (u : Word m) (v : Word n) (a : Fin 2) :
    S22.shellCoordinate (Fin.append u v) a 1 =
      Fin.append (S22.shellCoordinate u a 1) (S22.shellCoordinate v a 1) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [S22.shellCoordinate]

theorem osc_append_le {m n : ℕ} (u : Word m) (v : Word n) :
    osc (Fin.append u v) ≤ osc u + osc v := by
  unfold osc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [coordinate_append]
  exact oscillation_append_le _ _

theorem pos_append_left {m n : ℕ} (u : Word m) (v : Word n) (a : Fin 2) {t : ℕ} (ht : t ≤ m) :
    pos (Fin.append u v) a t = pos u a t := by
  rw [pos, coordinate_append, F10.partialSum_append_left _ _ ht, pos]

theorem pos_append_right {m n : ℕ} (u : Word m) (v : Word n) (a : Fin 2) (t : ℕ) :
    pos (Fin.append u v) a (m + t) = pos u a m + pos v a t := by
  rw [pos, coordinate_append, F10.partialSum_append_right, pos, pos]

theorem pos_zero {n : ℕ} (w : Word n) (a : Fin 2) : pos w a 0 = 0 := by
  simp [pos, F10.partialSum]

theorem abs_pos_le {n : ℕ} (w : Word n) (a : Fin 2) {t : ℕ} (ht : t ≤ n) :
    |(pos w a t : ℝ)| ≤ osc w := by
  have h := natAbs_le_oscillation (S22.shellCoordinate w a 1) ht (Nat.zero_le n)
  have h0 := pos_zero w a
  unfold pos at h0
  rw [h0, sub_zero] at h
  have h1 : F10.oscillation (S22.shellCoordinate w a 1) ≤ osc w :=
    Finset.single_le_sum (f := fun a => F10.oscillation (S22.shellCoordinate w a 1))
      (fun _ _ => oscillation_nonneg _) (Finset.mem_univ a)
  refine le_trans (le_of_eq ?_) (h.trans h1)
  rw [Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem rawIntegral_mono {n : ℕ} {F G : Word n → ℝ≥0∞} (h : ∀ w, F w ≤ G w) :
    S21.rawIntegral n F ≤ S21.rawIntegral n G :=
  ENNReal.tsum_le_tsum fun w => mul_le_mul_right (h w) _

theorem rawIntegral_const_mul {n : ℕ} (K : ℝ≥0∞) (F : Word n → ℝ≥0∞) :
    S21.rawIntegral n (fun w => K * F w) = K * S21.rawIntegral n F := by
  unfold S21.rawIntegral
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => mul_left_comm _ _ _

theorem rawIntegral_append {m n : ℕ} (F : Word (m + n) → ℝ≥0∞) :
    S21.rawIntegral (m + n) F =
      S21.rawIntegral m fun u => S21.rawIntegral n fun v => F (Fin.append u v) := by
  unfold S21.rawIntegral
  rw [← (Fin.appendEquiv m n).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  simp [Fin.appendEquiv, Fin.prod_univ_add, mul_assoc]

theorem rawIntegral_eq (n : ℕ) (F : Word n → ℝ≥0∞) :
    S21.rawIntegral n F = ∫⁻ v, F (P421.wordCode n v) ∂P33.wordLaw P421.sideWeight n := by
  let _ := P421.sideWeight_logTail.isProbabilityMeasure_move
  rw [lintegral_countable', S21.rawIntegral, ← (P421.wordCode n).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [P33.wordLaw, Measure.pi_singleton, P33.moveLaw_singleton, P421.sideWeight_ennreal]
  exact mul_comm _ _

theorem rawIntegral_one (n : ℕ) : S21.rawIntegral n (fun _ => 1) = 1 := by
  rw [rawIntegral_eq]; simp

/-- One word is the forward half of a two-directional shell. -/
theorem rawIntegral_shell (n : ℕ) (F : Word n → ℝ≥0∞) :
    S21.rawIntegral n F = S22.shellIntegral (fun _ : Fin 2 => n) (fun w => F (w 0)) := by
  rw [rawIntegral_eq, P421.shellIntegral_eq]
  exact (P421.pairedLaw_lintegral_eval (fun _ : Fin 2 => n) 0 (fun v => F (P421.wordCode n v))).symm

theorem shellIntegral_mono {n : Fin 2 → ℕ}
    {F G : ((d : Fin 2) → Fin (n d) → Fin 2 × ℤ) → ℝ≥0∞} (h : ∀ w, F w ≤ G w) :
    S22.shellIntegral n F ≤ S22.shellIntegral n G :=
  ENNReal.tsum_le_tsum fun w => mul_le_mul_right (h w) _

theorem osc_le_shell (n : ℕ) (w : (d : Fin 2) → Fin n → Fin 2 × ℤ) :
    osc (w 0) ≤ S22.shellOscillation (fun _ : Fin 2 => n) w :=
  Finset.single_le_sum (f := fun d => osc (w d)) (fun d _ => osc_nonneg (w d)) (Finset.mem_univ 0)

theorem weight_mono {θ D E P : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hE : D ≤ E) (hP : 0 < P) :
    S22.momentWeight θ D P ≤ S22.momentWeight θ E P := by
  unfold S22.momentWeight
  gcongr

theorem weight_scale {θ D P Q : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hP : 0 < P) (hQ : P ≤ Q) :
    S22.momentWeight θ D Q ≤ S22.momentWeight θ D P := by
  unfold S22.momentWeight
  have := div_nonneg hD (hP.le.trans hQ)
  gcongr

/-- Ordinary moment of an untested piece. -/
theorem ordinary {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T D : ℝ, T₀ ≤ T → 0 ≤ D → ∀ n : ℕ, (n : ℝ) ≤ T →
      S21.rawIntegral n (fun v => S22.momentWeight θ (D + osc v) (P421.scale T)) ≤
        ENNReal.ofReal K * S22.momentWeight θ D (P421.scale T) := by
  obtain ⟨K, hK, T₀, hT₀, H⟩ := P421.shell_ordinary_moment hθ hθ1 one_pos
  refine ⟨K, hK, T₀, hT₀, fun T D hT hD n hn => ?_⟩
  rw [rawIntegral_shell]
  refine (shellIntegral_mono fun w => ?_).trans
    (H T D hT hD (fun _ => n) fun _ => by simpa using hn)
  exact weight_mono hθ.le (add_nonneg hD (osc_nonneg _))
    (add_le_add le_rfl (osc_le_shell n w)) (P421.scale_pos (by linarith))

/-- One tested forward half. -/
theorem bit_bound {l θ A : ℝ} (hl : 0 < l) (hl2 : l < 1 / 2) (hθ : 2 * l < θ) (hθ1 : θ < 1)
    (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∃ T₀ : ℝ, (R : ℝ) ^ 2 ≤ T₀ ∧
    ∀ (T D : ℝ) (n : ℕ) (a : Fin 2), T₀ ≤ T → 0 ≤ D → T / 2 ≤ n → (n : ℝ) ≤ T →
      S21.rawIntegral n (fun v =>
        if S22.slotSurvives v a 1 (D + A * P421.scale (T / R))
        then S22.momentWeight θ (D + osc v) (P421.scale T) else 0) ≤
      ENNReal.ofReal (K * (R : ℝ) ^ (-l)) * S22.momentWeight θ D (P421.scale (T / R)) := by
  obtain ⟨K, hK, R₀, hR₀, H⟩ := P421.E11_16_of l θ A (1 / 2) 1 hl hl2 hθ hθ1 hA
    (by norm_num) (by norm_num)
  refine ⟨K, hK, R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H R hR
  refine ⟨T₀, hT₀, fun T D n a hT hD h1 h2 => ?_⟩
  have h64 : (64 : ℝ) ≤ R := by exact_mod_cast hR₀.trans hR
  have hT1 : 1 < T := by nlinarith
  have h := H T D (fun _ => n) {(0, a)} (fun _ => 1) hT hD
    (fun _ => ⟨by linarith, by linarith⟩) (fun _ => .inl rfl) (by simp)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h
  rw [rawIntegral_shell]
  refine le_trans ?_ h
  unfold S22.shellMoment
  refine shellIntegral_mono fun w => ?_
  simp only [Finset.mem_singleton, forall_eq]
  split_ifs with hs hs' hs'
  · exact weight_mono (by linarith) (add_nonneg hD (osc_nonneg _))
      (add_le_add le_rfl (osc_le_shell n w)) (P421.scale_pos hT1)
  · exact absurd hs hs'
  · exact bot_le
  · exact le_rfl

/-- One singular level, whose large value lies in the inner core. -/
theorem singular_bound {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 64 ≤ R → ∃ T₀ : ℝ, (R : ℝ) ^ 2 ≤ T₀ ∧
    ∀ (T D : ℝ) (n : ℕ), T₀ ≤ T → T / 2 ≤ n → (n : ℝ) ≤ T → a * P421.scale T ≤ D →
      S21.rawIntegral n (fun v => S22.momentWeight θ (D + osc v) (P421.scale T)) ≤
      ENNReal.ofReal (K * (R : ℝ) ^ (-θ)) * S22.momentWeight θ D (P421.scale (T / R)) := by
  obtain ⟨K, hK, H⟩ := P421.SingularShellBound_of θ (1 / 2) 1 a hθ hθ1
    (by norm_num) (by norm_num) ha
  refine ⟨K, hK, fun R hR => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H R hR
  refine ⟨T₀, hT₀, fun T D n hT h1 h2 hD => ?_⟩
  have h64 : (64 : ℝ) ≤ R := by exact_mod_cast hR
  have hT1 : 1 < T := by nlinarith
  have hP := P421.scale_pos hT1
  have hD0 : 0 ≤ D := (mul_pos ha hP).le.trans hD
  rw [rawIntegral_shell]
  refine (shellIntegral_mono fun w => ?_).trans
    (H T D (fun _ => n) hT (fun _ => ⟨by linarith, by linarith⟩) hD)
  exact weight_mono hθ.le (add_nonneg hD0 (osc_nonneg _))
    (add_le_add le_rfl (osc_le_shell n w)) hP

end CriticalFK.P419
