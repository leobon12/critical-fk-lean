import CriticalFK.P582Words

/-! The shell estimates E11.16 and its singular form for two separate words, the
second one read backwards; a forward window has an empty second word. -/
noncomputable section
open MeasureTheory Function
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P582

theorem shellIntegral_two (n : Fin 2 → ℕ)
    (F : ((d : Fin 2) → Fin (n d) → Mv) → ℝ≥0∞) :
    S22.shellIntegral n F = S21.rawIntegral (n 0) fun u => S21.rawIntegral (n 1) fun v =>
      F ((piFinTwoEquiv fun d => Fin (n d) → Mv).symm (u, v)) := by
  unfold S22.shellIntegral S21.rawIntegral
  rw [← (piFinTwoEquiv fun d => Fin (n d) → Mv).symm.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [Fin.prod_univ_two, ← mul_assoc]
  rfl

theorem rawIntegral_const (n : ℕ) (K : ℝ≥0∞) : S21.rawIntegral n (fun _ => K) = K := by
  have := P419.rawIntegral_const_mul (n := n) K fun _ => 1
  simpa [P419.rawIntegral_one] using this

/-- The survival bits, read in the two shell words; the second one backwards. -/
def Surv (bits : Finset (Fin 2 × Fin 2)) (q : ℝ) {m n : ℕ} (u : P419.Word m)
    (v : P419.Word n) : Prop :=
  ∀ b ∈ bits, if b.1 = 0 then S22.slotSurvives u b.2 1 q
    else S22.slotSurvives (fun i => v (Fin.rev i)) b.2 (-1) q

theorem osc_empty (v : P419.Word 0) : P419.osc v = 0 := by
  refine le_antisymm ?_ (P419.osc_nonneg v)
  refine Finset.sum_nonpos fun a _ => P419.oscillation_le_of _ le_rfl fun t ht u hu => ?_
  obtain rfl : t = 0 := by omega
  obtain rfl : u = 0 := by omega
  simp

/-- Admissible lengths: both words long, or a forward window. -/
def Lengths (T : ℝ) (bits : Finset (Fin 2 × Fin 2)) (m n : ℕ) : Prop :=
  (T / 2 ≤ m ∧ (m : ℝ) ≤ T) ∧ ((T / 2 ≤ n ∧ (n : ℝ) ≤ T) ∨ (n = 0 ∧ ∀ b ∈ bits, b.1 = 0))

theorem survives_pair (k : Fin 2 → ℕ) (u : P419.Word (k 0)) (v : P419.Word (k 1)) (q : ℝ)
    (d a : Fin 2) :
    (if d = 0 then S22.slotSurvives u a 1 q
      else S22.slotSurvives (fun i => v (Fin.rev i)) a (-1) q) ↔
    S22.slotSurvives ((piFinTwoEquiv fun d => Fin (k d) → Mv).symm (u, fun i => v (Fin.rev i)) d) a
      (if d = 0 then 1 else -1) q := by
  match d with
  | 0 => rw [ite_eq_left rfl, ite_eq_left rfl]; exact Iff.rfl
  | 1 => rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]; exact Iff.rfl

theorem two_sided {θ D P : ℝ} (hθ : 0 < θ) (hD : 0 ≤ D) (hP : 0 < P)
    (bits : Finset (Fin 2 × Fin 2)) (q : ℝ) (k : Fin 2 → ℕ) :
    (S21.rawIntegral (k 0) fun u => S21.rawIntegral (k 1) fun v =>
      if Surv bits q u v then S22.momentWeight θ (D + (P419.osc u + P419.osc v)) P else 0) ≤
    S22.shellMoment k bits (fun d => if d = 0 then 1 else -1) θ D P q := by
  rw [S22.shellMoment, shellIntegral_two]
  refine P419.rawIntegral_mono fun u => ?_
  rw [← rawIntegral_reverse (k 1) (fun v => if ∀ b ∈ bits, S22.slotSurvives _ _ _ _ then _ else 0)]
  refine P419.rawIntegral_mono fun v => ?_
  by_cases h : Surv bits q u v
  · rw [ite_eq_left h, ite_eq_left fun b hb => (survives_pair k u v q b.1 b.2).mp (h b hb)]
    refine P419.weight_mono hθ.le (add_nonneg hD (add_nonneg (P419.osc_nonneg _)
      (P419.osc_nonneg _))) (add_le_add le_rfl ?_) hP
    rw [S22.shellOscillation, Fin.sum_univ_two]
    exact add_le_add le_rfl (osc_le_reverse v)
  · rw [ite_eq_right h]; exact bot_le

/-- Transfer of a two-sided shell estimate. -/
theorem transfer {θ D P : ℝ} (hθ : 0 < θ) (hD : 0 ≤ D) (hP : 0 < P) {T : ℝ}
    (bits : Finset (Fin 2 × Fin 2)) (q : ℝ) (B : ℝ≥0∞) {m n : ℕ} (hl : Lengths T bits m n)
    (H : ∀ k : Fin 2 → ℕ, (∀ d, T / 2 ≤ k d ∧ (k d : ℝ) ≤ T) →
      S22.shellMoment k bits (fun d => if d = 0 then 1 else -1) θ D P q ≤ B) :
    (S21.rawIntegral m fun u => S21.rawIntegral n fun v =>
      if Surv bits q u v then S22.momentWeight θ (D + (P419.osc u + P419.osc v)) P else 0) ≤ B := by
  obtain ⟨hm, hn | ⟨rfl, hb⟩⟩ := hl
  · exact (two_sided hθ hD hP bits q ![m, n]).trans
      (H ![m, n] (Fin.forall_fin_two.mpr ⟨hm, hn⟩))
  · refine le_trans ?_ ((two_sided hθ hD hP bits q fun _ => m).trans (H (fun _ => m) fun _ => hm))
    refine P419.rawIntegral_mono fun u => ?_
    have hs {j : ℕ} (v : P419.Word j) :
        Surv bits q u v ↔ ∀ b ∈ bits, S22.slotSurvives u b.2 1 q :=
      forall_congr' fun b => forall_congr' fun h => by rw [ite_eq_left (hb b h)]
    simp only [hs, osc_empty, add_zero]
    refine (rawIntegral_const 0 _).le.trans ((rawIntegral_const m _).ge.trans ?_)
    refine P419.rawIntegral_mono fun v => ?_
    split_ifs
    · exact P419.weight_mono hθ.le (add_nonneg hD (P419.osc_nonneg _))
        (add_le_add le_rfl (le_add_of_nonneg_right (P419.osc_nonneg _))) hP
    · exact le_rfl

theorem bits_bound {l θ A : ℝ} (hl : 0 < l) (hl2 : l < 1 / 2) (hθ : 2 * l < θ) (hθ1 : θ < 1)
    (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∃ T₀ : ℝ, (R : ℝ) ^ 2 ≤ T₀ ∧
    ∀ (T D : ℝ) (m n : ℕ) (bits : Finset (Fin 2 × Fin 2)), T₀ ≤ T → 0 ≤ D →
      Lengths T bits m n → bits.card ∈ ({1, 2} : Finset ℕ) →
      (S21.rawIntegral m fun u => S21.rawIntegral n fun v =>
        if Surv bits (D + A * P421.scale (T / R)) u v
        then S22.momentWeight θ (D + (P419.osc u + P419.osc v)) (P421.scale T) else 0) ≤
      ENNReal.ofReal (K * (R : ℝ) ^ (-l * bits.card)) *
        S22.momentWeight θ D (P421.scale (T / R)) := by
  obtain ⟨K, hK, R₀, hR₀, H⟩ := P421.E11_16_of l θ A (1 / 2) 1 hl hl2 hθ hθ1 hA
    (by norm_num) (by norm_num)
  refine ⟨K, hK, R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H R hR
  refine ⟨T₀, hT₀, fun T D m n bits hT hD hL hb => ?_⟩
  have h64 : (64 : ℝ) ≤ R := by exact_mod_cast hR₀.trans hR
  have hT1 : 1 < T := by nlinarith
  exact transfer (by linarith) hD (P421.scale_pos hT1) bits _ _ hL fun k hk =>
    H T D k bits _ hT hD (fun d => ⟨by linarith [(hk d).1], by linarith [(hk d).2]⟩)
      (fun d => by by_cases h : d = 0 <;> simp [h]) hb

theorem singular_bound {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 64 ≤ R → ∃ T₀ : ℝ, (R : ℝ) ^ 2 ≤ T₀ ∧
    ∀ (T D : ℝ) (m n : ℕ), T₀ ≤ T → Lengths T ∅ m n → a * P421.scale T ≤ D →
      (S21.rawIntegral m fun u => S21.rawIntegral n fun v =>
        S22.momentWeight θ (D + (P419.osc u + P419.osc v)) (P421.scale T)) ≤
      ENNReal.ofReal (K * (R : ℝ) ^ (-θ)) * S22.momentWeight θ D (P421.scale (T / R)) := by
  obtain ⟨K, hK, H⟩ := P421.SingularShellBound_of θ (1 / 2) 1 a hθ hθ1
    (by norm_num) (by norm_num) ha
  refine ⟨K, hK, fun R hR => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H R hR
  refine ⟨T₀, hT₀, fun T D m n hT hL hD => ?_⟩
  have h64 : (64 : ℝ) ≤ R := by exact_mod_cast hR
  have hT1 : 1 < T := by nlinarith
  have hP := P421.scale_pos hT1
  have := transfer hθ ((mul_pos ha hP).le.trans hD) hP ∅ 0 (ENNReal.ofReal (K * (R : ℝ) ^ (-θ)) *
    S22.momentWeight θ D (P421.scale (T / R))) hL fun k hk =>
      (P419.shellIntegral_mono fun w => by split_ifs; exacts [le_rfl, bot_le]).trans
        (H T D k hT (fun d => ⟨by linarith [(hk d).1], by linarith [(hk d).2]⟩) hD)
  simpa [Surv] using this

theorem ordinary_bound {θ c : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ n : ℕ, (n : ℝ) ≤ c * T →
      S21.rawIntegral n (fun v => S22.momentWeight θ (P419.osc v) (P421.scale T)) ≤
        ENNReal.ofReal K := by
  obtain ⟨K, hK, T₀, hT₀, H⟩ := P421.shell_ordinary_moment hθ hθ1 hc
  refine ⟨K, hK, T₀, hT₀, fun T hT n hn => ?_⟩
  rw [P419.rawIntegral_shell]
  have h := H T 0 hT le_rfl (fun _ => n) fun _ => hn
  rw [P420.weight_zero hθ, mul_one] at h
  refine (P419.shellIntegral_mono fun w => ?_).trans h
  rw [zero_add]
  exact P419.weight_mono hθ.le (P419.osc_nonneg _) (P419.osc_le_shell n w)
    (P421.scale_pos (by linarith))

end CriticalFK.P582
