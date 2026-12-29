import CriticalFK.P1507Jump

/-! P1507. The mass of all short words with a given far end point is small against the
mass of the words of macroscopic length: at most `ε T_P / P²`. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P1507
open P33

variable {w : ℤ → ℝ}

lemma time_bounds {P : ℝ} (hP : Real.exp 1 ≤ P) :
    0 < P ∧ 1 ≤ Real.log P ∧ 0 < F05.peelingTime P ∧
      F05.peelingTime P * Real.log P ≤ 8 * P ∧ P ≤ F05.peelingTime P * Real.log P := by
  have hP0 : 0 < P := (Real.exp_pos 1).trans_le hP
  have hl : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).2 hP
  have e : F05.peelingTime P * Real.log P = Real.pi ^ 2 / 2 * P := by
    unfold F05.peelingTime; field_simp
  have h1 : 0 < F05.peelingTime P := by unfold F05.peelingTime; positivity
  refine ⟨hP0, hl, h1, ?_, ?_⟩ <;> rw [e]
  · have : Real.pi ^ 2 / 2 ≤ 8 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    gcongr
  · have : 1 ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
    exact le_mul_of_one_le_left hP0.le this

/-- One far end point at a time n = ρ⁴ T, with n not too small. -/
lemma term_le (h : LogTail w) {c : ℝ} (hc : 0 < c) : ∃ C P₀ : ℝ, 0 < C ∧ ∀ P ≥ P₀, ∀ n : ℕ,
    P ≤ ((n / 2 : ℕ) : ℝ) ^ 8 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ρ ^ 4 * F05.peelingTime P = n →
      ∀ s x, c * P ≤ |(co s x : ℝ)| → endMass w n x ≤ C / (P ^ 2 * ρ ^ 3) := by
  obtain ⟨C₁, h1, H1⟩ := local_bounds h
  obtain ⟨C₂, K₂, h2, H2⟩ := weight_le h
  obtain ⟨C₃, K₃, h3, H3⟩ := dev_le h
  set M := max (max K₂ K₃) 2 with hM
  have hM2 : 2 ≤ M := le_max_right _ _
  refine ⟨2 * C₁ * C₂ + 2 * (320 * 4 / c ^ 2 * (9 * C₁)),
    max (max (Real.exp 1) 8) (max (M ^ 2) (Real.exp (32 * C₃ / c))), by positivity,
    fun P hP n hn ρ hρ hρ1 hρn s x hx => ?_⟩
  have hPe : Real.exp 1 ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have hP8 : 8 ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have hPM : M ^ 2 ≤ P := (le_max_left _ _).trans ((le_max_right _ _).trans hP)
  have hPC : Real.exp (32 * C₃ / c) ≤ P := (le_max_right _ _).trans ((le_max_right _ _).trans hP)
  obtain ⟨hP0, hl, hT, hT1, hT2⟩ := time_bounds hPe
  have hlC : 32 * C₃ / c ≤ Real.log P := (Real.le_log_iff_exp_le hP0).2 hPC
  set L := Real.log P with hL
  set T := F05.peelingTime P with hTdef
  have hL0 : 0 < L := by linarith
  -- the two halves
  set m := n / 2 with hm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hn; norm_num at hn; linarith
    · exact h0
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, n' + 1 = m + r := ⟨n' + 1 - m, by omega⟩
  have hmr : m ≤ r := by omega
  have hmn : m ≤ n' := by omega
  have pw : ∀ k : ℕ, m ≤ k → P ≤ (k : ℝ) ^ 8 := fun k hk => hn.trans (by gcongr)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hnm : ((n' + 1 : ℕ) : ℝ) ≤ 3 * m := by
    have : n' + 1 ≤ 3 * m := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := by positivity
  have hn2 : ((n' + 1 : ℕ) : ℝ) ≤ 2 * n' := by
    have : n' + 1 ≤ 2 * n' := by omega
    exact_mod_cast this
  have hn'0 : (0 : ℝ) < n' := by linarith
  have hnT : ((n' + 1 : ℕ) : ℝ) ≤ T := by
    rw [← hρn]; exact mul_le_of_le_one_left hT.le (pow_le_one₀ hρ.le hρ1)
  set N : ℝ := ((n' + 1 : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n')
  -- the level of truncation
  set K := P * ρ with hK
  have hK0 : 0 < K := by positivity
  have hKP : K ≤ P := mul_le_of_le_one_right hP0.le hρ1
  have hT8 : T ≤ 8 * P := by nlinarith
  have hK4 : P ^ 2 ≤ K ^ 4 := by
    have a1 : 1 ≤ ρ ^ 4 * (8 * P) := by
      calc (1 : ℝ) ≤ ρ ^ 4 * T := by rw [hρn]; exact hN1
        _ ≤ _ := by gcongr
    have a2 : P ^ 2 * 1 ≤ P ^ 2 * (ρ ^ 4 * (8 * P)) := by gcongr
    have a3 : P ^ 2 * (ρ ^ 4 * (8 * P)) = (ρ ^ 4 * P ^ 3) * 8 := by ring
    have a4 : (ρ ^ 4 * P ^ 3) * 8 ≤ (ρ ^ 4 * P ^ 3) * P := by gcongr
    have a5 : (ρ ^ 4 * P ^ 3) * P = K ^ 4 := by rw [hK]; ring
    linarith
  have hKM : M ≤ K := by
    by_contra hcon
    rw [not_le] at hcon
    have b1 : K ^ 4 < M ^ 4 := by gcongr
    have b2 : M ^ 4 ≤ P ^ 2 := by
      calc M ^ 4 = (M ^ 2) ^ 2 := by ring
        _ ≤ P ^ 2 := by gcongr
    linarith
  have hK2 : K₂ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hKM
  have hK3 : K₃ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hKM
  have hK1 : 1 < K := by linarith
  have hlK : Real.log K ≤ L := Real.log_le_log hK0 hKP
  have hlK0 : 0 ≤ Real.log K := Real.log_nonneg hK1.le
  -- the large jump
  have hb : ∀ k, coMass w n' (oth s) k ≤ C₁ / (n' * L) := (H1 P hPe n' (pw n' hmn)).1 (oth s)
  have J := jump_le h (m := C₂ * (L / K ^ 2)) (by positivity)
    (fun d hd => (H2 K hK2 d hd).trans (by gcongr)) n' s hb x
  -- the truncated part
  set R := c * P / 2 with hR
  have hR0 : 0 < R := by positivity
  have hdev : ∀ k : ℕ, (k : ℝ) ≤ N → wordLaw w k
      {v | R ≤ |(co s (S12.integerEndpoint v) : ℝ)| ∧ Tame K s v} ≤
        ENNReal.ofReal (320 * (N * (K * L) / R ^ 2)) := by
    intro k hk
    refine (H3 K hK3 hK1 R hR0 k ?_ s).trans (ENNReal.ofReal_le_ofReal (by gcongr))
    have a1 : (k : ℝ) * L ≤ 8 * P := by
      calc (k : ℝ) * L ≤ T * L := by gcongr; exact hk.trans hnT
        _ ≤ _ := hT1
    have a2 : 32 * C₃ ≤ L * c := by rwa [div_le_iff₀ hc] at hlC
    have a3 : (k : ℝ) * (32 * C₃) ≤ k * (L * c) := by gcongr
    have a4 : (k : ℝ) * L * c ≤ 8 * P * c := by gcongr
    rw [hR]; linarith
  have hB : ∀ k : ℕ, m ≤ k → ∀ z, endMass w k z ≤ 9 * C₁ / (N * L) ^ 2 := by
    intro k hk z
    refine ((H1 P hPe k (pw k hk)).2 z).trans ?_
    have hmk : (m : ℝ) ≤ k := by exact_mod_cast hk
    have a1 : N * L ≤ 3 * (k * L) := by nlinarith
    have hk0 : (0 : ℝ) < k := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C₁ * (N * L) ^ 2 ≤ C₁ * (3 * (k * L)) ^ 2 := by gcongr
      _ = _ := by ring
  have hrN : (r : ℝ) ≤ N := by
    have : r ≤ n' + 1 := by omega
    rw [hN]; exact_mod_cast this
  have hmN : (m : ℝ) ≤ N := by
    have : m ≤ n' + 1 := by omega
    rw [hN]; exact_mod_cast this
  have S := halves_le h (K := K) (R := R) (B := 9 * C₁ / (N * L) ^ 2)
    (D := 320 * (N * (K * L) / R ^ 2)) (by positivity) s (x := x)
    (by rw [hR]; linarith) m r (hB m le_rfl) (hB r hmr) (hdev m hmN) (hdev r hrN) (by positivity)
  rw [← hr] at S
  have := h.isProbabilityMeasure_word (n' + 1)
  have hsplit : {v : Fin (n' + 1) → S08.RawMove | S12.integerEndpoint v = x} ⊆
      {v | S12.integerEndpoint v = x ∧ ∃ i, (v i).1 = s ∧ K < |((v i).2 : ℝ)|} ∪
        {v | S12.integerEndpoint v = x ∧ Tame K s v} := by
    intro v hv
    by_cases hb : ∃ i, (v i).1 = s ∧ K < |((v i).2 : ℝ)|
    · exact Or.inl ⟨hv, hb⟩
    · push Not at hb
      exact Or.inr ⟨hv, hb⟩
  have total := (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add J S))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_endMass h,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at total
  refine total.trans ?_
  -- arithmetic
  have hNL : ρ ^ 4 * P ≤ N * L := by
    rw [← hρn, mul_assoc]; gcongr
  have e1 : ((n' : ℝ) + 1) * (C₂ * (L / K ^ 2) * (C₁ / (n' * L))) ≤ 2 * C₁ * C₂ / (P ^ 2 * ρ ^ 3) := by
    have a1 : ((n' : ℝ) + 1) ≤ 2 * n' := by rw [hN] at hn2; push_cast at hn2; exact hn2
    calc _ ≤ (2 * (n' : ℝ)) * (C₂ * (L / K ^ 2) * (C₁ / (n' * L))) := by gcongr
      _ = 2 * C₁ * C₂ / (P ^ 2 * ρ ^ 2) := by rw [hK]; field_simp
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
  have e2 : 2 * (320 * (N * (K * L) / R ^ 2) * (9 * C₁ / (N * L) ^ 2)) ≤
      2 * (320 * 4 / c ^ 2 * (9 * C₁)) / (P ^ 2 * ρ ^ 3) := by
    have hNL0 : 0 < N * L := by positivity
    calc _ = 2 * (320 * 4 / c ^ 2 * (9 * C₁)) * (ρ / (P * (N * L))) := by
          rw [hR, hK]; field_simp; ring
      _ ≤ 2 * (320 * 4 / c ^ 2 * (9 * C₁)) * (ρ / (P * (ρ ^ 4 * P))) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ 2 * C₁ * C₂ / (P ^ 2 * ρ ^ 3) + 2 * (320 * 4 / c ^ 2 * (9 * C₁)) / (P ^ 2 * ρ ^ 3) :=
        add_le_add e1 e2
    _ = _ := by rw [← add_div]

/-- Crude bound at the very small times. -/
lemma small_le (h : LogTail w) {c : ℝ} (hc : 0 < c) : ∃ C M : ℝ, 0 < C ∧ ∀ P ≥ M, ∀ n : ℕ,
    M * n ≤ P → ∀ s x, c * P ≤ |(co s x : ℝ)| →
      endMass w n x ≤ C * ((n : ℝ) ^ 3 * Real.log P / P ^ 2) := by
  obtain ⟨C₂, K₂, h2, H2⟩ := weight_le h
  refine ⟨8 * C₂ / c ^ 2, max (max (Real.exp 1) c) (2 * max K₂ 1 / c), by positivity,
    fun P hP n hn s x hx => ?_⟩
  have hPe : Real.exp 1 ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have hPc : c ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  obtain ⟨hP0, hl, -, -, -⟩ := time_bounds hPe
  have hcP : 0 < c * P := by positivity
  cases n with
  | zero =>
    have : {v : Fin 0 → S08.RawMove | S12.integerEndpoint v = x} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro rfl
      have e : co s (S12.integerEndpoint v) = 0 := by rw [end_eq]; cases s <;> simp [co]
      rw [e] at hx; simp at hx; linarith
    unfold endMass; rw [this]; simp
  | succ n =>
    have := h.isProbabilityMeasure_word (n + 1)
    have := h.isProbabilityMeasure_word n
    set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
    have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    set K := c * P / (2 * N) with hK
    have hK0 : 0 < K := by positivity
    have hKM : max K₂ 1 ≤ K := by
      have a1 : 2 * max K₂ 1 / c * N ≤ P := (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)).trans hn
      rw [hK, le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at a1
      linarith
    have hlK : Real.log K ≤ 2 * Real.log P := by
      have a1 : K ≤ P ^ 2 := by
        rw [hK, div_le_iff₀ (by positivity)]
        have a2 : c * P ≤ P ^ 2 := by nlinarith
        nlinarith [sq_nonneg P]
      calc _ ≤ Real.log (P ^ 2) := Real.log_le_log hK0 a1
        _ = _ := by rw [Real.log_pow]; norm_num
    have J := jump_le h (m := C₂ * (2 * Real.log P / K ^ 2)) (b := 1) (by positivity)
      (fun d hd => (H2 K ((le_max_left _ _).trans hKM) d hd).trans (by gcongr)) n s
      (fun k => by
        unfold coMass
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)) x
    have hsub : {v : Fin (n + 1) → S08.RawMove | S12.integerEndpoint v = x} ⊆
        {v | S12.integerEndpoint v = x ∧ ∃ i, (v i).1 = s ∧ K < |((v i).2 : ℝ)|} := by
      intro v hv
      refine ⟨hv, ?_⟩
      by_contra hcon
      push Not at hcon
      have a1 : |(co s x : ℝ)| ≤ N * K := by
        rw [← show S12.integerEndpoint v = x from hv, end_eq, co_sum]; push_cast
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _i : Fin (n + 1), K := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [co_vz]
              split_ifs with hi
              · exact hcon i hi
              · simpa using hK0.le
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have a2 : N * K = c * P / 2 := by rw [hK]; field_simp
      linarith
    have total := (measure_mono hsub).trans J
    rw [← ofReal_endMass h, ENNReal.ofReal_le_ofReal_iff (by positivity)] at total
    refine total.trans (le_of_eq ?_)
    have e : (n : ℝ) + 1 = N := by rw [hN]; push_cast; ring
    rw [e, hK]; field_simp; ring

lemma root_four {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 4 : ℝ)) ^ 4 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

/-- The sum of n^(-3/4). -/
lemma sum_root (M : ℕ) : ∑ n ∈ Finset.range (M + 1), (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3)⁻¹ ≤
    4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    set v := (M : ℝ) ^ (1 / 4 : ℝ)
    set u := ((M + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
    have hv : 0 ≤ v := by positivity
    have hu : 0 < u := by positivity
    have e1 : v ^ 4 = M := root_four (by positivity)
    have e2 : u ^ 4 = M + 1 := by
      have : u ^ 4 = ((M + 1 : ℕ) : ℝ) := root_four (by positivity)
      rw [this]; push_cast; rfl
    have huv : v ≤ u := by
      by_contra hcon
      rw [not_le] at hcon
      have : u ^ 4 < v ^ 4 := by gcongr
      linarith
    have h3 : (u ^ 3)⁻¹ ≤ 4 * u - 4 * v := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have a1 : v ^ 2 ≤ u ^ 2 := by gcongr
      have a2 : v ^ 3 ≤ u ^ 3 := by gcongr
      have a3 : u ^ 2 * v ≤ u ^ 2 * u := by gcongr
      have a4 : u * v ^ 2 ≤ u * u ^ 2 := by gcongr
      have a5 : (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) = 1 := by
        linear_combination e2 - e1
      have a6 : 0 ≤ u - v := by linarith
      nlinarith [mul_le_mul_of_nonneg_left
        (show u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 ≤ 4 * u ^ 3 by nlinarith) a6]
    linarith

/-- All times below a T together. -/
theorem green_le (h : LogTail w) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ a P₀ : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ P ≥ P₀, ∀ M : ℕ, (∀ n < M, (n : ℝ) < a * F05.peelingTime P) →
      ∀ s x, c * P ≤ |(co s x : ℝ)| →
        ∑ n ∈ Finset.range M, endMass w n x ≤ ε * (F05.peelingTime P / P ^ 2) := by
  obtain ⟨C, P₁, hC, H1⟩ := term_le h hc
  obtain ⟨D, B, hD, H2⟩ := small_le h hc
  set α := min 1 (ε / (8 * C)) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαC : 4 * α * C ≤ ε / 2 := by
    have : α ≤ ε / (8 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set Q := max (max 1 |B|) (max 3 (216 * 64 * D / ε)) with hQ
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨α ^ 4, max (max P₁ B) (max (Real.exp 1) (Q ^ 8)), by positivity,
    pow_le_one₀ hα0.le hα1, fun P hP M hM s x hx => ?_⟩
  have hP1 : P₁ ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have hPB : B ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have hPe : Real.exp 1 ≤ P := (le_max_left _ _).trans ((le_max_right _ _).trans hP)
  have hPQ : Q ^ 8 ≤ P := (le_max_right _ _).trans ((le_max_right _ _).trans hP)
  obtain ⟨hP0, hl, hT, hT1, hT2⟩ := time_bounds hPe
  set T := F05.peelingTime P with hTdef
  set L := Real.log P with hL
  -- the eighth root
  set q := P ^ (1 / 8 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq8 : q ^ 8 = P := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
  have hQq : Q ≤ q := by
    by_contra hcon
    rw [not_le] at hcon
    have : q ^ 8 < Q ^ 8 := by gcongr
    linarith
  have hq1 : 1 ≤ q := hQ1.trans hQq
  have hqB : B ≤ q := (le_abs_self B).trans
    (((le_max_right _ _).trans (le_max_left _ _)).trans hQq)
  have hq3 : 3 ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQq
  have hqD : 216 * 64 * D / ε ≤ q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQq
  have hLq : L ≤ 8 * q := by
    have a1 := Real.log_le_sub_one_of_pos hq0
    have a2 : L = 8 * Real.log q := by rw [hL, ← hq8, Real.log_pow]; norm_num
    linarith
  set S := D * ((3 * q) ^ 3 * L / P ^ 2) with hS
  have hS0 : 0 ≤ S := by positivity
  set θ := T ^ (1 / 4 : ℝ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ4 : θ ^ 4 = T := root_four hT.le
  have hterm : ∀ n ∈ Finset.range M, endMass w n x ≤
      (if (n : ℝ) < 3 * q then S else 0) +
        C * θ ^ 3 / P ^ 2 * (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3)⁻¹ := by
    intro n hn
    have hnT := hM n (Finset.mem_range.1 hn)
    have hp : 0 ≤ C * θ ^ 3 / P ^ 2 * (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3)⁻¹ := by positivity
    by_cases h3 : (n : ℝ) < 3 * q
    · rw [ite_eq_left h3]
      have a1 : B * n ≤ P := by
        calc B * n ≤ q * (3 * q) := mul_le_mul hqB h3.le (by positivity) hq0.le
          _ ≤ q * (q * q) := by gcongr
          _ = q ^ 3 := by ring
          _ ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
          _ = P := hq8
      have a2 := H2 P hPB n a1 s x hx
      have a3 : D * ((n : ℝ) ^ 3 * L / P ^ 2) ≤ S := by rw [hS]; gcongr
      linarith
    · rw [ite_eq_right h3, zero_add]
      rw [not_lt] at h3
      have hn0 : (0 : ℝ) < n := by linarith
      have b1 : P ≤ ((n / 2 : ℕ) : ℝ) ^ 8 := by
        have b2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
          have : n ≤ 2 * (n / 2) + 1 := by omega
          exact_mod_cast this
        have b3 : q ≤ ((n / 2 : ℕ) : ℝ) := by linarith
        calc P = q ^ 8 := hq8.symm
          _ ≤ _ := by gcongr
      set ν := (n : ℝ) ^ (1 / 4 : ℝ) with hν
      have hν0 : 0 < ν := by positivity
      have hν4 : ν ^ 4 = n := root_four hn0.le
      have b4 : (ν / θ) ^ 4 * T = n := by rw [div_pow, hθ4, hν4]; field_simp
      have b5 : ν / θ ≤ 1 := by
        rw [div_le_one hθ0]
        by_contra hcon
        rw [not_le] at hcon
        have b6 : θ ^ 4 < ν ^ 4 := by gcongr
        have b7 : α ^ 4 * T ≤ T := mul_le_of_le_one_left hT.le (pow_le_one₀ hα0.le hα1)
        linarith
      refine (H1 P hP1 n b1 (ν / θ) (by positivity) b5 b4 s x hx).trans (le_of_eq ?_)
      field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsmall : ∑ n ∈ Finset.range M, (if (n : ℝ) < 3 * q then S else 0) ≤ ε / 2 * (T / P ^ 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have c1 : (((Finset.range M).filter fun n : ℕ => (n : ℝ) < 3 * q).card : ℝ) ≤ 4 * q := by
      have : ((Finset.range M).filter fun n : ℕ => (n : ℝ) < 3 * q) ⊆ Finset.range ⌈3 * q⌉₊ := by
        intro n hn
        rw [Finset.mem_range]
        exact Nat.lt_ceil.2 (Finset.mem_filter.1 hn).2
      have c2 := Finset.card_le_card this
      rw [Finset.card_range] at c2
      have c3 := Nat.ceil_lt_add_one (a := 3 * q) (by positivity)
      have c4 : (((Finset.range M).filter fun n : ℕ => (n : ℝ) < 3 * q).card : ℝ) ≤
          (⌈3 * q⌉₊ : ℝ) := by exact_mod_cast c2
      linarith
    have c5 : 216 * 64 * D ≤ q * ε := by rwa [div_le_iff₀ hε] at hqD
    have c6 : 216 * D * q ^ 4 * L ≤ ε * T := by
      have d1 : 216 * D * q ^ 4 * L * L ≤ ε * P := by
        calc 216 * D * q ^ 4 * L * L ≤ 216 * D * q ^ 4 * (8 * q) * (8 * q) := by gcongr
          _ = (216 * 64 * D) * q ^ 6 := by ring
          _ ≤ (q * ε) * q ^ 6 := by gcongr
          _ = ε * q ^ 7 := by ring
          _ ≤ ε * q ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by norm_num)) hε.le
          _ = ε * P := by rw [hq8]
      have d2 : ε * P ≤ ε * T * L := by rw [mul_assoc]; gcongr
      exact le_of_mul_le_mul_right (d1.trans d2) (by linarith)
    calc _ ≤ 4 * q * S := by gcongr
      _ = (216 * D * q ^ 4 * L) / 2 / P ^ 2 := by rw [hS]; ring
      _ ≤ (ε * T) / 2 / P ^ 2 := by gcongr
      _ = _ := by ring
  have hmain : C * θ ^ 3 / P ^ 2 * ∑ n ∈ Finset.range M, (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3)⁻¹ ≤
      ε / 2 * (T / P ^ 2) := by
    cases M with
    | zero => simp; positivity
    | succ M =>
      have e1 := sum_root M
      have e2 : (M : ℝ) ^ (1 / 4 : ℝ) ≤ α * θ := by
        by_contra hcon
        rw [not_le] at hcon
        have e3 : (α * θ) ^ 4 < ((M : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
        rw [root_four (by positivity), mul_pow, hθ4] at e3
        linarith [hM M (Nat.lt_succ_self M)]
      calc _ ≤ C * θ ^ 3 / P ^ 2 * (4 * (α * θ)) := by gcongr; exact e1.trans (by gcongr)
        _ = 4 * α * C * (θ ^ 4 / P ^ 2) := by ring
        _ ≤ ε / 2 * (T / P ^ 2) := by rw [hθ4]; gcongr
  calc _ ≤ ε / 2 * (T / P ^ 2) + ε / 2 * (T / P ^ 2) := add_le_add hsmall hmain
    _ = _ := by ring

end CriticalFK.P1507
