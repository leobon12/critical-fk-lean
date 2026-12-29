import CriticalFK.P412Forest
import CriticalFK.S21StatementsScales

/-! P412, third part: L11.2 (finite entropy) and E11.4 (its uniform form).
No hypotheses are used. -/
noncomputable section
open scoped BigOperators Topology Classical
open Filter CriticalFK.S21
namespace CriticalFK.P412

/-- The number of boxes at the terminal levels, summed over the labels. -/
theorem sum_terminal_le {n J D : ℕ} (depth : Fin n → ℕ) (hJ : ∀ e, depth e ≤ J)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) (m : ℕ → ℕ) :
    ∑ e, m (depth e) ≤ D * ∑ j ∈ Finset.range (J + 1), m j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (J + 1))
    (g := depth) (fun e _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hJ e))), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => m j)
    (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hD j)

/-- Labels in boxes: `∏ m_{depth e} ≤ (1+S/n)^n e^{Dn}` if `∑ m_{depth e} ≤ D S`. -/
theorem prod_le {n D S : ℕ} (hn : 0 < n) (hS : 0 < S) (a : Fin n → ℕ)
    (ha : ∑ e, a e ≤ D * S) :
    ((∏ e, a e : ℕ) : ℝ) ≤ (1 + (S : ℝ) / n) ^ n * Real.exp (D * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hq : (0 : ℝ) < S / n := by positivity
  have one : ∀ e, (a e : ℝ) ≤ (1 + (S : ℝ) / n) * Real.exp (a e * (n / S)) := fun e => by
    have h1 : (a e : ℝ) * (n / S) ≤ Real.exp (a e * (n / S)) := by
      linarith [Real.add_one_le_exp ((a e : ℝ) * (n / S))]
    calc (a e : ℝ) = S / n * (a e * (n / S)) := by field_simp
      _ ≤ S / n * Real.exp (a e * (n / S)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  push_cast
  calc ∏ e, (a e : ℝ) ≤ ∏ e, (1 + (S : ℝ) / n) * Real.exp (a e * (n / S)) := by
        gcongr with e
        exact one e
    _ = (1 + (S : ℝ) / n) ^ n * Real.exp (∑ e, a e * (n / S)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.exp_sum]
    _ ≤ _ := by
        have h2 : (∑ e, (a e : ℝ)) ≤ D * S := by exact_mod_cast ha
        gcongr
        rw [← Finset.sum_mul]
        calc _ ≤ (D * S : ℝ) * (n / S) := by gcongr
          _ = _ := by field_simp

/-- The codes with a prescribed list of occupied levels. -/
theorem fibre_card {R J n A B D S : ℕ} (hn : 0 < n) (hS : 0 < S) (depth : Fin n → ℕ)
    (hJ : ∀ e, depth e ≤ J)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D)
    (l : List (Finset ℕ)) (hl : size l = S) :
    ((Finset.univ.filter fun c : AddressCode R J n A B => levels depth c = l).card : ℝ) ≤
      (1 + (S : ℝ) / n) ^ n * Real.exp (D * n) * ((A : ℝ) ^ n * (B : ℝ) ^ n) := by
  rcases Finset.eq_empty_or_nonempty
    (Finset.univ.filter fun c : AddressCode R J n A B => levels depth c = l) with h0 | ⟨c₀, h0⟩
  · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have h0 : levels depth c₀ = l := (Finset.mem_filter.1 h0).2
  have hbox : ∀ c : AddressCode R J n A B, levels depth c = l →
      ∀ j ≤ J, c.boxes depth j = c₀.boxes depth j := fun c hc j hj => by
    have := List.map_inj_left.1 (hc.trans h0.symm) j (by simp; omega)
    exact this
  have hcard : (Finset.univ.filter fun c : AddressCode R J n A B => levels depth c = l).card ≤
      (Fintype.piFinset (fun e => c₀.boxes depth (depth e)) ×ˢ
        ((Finset.univ : Finset (Fin n → Fin A)) ×ˢ
          (Finset.univ : Finset (Fin n → Fin B)))).card := by
    refine Finset.card_le_card_of_injOn
      (fun c => ((fun e => (c.terminal e).val), c.tag, c.offset)) ?_ ?_
    · intro c hc
      have hc : levels depth c = l := (Finset.mem_filter.1 hc).2
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun e => ?_, by simp⟩)
      rw [← hbox c hc _ (hJ e)]
      exact terminal_mem depth c e
    · rintro ⟨t, a, b⟩ - ⟨t', a', b'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl, rfl⟩ := h
      congr
      funext e
      exact Fin.ext (congrFun h1 e)
  have hsum : ∑ e, (c₀.boxes depth (depth e)).card ≤ D * S := by
    refine (sum_terminal_le depth hJ hD fun j => (c₀.boxes depth j).card).trans_eq ?_
    rw [← hl, ← h0, size_levels, AddressCode.total]
  have hp := prod_le hn hS _ hsum
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Finset.card_univ,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hcard
  calc _ ≤ (((∏ e, (c₀.boxes depth (depth e)).card) * (A ^ n * B ^ n) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ _ := by
        rw [Nat.cast_mul]; push_cast at hp ⊢
        gcongr

/-- Finite counting bound before taking logarithms. -/
theorem codeCount_le {R J n A B D S : ℕ} (hR : 0 < R) (hn : 0 < n) (hS : 0 < S)
    (depth : Fin n → ℕ) (hJ : ∀ e, depth e ≤ J)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) :
    (codeCount R J n A B depth S : ℝ) ≤ 4 * ((R : ℝ) * Real.exp 1) ^ S *
      ((1 + (S : ℝ) / n) ^ n * Real.exp (D * n) * ((A : ℝ) ^ n * (B : ℝ) ^ n)) := by
  set T := (forests R (J + 1) (Finset.range 2)).filter fun l => size l = S with hT
  set M := (1 + (S : ℝ) / n) ^ n * Real.exp (D * n) * ((A : ℝ) ^ n * (B : ℝ) ^ n) with hM
  have hM0 : 0 ≤ M := by positivity
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : AddressCode R J n A B =>
      c.Valid depth ∧ c.total depth = S), levels depth c ∈ T := fun c hc => by
    have hc := (Finset.mem_filter.1 hc).2
    exact Finset.mem_filter.2 ⟨levels_mem hR depth c hc.1, (size_levels depth c).trans hc.2⟩
  have h1 : (codeCount R J n A B depth S : ℝ) ≤ T.card * M := by
    rw [codeCount, Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_
    refine le_trans ?_ (fibre_card (R := R) (A := A) (B := B) hn hS depth hJ hD l
      (Finset.mem_filter.1 hl).2)
    exact_mod_cast Finset.card_le_card fun c hc =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩
  exact h1.trans (mul_le_mul_of_nonneg_right (forest_count hR _ _) hM0)

theorem total_pos {R J n A B : ℕ} (hn : 0 < n) (depth : Fin n → ℕ)
    (c : AddressCode R J n A B) : 0 < c.total depth := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (c.boxes depth j).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos J)))
  exact Finset.card_pos.2 (Finset.Nonempty.image ⟨⟨0, hn⟩, by simp⟩ _)

/-- The entropy bound with the constant `3`. -/
theorem entropy {R J n A B D : ℕ} (hR : 2 ≤ R) (hA : 0 < A) (hB : 0 < B) (hD0 : 0 < D)
    (depth : Fin n → ℕ) (hJ : ∀ e, depth e ≤ J)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) (S : ℕ) :
    (codeCount R J n A B depth S : ℝ) ≤
      Real.exp (Real.log R * S + 3 * S + entropyRemainder 3 D n A B S) := by
  have hlR : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : codeCount R J 0 A B depth S ≤ 1 := by
      rw [codeCount]
      refine (Finset.card_le_univ _).trans (Fintype.card_le_one_iff.2 ?_)
      rintro ⟨t, a, b⟩ ⟨t', a', b'⟩
      congr <;> exact Subsingleton.elim _ _
    calc (codeCount R J 0 A B depth S : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := Real.one_le_exp (by
          simp only [entropyRemainder, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          positivity)
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have h0 : codeCount R J n A B depth 0 = 0 := by
      rw [codeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun c _ h => (total_pos hn depth c).ne' h.2
    rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hq : (0 : ℝ) < 1 + (S : ℝ) / n := by positivity
  have hlog : 0 ≤ Real.log (1 + (S : ℝ) / n) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (S : ℝ) / n by positivity])
  refine (codeCount_le (by omega) hn hS depth hJ hD).trans ?_
  have pw : ∀ {x : ℝ} (k : ℕ), 0 < x → x ^ k = Real.exp (k * Real.log x) := fun k hx => by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [pw S (by positivity : (0 : ℝ) < R * Real.exp 1),
    Real.log_mul hR0.ne' (Real.exp_pos 1).ne', Real.log_exp, pw n hq, pw n hA0, pw n hB0]
  calc _ ≤ Real.exp 2 * Real.exp (S * (Real.log R + 1)) *
        (Real.exp (n * Real.log (1 + (S : ℝ) / n)) * Real.exp (D * n) *
          (Real.exp (n * Real.log A) * Real.exp (n * Real.log B))) := by gcongr
    _ = Real.exp (2 + S * (Real.log R + 1) + (n * Real.log (1 + (S : ℝ) / n) + D * n +
          (n * Real.log A + n * Real.log B))) := by simp only [Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [entropyRemainder]
        have e1 : (n : ℝ) * Real.log (1 + (S : ℝ) / n) ≤
            3 * D * n * Real.log (1 + (S : ℝ) / n) := by
          refine mul_le_mul_of_nonneg_right ?_ hlog
          nlinarith
        have e2 : (0 : ℝ) ≤ D * n := by positivity
        nlinarith

/-- L11.2, finite form, without hypotheses. -/
theorem FiniteCodeEntropy_of : CriticalFK.S21.FiniteCodeEntropy :=
  ⟨3, by norm_num, fun _ _ _ _ _ _ hR hA hB hD0 depth hJ hD S =>
    entropy hR hA hB hD0 depth hJ hD S⟩

/-! ### The uniform form -/

/-- `n log(1+S/n) ≤ 4 H √(n/N)` for `H = N + S log R`, uniformly in `S`. -/
theorem small_order {R : ℕ} (hR : 2 ≤ R) (n S : ℕ) {N : ℝ} (hN : 0 < N) :
    (n : ℝ) * Real.log (1 + (S : ℝ) / n) ≤
      4 * √((n : ℝ) / N) * (N + Real.log R * S) := by
  have hl2 : (1 / 2 : ℝ) ≤ Real.log R := by
    have h1 : Real.log 2 ≤ Real.log R :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hR)
    linarith [Real.log_two_gt_d9]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  set H := N + Real.log R * S with hH
  have hSH : (S : ℝ) ≤ 2 * H := by nlinarith
  have hNH : N ≤ H := by nlinarith
  have hH0 : 0 < H := hN.trans_le hNH
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ (S : ℝ) / n := by positivity
  have hlog : Real.log (1 + (S : ℝ) / n) ≤ 2 * √((S : ℝ) / n) := by
    have h1 : 1 + (S : ℝ) / n ≤ (1 + √((S : ℝ) / n)) ^ 2 := by
      nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg ((S : ℝ) / n)]
    calc _ ≤ Real.log ((1 + √((S : ℝ) / n)) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (1 + √((S : ℝ) / n)) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by
          have := Real.log_le_sub_one_of_pos
            (by positivity : (0 : ℝ) < 1 + √((S : ℝ) / n))
          linarith
  have hroot : (n : ℝ) * √((S : ℝ) / n) ≤ 2 * √((n : ℝ) / N) * H := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (by positivity)]
    calc (n : ℝ) ^ 2 * (S / n) = n * S := by field_simp
      _ ≤ n * (2 * H) := by gcongr
      _ ≤ n * (2 * H) * (2 * (H / N)) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          have : 1 ≤ H / N := (one_le_div hN).2 hNH
          linarith
      _ = _ := by field_simp
  calc _ ≤ (n : ℝ) * (2 * √((S : ℝ) / n)) := by gcongr
    _ ≤ _ := by linarith

/-- E11.4, without hypotheses. -/
theorem E11_4_of : CriticalFK.S21.E11_4 := by
  refine ⟨3, by norm_num, fun R A B D hR hA hB hD0 N n J hN hnN => ?_⟩
  have hK : 0 ≤ Real.log A + Real.log B + 3 * D := by
    have := Real.log_natCast_nonneg A
    have := Real.log_natCast_nonneg B
    positivity
  set K := Real.log A + Real.log B + 3 * (D : ℝ) with hKdef
  have habs : Tendsto (fun k => |(n k : ℝ) / N k|) atTop (𝓝 0) := by simpa using hnN.abs
  refine ⟨fun k => 12 * D * √|(n k : ℝ) / N k| + K * |(n k : ℝ) / N k|,
    ⟨fun k => by positivity, ?_⟩, ?_⟩
  · have h1 := (Real.continuous_sqrt.tendsto 0).comp habs
    simpa using (h1.const_mul (12 * (D : ℝ))).add (habs.const_mul K)
  filter_upwards [hN.eventually_gt_atTop 0] with k hk depth hJ hD S
  refine (entropy hR hA hB hD0 depth hJ hD S).trans (Real.exp_le_exp.2 ?_)
  have hpos : (0 : ℝ) ≤ (n k : ℝ) / N k := by positivity
  rw [abs_of_nonneg hpos, entropyRemainder]
  have h1 := small_order hR (n k) S hk
  have h2 : (n k : ℝ) * K ≤ K * ((n k : ℝ) / N k) * (N k + Real.log R * S) := by
    have h3 : 0 ≤ Real.log R * S :=
      mul_nonneg (Real.log_natCast_nonneg R) (Nat.cast_nonneg S)
    calc (n k : ℝ) * K = K * ((n k : ℝ) / N k) * N k := by field_simp
      _ ≤ _ := by gcongr; linarith
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * D)
  linarith

/-- L11.2 with both parts, without hypotheses. -/
theorem L11_2_of : CriticalFK.S21.L11_2 := ⟨FiniteCodeEntropy_of, E11_4_of⟩

end CriticalFK.P412
