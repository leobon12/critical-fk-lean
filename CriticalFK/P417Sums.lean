import CriticalFK.S22StatementsForcing

/-! P417: E11.18, U11.5e and the bin summation; no hypotheses. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P417

theorem ShellBinSummation_of : CriticalFK.S22.ShellBinSummation := by
  intro θ β C hθ hβ _
  have hpow : ∀ (k : ℕ) (a : ℝ), ((2:ℝ)^k)^a = ((2:ℝ)^a)^k := fun k a => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hterm : ∀ k : ℕ, ((2:ℝ)^k)^(-β) * (1+C*((2:ℝ)^k)^θ) =
      ((2:ℝ)^(-β))^k + C*((2:ℝ)^(θ-β))^k := fun k => by
    have h : ((2:ℝ)^k)^(θ-β) = ((2:ℝ)^k)^(-β) * ((2:ℝ)^k)^θ := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [← hpow, ← hpow, h]; ring
  have h1 := hasSum_geometric_of_lt_one (r := (2:ℝ)^(-β)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h2 := hasSum_geometric_of_lt_one (r := (2:ℝ)^(θ-β)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h := h1.add (h2.mul_left C)
  simp_rw [hterm]
  exact ⟨h.summable, h.tsum_eq⟩

lemma log_one_add_le {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ 2 * √y := by
  have hs := Real.sqrt_nonneg y
  have h1 : Real.log (1 + y) ≤ Real.log ((1 + √y) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith [Real.sq_sqrt hy])
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + √y by linarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

theorem U11_5e_of : CriticalFK.S22.U11_5e := by
  refine ⟨fun k box F _ => (Finset.prod_univ_sum box F).symm, ?_⟩
  intro C N m hC hNm _ hlim
  refine ⟨fun n => 2 * √(C * (m n / N n)), fun n => by positivity, ?_, ?_⟩
  · have h := ((hlim.const_mul C).sqrt).const_mul 2
    simpa using h
  · intro n V hV
    obtain ⟨hN, hm⟩ := hNm n
    rcases hm.eq_or_lt with h0 | hm
    · simp [← h0]
    have hy : 0 ≤ C * V / m n := by positivity
    have h1 := mul_le_mul_of_nonneg_left (log_one_add_le hy) hm.le
    have h2 : m n * √(C * V / m n) = √(C * (m n / N n)) * √(N n * V) := by
      rw [← Real.sqrt_mul (by positivity)]
      nth_rewrite 1 [← Real.sqrt_sq hm.le]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have h3 : √(N n * V) ≤ N n + V := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_nonneg hN.le hV, sq_nonneg (N n), sq_nonneg V]
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (C * (m n / N n)))
    show _ ≤ 2 * √(C * (m n / N n)) * (N n + V)
    linarith

/-- The supremum is at most one plus the sum of the active factors. -/
lemma majorant_le {R : ℝ} (hR : 1 < R) (θ : ℝ) (J : Finset ℕ) (U : ℕ → Finset ℤ)
    (i : ℕ) (q : ℤ) : S22.positionMajorant R θ J U i q ≤
      1 + ∑ j ∈ J.filter (i < ·), if q ∈ U j then R ^ (θ * (j - i : ℕ)) else 0 := by
  have hR0 : 0 < R := by linarith
  have hnn : ∀ j ∈ J.filter (i < ·),
      0 ≤ (if q ∈ U j then R ^ (θ * (j - i : ℕ)) else 0 : ℝ) := fun j _ => by
    split_ifs <;> positivity
  have hs := Finset.sum_nonneg hnn
  refine csSup_le ⟨1, Or.inl rfl⟩ ?_
  rintro b (rfl | ⟨j, hj, rfl⟩)
  · linarith
  · dsimp only
    split_ifs with h
    · have := Finset.single_le_sum hnn (Finset.mem_filter.2 ⟨hj, h.1⟩)
      rw [ite_eq_left h.2] at this
      linarith
    · linarith

theorem E11_18_of : CriticalFK.S22.E11_18 := by
  intro R θ C r J U m i box hR hθ _ hC hr hbox hU
  have hR0 : 0 < R := by linarith
  have hb : (0:ℝ) < box.card := hr.trans_le hbox
  unfold S22.positionAverage
  rw [div_le_iff₀ hb]
  have h1 : ∑ q ∈ box, S22.positionMajorant R θ J U i q ≤
      box.card + ∑ j ∈ J.filter (i < ·), ((U j).card : ℝ) * R ^ (θ * (j - i : ℕ)) := by
    refine (Finset.sum_le_sum fun q _ => majorant_le hR θ J U i q).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    gcongr with j hj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact fun q hq => (Finset.mem_filter.1 hq).2
  refine h1.trans ?_
  rw [add_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨hjJ, hij⟩ := Finset.mem_filter.1 hj
  calc ((U j).card : ℝ) * R ^ (θ * (j - i : ℕ))
      ≤ (C*r*R^(-(j-i : ℕ):ℝ)*m j) * R ^ (θ * (j - i : ℕ)) := by
        gcongr; exact hU j hjJ hij
    _ = (C * (R^(-(1-θ)*(j-i : ℕ)) * m j)) * r := by
        have : R^(-(1-θ)*(j-i : ℕ)) = R^(-(j-i : ℕ):ℝ) * R ^ (θ * (j - i : ℕ)) := by
          rw [← Real.rpow_add hR0]; congr 1; ring
        rw [this]; ring
    _ ≤ _ := by gcongr

end CriticalFK.P417
