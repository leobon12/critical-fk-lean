import CriticalFK.S19StatementsAssembly

/-! P1258: the recurrence of p. 178 solved by downward induction, for one disk.
The threshold `M₀` depends neither on the band `k` nor on the size, so Gap5 can use it as well. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1258
open S19

theorem proposed_pos (e : Exponents) {scale : ℝ} (h : 0 < scale) (k N : ℕ) :
    0 < proposedBound e scale k N := mul_pos h (Real.exp_pos _)

/-- An exponential with a positive rate absorbs every constant. -/
theorem exists_small {r : ℝ} (hr : 0 < r) (C ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → C * Real.exp (-(r * N)) ≤ ε := by
  have h1 : Tendsto (fun N : ℕ => r * (N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  rw [mul_zero] at h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hε))
  exact ⟨M, fun N hN => (hM N hN).le⟩

/-- Index after one recursive step: strictly larger, and larger by almost `(a-1)N`. -/
theorem index_step {a : ℝ} (ha : 1 < a) (J : ℕ) : ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    N < ⌊a * N⌋₊ - J ∧ (a - 1) * N - (J + 1) ≤ ((⌊a * N⌋₊ - J : ℕ) : ℝ) - N ∧
    ((⌊a * N⌋₊ - J : ℕ) : ℝ) ≤ a * N := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((J + 2) / (a - 1))
  refine ⟨M, fun N hN => ?_⟩
  have h0 : (0:ℝ) < a - 1 := by linarith
  have h1 : (J:ℝ) + 2 ≤ (a - 1) * N := by
    have h2 : ((J:ℝ) + 2) / (a - 1) ≤ N := hM.trans (by exact_mod_cast hN)
    rw [div_le_iff₀ h0] at h2; linarith
  have hf := Nat.lt_floor_add_one (a * (N:ℝ))
  have hg : ((⌊a * (N:ℝ)⌋₊ : ℕ) : ℝ) ≤ a * N := Nat.floor_le (by positivity)
  have h3 : N + J < ⌊a * (N:ℝ)⌋₊ := by
    have : ((N + J : ℕ) : ℝ) < ((⌊a * (N:ℝ)⌋₊ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h4 : ((⌊a * (N:ℝ)⌋₊ - J : ℕ) : ℝ) = ((⌊a * (N:ℝ)⌋₊ : ℕ) : ℝ) - J :=
    Nat.cast_sub (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · rw [h4]; linarith
  · rw [h4]; have : (0:ℝ) ≤ J := Nat.cast_nonneg J
    linarith

/-- One recursive term against the proposed bound. -/
theorem recursive_term (e : Exponents) {scale C β r x : ℝ} (hs : 0 < scale) (hC : 0 < C)
    (hr : 0 ≤ e.rho) (k N N' : ℕ) (hN : r * N - x ≤ (N' : ℝ) - N)
    (h : C * Real.exp (e.rho * x) * Real.exp (-((e.rho * r - β) * N)) ≤ 1/4) :
    C * Real.exp (β * N) * proposedBound e scale k N' ≤ 1/4 * proposedBound e scale k N := by
  have hQ := proposed_pos e hs k N
  have q : proposedBound e scale k N' =
      Real.exp (-e.rho * ((N':ℝ) - N)) * proposedBound e scale k N := by
    unfold proposedBound
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  rw [q, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h) hQ.le
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
  have := mul_le_mul_of_nonneg_left hN hr
  linear_combination this

/-- The cost of the circuits against the proposed bound. -/
theorem circuit_term (e : Exponents) {scale C : ℝ} (hs : 0 < scale) (hC : 0 < C)
    (hr : 0 ≤ e.s - e.rho) (k N : ℕ)
    (h : C * Real.exp (-((e.s - e.rho - (e.b - 1)) * N)) ≤ 1/4) :
    C * Real.exp ((e.b - 1) * N) * (scale * Real.exp (-e.s * (k + N))) ≤
      1/4 * proposedBound e scale k N := by
  have hQ := proposed_pos e hs k N
  have q : C * Real.exp ((e.b - 1) * N) * (scale * Real.exp (-e.s * (k + N))) =
      (C * Real.exp ((e.b - 1) * N + (-(e.s - e.rho) * (k + N)))) * proposedBound e scale k N := by
    unfold proposedBound
    rw [Real.exp_add, show -e.s * ((k:ℝ) + N) = -(e.s - e.rho) * (k + N) + -e.rho * (k + N) by ring,
      Real.exp_add]
    ring
  rw [q]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h) hQ.le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
  have := mul_nonneg hr (Nat.cast_nonneg (α := ℝ) k)
  linear_combination this

/-- A recursive index stays below the upper end of the terminal range. -/
theorem range_step {b d l k N N' : ℝ} (hb : b - 1 ≤ d / 8) (hd : 0 < d) (_ : d < 1/4)
    (hl : 0 < l) (hN : 0 ≤ N) (hk : 0 ≤ k) (h : k + N ≤ (1 - d) * l) (hN' : N' ≤ b * N) :
    k + N' ≤ (1 - d / 2) * l := by
  have h1 : N ≤ l := by
    have := mul_pos hd hl
    linarith
  have h2 : (b - 1) * N ≤ d / 8 * l := mul_le_mul hb h1 hN (by linarith)
  have := mul_pos hd hl
  linarith

/-- The arithmetic of p. 178. `omega` is any sequence with the recurrence below the terminal range
and with the trivial chronological bound everywhere. -/
theorem descent (hT : U10_10_terminal) {e : Exponents} {ξ : ℝ} (he : e.Admissible ξ)
    {C c D : ℝ} (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (J : ℕ) :
    ∃ M₀ : ℕ, ∃ P₀ > 1, ∀ P ≥ P₀, ∀ scale L : ℝ, c * P ^ e.sigma ≤ scale → 0 ≤ L →
      L ≤ D * Real.log P → ∀ p k : ℕ, InPerimeterBand P k p → ∀ omega : ℕ → ℝ, ∀ M ≥ M₀,
      (∀ N, M ≤ N → (k + N : ℝ) ≤ (1 - e.delta) * Real.log P →
        Recurrence e C J scale L k N omega) →
      (∀ N, omega N ≤ 2 * ((1 + timeWidth (F14.segmentBudget p) N) * L)) →
      ∀ N, M ≤ N → (k + N : ℝ) ≤ (1 - e.delta / 2) * Real.log P →
        omega N ≤ proposedBound e scale k N := by
  obtain ⟨ht, htr, hrs, -, -, hd, hd4, ha, hab, hb⟩ := id he
  have hb1 := hb.trans_le (min_le_left _ _)
  have hb3 := hb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdq := hd4.trans_le (min_le_left _ _)
  have hr0 : 0 < e.rho := by linarith
  have hbb : 0 < e.b - 1 := by linarith
  obtain ⟨M1, h1⟩ := index_step ha J
  obtain ⟨M2, h2⟩ := index_step (ha.trans hab) J
  obtain ⟨M3, h3⟩ := exists_small (r := e.rho * (e.a - 1) - 0)
    (by simpa using mul_pos hr0 (sub_pos.2 ha)) (C * Real.exp (e.rho * (J + 1))) (1/4) (by norm_num)
  obtain ⟨M4, h4⟩ := exists_small (r := e.rho * (e.b - 1) - e.tau * (e.b - 1))
    (by rw [← sub_mul]; exact mul_pos (sub_pos.2 htr) hbb)
    (C * Real.exp (e.rho * (J + 1))) (1/4) (by norm_num)
  obtain ⟨M5, h5⟩ := exists_small (r := e.s - e.rho - (e.b - 1)) (by linarith) C (1/4) (by norm_num)
  obtain ⟨P₀, hP₀, hter⟩ := hT e ξ he c D hc hD (min (1/2) (1 / (4 * C))) (by positivity)
  refine ⟨max M1 (max M2 (max M3 (max M4 M5))), P₀, hP₀, ?_⟩
  intro P hP scale L hsc hL0 hL p k hband omega M hM hrec htriv
  have hP1 : 1 < P := hP₀.trans_le hP
  have hlog : 0 < Real.log P := Real.log_pos hP1
  have hscale : 0 < scale := (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)).trans_le hsc
  have main : ∀ m N : ℕ, M ≤ N →
      (k + N : ℝ) ≤ (1 - e.delta / 2) * Real.log P →
      (1 - e.delta / 2) * Real.log P < (N + m : ℕ) → omega N ≤ proposedBound e scale k N := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro N hN hup hm
    have hQ := proposed_pos e hscale k N
    obtain ⟨t1, t2⟩ := hter P hP scale L hsc hL0 hL p k N hband hup
    by_cases hlow : (1 - e.delta) * Real.log P ≤ (k + N : ℝ)
    · have t3 := (t2 hlow).trans_le (min_le_left _ _)
      rw [div_lt_iff₀ hQ] at t3
      linarith only [htriv N, t3]
    · push Not at hlow
      have n1 := h1 N (by omega)
      have n2 := h2 N (by omega)
      have step : ∀ N' : ℕ, N < N' → (N' : ℝ) ≤ e.b * N → omega N' ≤ proposedBound e scale k N' := by
        intro N' hlt hle
        have hr := range_step hb1.le hd hdq hlog (Nat.cast_nonneg N) (Nat.cast_nonneg k) hlow.le hle
        have hm' : N' < N + m := by
          have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
          have : (N':ℝ) < (N + m : ℕ) := by linarith only [hr, hm, h0]
          exact_mod_cast this
        refine ih (N + m - N') (by omega) N' (by omega) hr ?_
        rwa [show N' + (N + m - N') = N + m by omega]
      have s1 := step _ n1.1 (n1.2.2.trans (mul_le_mul_of_nonneg_right hab.le (Nat.cast_nonneg N)))
      have s2 := step _ n2.1 n2.2.2
      have hR := hrec N hN hlow.le
      unfold Recurrence at hR
      have c1 := recursive_term e hscale hC hr0.le k N _ n1.2.1 (h3 N (by omega))
      have c2 := recursive_term e hscale hC hr0.le k N _ n2.2.1 (h4 N (by omega))
      have c3 := circuit_term e hscale hC (sub_nonneg.2 hrs.le) k N (h5 N (by omega))
      rw [zero_mul, Real.exp_zero, mul_one] at c1
      have c4 : C * Real.exp ((e.b - 1) * N) * L ≤ 1/4 * proposedBound e scale k N := by
        have t3 := (t1.trans_le (min_le_right _ _)).le
        rw [div_le_iff₀ hQ] at t3
        have t4 := mul_le_mul_of_nonneg_left t3 hC.le
        have q : C * (1 / (4 * C) * proposedBound e scale k N) = 1/4 * proposedBound e scale k N := by
          field_simp
        rw [q] at t4
        exact le_trans (le_of_eq (by ring)) t4
      have d1 := (mul_le_mul_of_nonneg_left s1 hC.le).trans c1
      have d2 := (mul_le_mul_of_nonneg_left s2
        (mul_pos hC (Real.exp_pos (e.tau * (e.b - 1) * N))).le).trans c2
      rw [mul_add] at hR
      linarith only [hR, d1, d2, c3, c4]
  intro N hN hup
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 - e.delta / 2) * Real.log P)
  exact main m N hN hup (hm.trans_le (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) N]))

end CriticalFK.P1258
#print axioms CriticalFK.P1258.descent
