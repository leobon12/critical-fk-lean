import CriticalFK.P389
import CriticalFK.S19StatementsRecurrence

/-! P1257: from the recurrence (p. 178) to the decay of a whole trunk. Deterministic;
the segment geometry is arbitrary, so neither the boundary colour nor the choice of the
root loop enters. Constants are chosen before the perimeter unit and the sample. -/
noncomputable section
open Set Filter
open scoped Topology
namespace CriticalFK.P1257
open S19

theorem exp_small (K : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → K * Real.exp (-m * N) ≤ 1/4 := by
  have h : Tendsto (fun N : ℕ => K * Real.exp (-m * N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => m * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hm
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K
    simpa [Function.comp_def, neg_mul] using h2
  exact eventually_atTop.mp ((h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).mono
    fun _ h => h.le)

theorem bound_shift (e : Exponents) {scale r : ℝ} (hr : 0 ≤ e.rho) (hs : 0 ≤ scale) (k N n : ℕ)
    (h : (N : ℝ) + r ≤ n) :
    proposedBound e scale k n ≤ proposedBound e scale k N * Real.exp (-e.rho * r) := by
  unfold proposedBound
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs
  nlinarith

theorem floor_shift (a : ℝ) (J N : ℕ) : a * N - 1 - J ≤ ((⌊a * N⌋₊ - J : ℕ) : ℝ) := by
  have h1 := Nat.lt_floor_add_one (a * N)
  have h2 : ((⌊a * N⌋₊ : ℕ) : ℝ) ≤ ((⌊a * N⌋₊ - J : ℕ) : ℝ) + J := by
    exact_mod_cast (show ⌊a * N⌋₊ ≤ ⌊a * N⌋₊ - J + J by omega)
  linarith

theorem floor_upper {a : ℝ} (ha : 0 ≤ a) (J N : ℕ) : ((⌊a * N⌋₊ - J : ℕ) : ℝ) ≤ a * N := by
  have h1 : ((⌊a * N⌋₊ - J : ℕ) : ℝ) ≤ (⌊a * N⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
  exact h1.trans (Nat.floor_le (by positivity))

/-- One recursive term of the recurrence, divided by the proposed bound. -/
theorem term_shift (e : Exponents) {C r m q scale w : ℝ} {k N n : ℕ} (J : ℕ) (hr : 0 ≤ e.rho)
    (hC : 0 ≤ C) (hs : 0 ≤ scale)
    (hn : (N : ℝ) + (r * N - (1+J)) ≤ n) (hw : w ≤ proposedBound e scale k n)
    (hq : m = e.rho * r - q)
    (hsm : C * Real.exp (e.rho * (1+J)) * Real.exp (-m * N) ≤ 1/4) :
    C * Real.exp (q * N) * w ≤ proposedBound e scale k N * (1/4) := by
  have hQ : 0 ≤ proposedBound e scale k N := by unfold proposedBound; positivity
  have h := hw.trans (bound_shift e hr hs k N n hn)
  have hx : Real.exp (q * N) * Real.exp (-e.rho * (r*N - (1+J))) =
      Real.exp (e.rho * (1+J)) * Real.exp (-m * N) := by
    rw [← Real.exp_add, ← Real.exp_add, hq]; congr 1; ring
  calc C * Real.exp (q * N) * w ≤ C * Real.exp (q * N) *
        (proposedBound e scale k N * Real.exp (-e.rho * (r*N - (1+J)))) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hC (Real.exp_pos _).le)
    _ = proposedBound e scale k N *
        (C * Real.exp (e.rho * (1+J)) * Real.exp (-m * N)) := by
      linear_combination (C * proposedBound e scale k N) * hx
    _ ≤ _ := mul_le_mul_of_nonneg_left hsm hQ

/-- The separator costs, divided by the proposed bound. -/
theorem term_cost (e : Exponents) {C scale : ℝ} {k N : ℕ} (hrs : e.rho ≤ e.s) (hC : 0 ≤ C)
    (hs : 0 ≤ scale) (hsm : C * Real.exp (-(e.s-e.rho-(e.b-1)) * N) ≤ 1/4) :
    C * Real.exp ((e.b-1)*N) * (scale * Real.exp (-e.s * (k+N))) ≤
      proposedBound e scale k N * (1/4) := by
  have hQ : 0 ≤ proposedBound e scale k N := by unfold proposedBound; positivity
  have hk : 0 ≤ (e.s - e.rho) * (k:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
  have hx : Real.exp ((e.b-1)*N) * Real.exp (-e.s * (k+N)) ≤
      Real.exp (-e.rho * (k+N)) * Real.exp (-(e.s-e.rho-(e.b-1))*N) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linear_combination hk)
  calc _ = C * scale * (Real.exp ((e.b-1)*N) * Real.exp (-e.s * (k+N))) := by ring
    _ ≤ C * scale * (Real.exp (-e.rho * (k+N)) * Real.exp (-(e.s-e.rho-(e.b-1))*N)) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hC hs)
    _ = proposedBound e scale k N * (C * Real.exp (-(e.s-e.rho-(e.b-1))*N)) := by
      unfold proposedBound; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsm hQ

/-- The incidence costs, from the first clause of the terminal estimate. -/
theorem term_join (e : Exponents) {C scale L : ℝ} {k N : ℕ} (hC : 0 < C) (hs : 0 < scale)
    (h : L * Real.exp ((e.b-1)*N) / proposedBound e scale k N < 1/(4*C)) :
    C * Real.exp ((e.b-1)*N) * L ≤ proposedBound e scale k N * (1/4) := by
  have hQ : 0 < proposedBound e scale k N := by unfold proposedBound; positivity
  rw [div_lt_iff₀ hQ] at h
  calc _ = C * (L * Real.exp ((e.b-1)*N)) := by ring
    _ ≤ C * (1/(4*C) * proposedBound e scale k N) := mul_le_mul_of_nonneg_left h.le hC.le
    _ = _ := by field_simp

/-- The next levels are larger, and they stay below the last level. -/
theorem next_level {a δ l : ℝ} {J k N : ℕ} (ha : 1 ≤ a) (had : a - 1 ≤ δ/8) (hd : 0 ≤ δ)
    (hd1 : δ ≤ 1) (hl : 0 ≤ l) (hg : (J+2 : ℝ) ≤ (a-1) * N) (h : (k + N : ℝ) ≤ (1-δ) * l) :
    N + 1 ≤ ⌊a * N⌋₊ - J ∧ (k + (⌊a * N⌋₊ - J : ℕ) : ℝ) ≤ (1 - δ/2) * l := by
  have hlo := floor_shift a J N
  have hup := floor_upper (a := a) (by linarith) J N
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hdl : 0 ≤ δ * l := mul_nonneg hd hl
  constructor
  · have : (N : ℝ) + 1 ≤ ((⌊a * N⌋₊ - J : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · have h1 : (N:ℝ) ≤ l := by linarith
    have h2 : (a-1) * N ≤ (δ/8) * l := mul_le_mul had h1 hN0 (by linarith)
    linarith

/-- Downward induction on the levels, p. 178: `ω N ≤ Q(N)` at every level from the first one. -/
theorem modulus_bound (e : Exponents) (ξ : ℝ) (he : e.Admissible ξ) (C : ℝ) (hC : 0 < C)
    (J : ℕ) (c₀ D : ℝ) (hc : 0 < c₀) (hD : 0 < D) :
    ∃ M₀ : ℕ, ∃ P₀ > (1:ℝ), ∀ P ≥ P₀, ∀ scale L : ℝ, c₀ * P ^ e.sigma ≤ scale →
      0 ≤ L → L ≤ D * Real.log P → ∀ p k N₁ : ℕ, InPerimeterBand P k p → M₀ ≤ N₁ →
      ∀ ω : ℕ → ℝ, (∀ N, ω N ≤ (1 + timeWidth (F14.segmentBudget p) N) * L) →
        (∀ N, N₁ ≤ N → (k + N : ℝ) ≤ (1 - e.delta) * Real.log P →
          Recurrence e C J scale L k N ω) →
        ∀ N, N₁ ≤ N → (k + N : ℝ) ≤ (1 - e.delta/2) * Real.log P →
          ω N ≤ proposedBound e scale k N := by
  obtain ⟨ht, htr, hrs, hss, _, hd, hdu, ha, hab, hb⟩ := id he
  have hd1 := lt_of_lt_of_le hdu (min_le_left _ _)
  have hbd := lt_of_lt_of_le hb (min_le_left _ _)
  have hbs := lt_of_lt_of_le hb ((min_le_right _ _).trans (min_le_right _ _))
  have hr : 0 < e.rho := by linarith
  obtain ⟨P₁, hP₁, hterm⟩ := P389.U10_10_terminal_of e ξ he c₀ D hc hD (min 1 (1/(4*C)))
    (by positivity)
  obtain ⟨M₁, h₁⟩ := exp_small (C * Real.exp (e.rho * (1+J)))
    (m := e.rho * (e.a-1)) (mul_pos hr (by linarith))
  obtain ⟨M₂, h₂⟩ := exp_small (C * Real.exp (e.rho * (1+J)))
    (m := (e.rho - e.tau) * (e.b-1)) (mul_pos (by linarith) (by linarith))
  obtain ⟨M₃, h₃⟩ := exp_small C (m := e.s - e.rho - (e.b-1)) (by linarith)
  obtain ⟨M₄, h₄⟩ := exists_nat_ge ((J+2) / (e.a-1))
  refine ⟨max (max M₁ M₂) (max M₃ M₄), P₁, hP₁, ?_⟩
  intro P hP scale L hs hL hLD p k N₁ hp hN₁ ω htriv hrec N hN hkN
  have hP1 : 1 < P := lt_of_lt_of_le hP₁ hP
  have hlog : 0 < Real.log P := Real.log_pos hP1
  have hscale : 0 < scale := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)) hs
  induction hm : ⌊Real.log P⌋₊ - N using Nat.strong_induction_on generalizing N with
  | _ m ih =>
    have hQ : 0 < proposedBound e scale k N := by unfold proposedBound; positivity
    obtain ⟨hi, hlast⟩ := hterm P hP scale L hs hL hLD p k N hp hkN
    rcases le_or_gt ((1 - e.delta) * Real.log P) (k + N : ℝ) with h1 | hlow
    · have h := (hlast h1).trans_le (min_le_left _ _)
      rw [div_lt_one hQ] at h
      exact (htriv N).trans h.le
    have hM : max (max M₁ M₂) (max M₃ M₄) ≤ N := hN₁.trans hN
    simp only [max_le_iff] at hM
    obtain ⟨⟨hM₁, hM₂⟩, hM₃, hM₄⟩ := hM
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have hga : (J+2 : ℝ) ≤ (e.a-1) * N := by
      have h : ((J+2) / (e.a-1) : ℝ) ≤ N := h₄.trans (by exact_mod_cast hM₄)
      rwa [div_le_iff₀ (by linarith), mul_comm] at h
    have hgb : (J+2 : ℝ) ≤ (e.b-1) * N :=
      hga.trans (mul_le_mul_of_nonneg_right (by linarith) hN0)
    have next : ∀ n : ℕ, N + 1 ≤ n → (k + n : ℝ) ≤ (1 - e.delta/2) * Real.log P →
        ω n ≤ proposedBound e scale k n := by
      intro n h1 h2
      have hfl : n ≤ ⌊Real.log P⌋₊ := by
        apply Nat.le_floor
        have h3 : 0 ≤ e.delta * Real.log P := (mul_pos hd hlog).le
        have h4 : (0:ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      exact ih _ (by omega) n (by omega) h2 rfl
    obtain ⟨a1, a2⟩ := next_level (J := J) (by linarith) (by linarith) hd.le (by linarith)
      hlog.le hga hlow.le
    obtain ⟨b1, b2⟩ := next_level (J := J) (by linarith) (by linarith) hd.le (by linarith)
      hlog.le hgb hlow.le
    have t1 := term_shift e (r := e.a-1) (q := 0) J hr.le hC.le hscale.le
      (by linarith [floor_shift e.a J N]) (next _ a1 a2) (sub_zero _).symm (h₁ N hM₁)
    have t2 := term_shift e (r := e.b-1) (q := e.tau * (e.b-1)) J hr.le hC.le hscale.le
      (by linarith [floor_shift e.b J N]) (next _ b1 b2) (by ring) (h₂ N hM₂)
    have t3 := term_cost e (k := k) hrs.le hC.le hscale.le (h₃ N hM₃)
    have t4 := term_join e hC hscale (hi.trans_le (min_le_right _ _))
    rw [zero_mul, Real.exp_zero, mul_one] at t1
    have hR := hrec N hN hlow.le
    unfold Recurrence at hR
    rw [mul_add] at hR
    linarith

#print axioms modulus_bound
end CriticalFK.P1257
