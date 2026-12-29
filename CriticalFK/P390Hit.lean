import CriticalFK.P390Upper

/-! P390: the probability that the killed, upper-stopped chain has ended by
time `n`, and its lower bound by a bounded subsolution. This replaces the
change of measure, the overshoot and the variance estimates of p.175. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

/-- Probability of the cemetery at time `n`. -/
def hit (T : ℕ → ℕ → ℝ≥0∞) (n p : ℕ) : ℝ≥0∞ :=
  pathSum T n (fun l => if l.getLastD 0 = 0 then 1 else 0) p

theorem pathSum_last (T : ℕ → ℕ → ℝ≥0∞) (g : ℕ → ℝ≥0∞) (n p : ℕ) :
    pathSum T (n + 1) (fun l => g (l.getLastD 0)) p =
      ∑' q, T p q * pathSum T n (fun l => g (l.getLastD 0)) q := by
  rw [pathSum]
  exact tsum_congr fun q => by
    congr 1
    exact pathSum_congr T n fun l => by simp

theorem hit_succ (T : ℕ → ℕ → ℝ≥0∞) (n p : ℕ) :
    hit T (n + 1) p = ∑' q, T p q * hit T n q :=
  pathSum_last T (fun q => if q = 0 then 1 else 0) n p

theorem hit_dead {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ q, T 0 q = if q = 0 then 1 else 0) (n : ℕ) :
    hit T n 0 = 1 := by
  rw [hit, pathSum_cemetery hT, List.replicate_succ']
  simp

theorem hit_le_spine {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ p, ∑' q, T p q = 1) {n L : ℕ} (h : n ≤ L)
    (p : ℕ) : hit T n p ≤ spineLaw T p {x | ∃ j ≤ L, x j = 0} := by
  have hm : MeasurableSet {x : ℕ → ℕ | x n = 0} :=
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  rw [hit, ← lintegral_spine hT p n]
  calc _ = ∫⁻ x, ({x : ℕ → ℕ | x n = 0}).indicator 1 x ∂ spineLaw T p := by
        refine lintegral_congr fun x => ?_
        simp only [pre_last]
        by_cases hx : x n = 0 <;> simp [hx]
    _ = spineLaw T p {x : ℕ → ℕ | x n = 0} := lintegral_indicator_one hm
    _ ≤ spineLaw T p {x : ℕ → ℕ | ∃ j ≤ L, x j = 0} :=
        measure_mono fun x (hx : x n = 0) => show ∃ j ≤ L, x j = 0 from ⟨n, h, hx⟩

/-- `∑ a g ≤ ∑ Q ofReal g`. -/
theorem ofReal_row_le {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) (p : ℕ) (g : ℕ+ → ℝ)
    (hs : Summable fun q : ℕ+ => (Q p q).toReal * g q) :
    ENNReal.ofReal (∑' q : ℕ+, (Q p q).toReal * g q) ≤
      ∑' q : ℕ+, Q p q * ENNReal.ofReal (g q) := by
  have hpos : Summable fun q : ℕ+ => (Q p q).toReal * max (g q) 0 := by
    refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_) hs.abs
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    gcongr
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hfin : ∀ q : ℕ+, Q p q ≠ ∞ := fun q =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum q).trans (hQ p))
  calc _ ≤ ENNReal.ofReal (∑' q : ℕ+, (Q p q).toReal * max (g q) 0) := by
        refine ENNReal.ofReal_le_ofReal (Summable.tsum_le_tsum (fun q => ?_) hs hpos)
        gcongr
        exact le_max_left _ _
    _ = ∑' q : ℕ+, ENNReal.ofReal ((Q p q).toReal * max (g q) 0) :=
        ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hpos
    _ = _ := tsum_congr fun q => by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin q)]
        congr 1
        rcases le_total (g q) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
        · rw [max_eq_left h]

/-- A lower bound of the ended mass on all sizes, counted before crossing. -/
theorem hit_step {Q : ℕ → ℕ → ℝ≥0∞} (P : ℝ) (n p : ℕ)
    (hp : p ≠ 0) (u : ℕ → ℝ≥0∞) (hu1 : ∀ q, u q ≤ 1)
    (hu : ∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ P → u q ≤ hit (upperTransition Q P) n q) :
    (1 - ∑' r : ℕ+, Q p r) + ∑' q : ℕ+, Q p q * u q ≤ hit (upperTransition Q P) (n + 1) p := by
  rw [hit_succ, tsum_nat_pnat, hit_dead (upper_zero Q P), mul_one, upper_kill Q P p hp, add_assoc,
    ← ENNReal.tsum_add]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun q => ?_)
  rw [upper_pos Q P p q hp q.ne_zero]
  by_cases h : P < ((q : ℕ) : ℝ)
  · rw [ite_eq_left h, ite_eq_right (not_le.2 h), zero_mul, add_zero]
    exact mul_le_of_le_one_right zero_le (hu1 q)
  · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), zero_add]
    exact mul_le_mul_right (hu q q.ne_zero (not_lt.1 h)) _

/-- **Exit bound.** `y = (p/P)^t`, `φ = y - e y²` is at most `1/(4e)` and is
multiplied by at least `1 + d` in one step from every state above `p₀`; the
states below `p₀` are killed with probability at least `κ`. -/
theorem hit_lower {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1)
    {t d e B κ : ℝ} {p₀ : ℕ} (hd : 0 < d) (he : 0 < e) (heB : e * B ≤ d)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (ht : 0 < t)
    (hkill : ∀ p : ℕ, p ≠ 0 → p ≤ p₀ → ENNReal.ofReal κ ≤ 1 - ∑' q : ℕ+, Q p q)
    (hs1 : ∀ p : ℕ, p₀ < p → Summable fun q : ℕ+ =>
      (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p)))
    (hs2 : ∀ p : ℕ, p₀ < p → Summable fun q : ℕ+ =>
      (Q p q).toReal * Real.exp ((2 * t) * Real.log ((q : ℝ) / p)))
    (hZ1 : ∀ p : ℕ, p₀ < p → 1 + 2 * d ≤
      ∑' q : ℕ+, (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p)))
    (hZ2 : ∀ p : ℕ, p₀ < p →
      ∑' q : ℕ+, (Q p q).toReal * Real.exp ((2 * t) * Real.log ((q : ℝ) / p)) ≤ B)
    {P : ℝ} (hP : 0 < P) (n p : ℕ) (hp : p ≠ 0) (hpP : (p : ℝ) ≤ P) :
    ENNReal.ofReal (κ * (4 * e) * (Real.exp (t * Real.log ((p : ℝ) / P)) -
      e * Real.exp (t * Real.log ((p : ℝ) / P)) ^ 2 - (1 / (1 + d)) ^ n * (1 / (4 * e)))) ≤
        hit (upperTransition Q P) n p := by
  set ρ : ℝ := 1 / (1 + d) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; linarith
  have hρd : 1 - ρ ≤ d * ρ := by rw [hρ]; field_simp; linarith
  set y : ℕ → ℝ := fun p => Real.exp (t * Real.log ((p : ℝ) / P)) with hy
  set M : ℝ := 1 / (4 * e) with hM
  have hM0 : 0 < M := by positivity
  have hφM : ∀ q, y q - e * y q ^ 2 ≤ M := by
    intro q
    rw [hM, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * e * y q - 1)]
  have hc0 : 0 < κ * (4 * e) := by positivity
  have hcM : κ * (4 * e) * M = κ := by rw [hM]; field_simp
  change ENNReal.ofReal (κ * (4 * e) * (y p - e * y p ^ 2 - ρ ^ n * M)) ≤ _
  induction n generalizing p with
  | zero =>
    refine (ENNReal.ofReal_of_nonpos ?_).trans_le zero_le
    have := hφM p
    exact mul_nonpos_of_nonneg_of_nonpos hc0.le (by simpa using this)
  | succ n ih =>
    have hle : ∀ (m q : ℕ), κ * (4 * e) * (y q - e * y q ^ 2 - ρ ^ m * M) ≤ κ := by
      intro m q
      calc _ ≤ κ * (4 * e) * M := by
            have : 0 ≤ ρ ^ m * M := by positivity
            have := hφM q
            gcongr; linarith
        _ = κ := hcM
    refine le_trans ?_ (hit_step (Q := Q) P n p hp
      (fun q => ENNReal.ofReal (κ * (4 * e) * (y q - e * y q ^ 2 - ρ ^ n * M)))
      (fun q => ENNReal.ofReal_le_one.2 ((hle n q).trans hκ1)) fun q hq hqP => ih q hq hqP)
    rcases Nat.lt_or_ge p₀ p with h | h
    swap
    · exact (ENNReal.ofReal_le_ofReal (hle _ _)).trans ((hkill p hp h).trans le_self_add)
    refine le_trans ?_ le_add_self
    have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
    have hfac : ∀ q : ℕ+, y q = y p * Real.exp (t * Real.log ((q : ℝ) / p)) := by
      intro q
      have hqR : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
      simp only [hy]
      rw [← Real.exp_add, ← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      congr 3; field_simp
    have hfac2 : ∀ q : ℕ+, y q ^ 2 =
        y p ^ 2 * Real.exp ((2 * t) * Real.log ((q : ℝ) / p)) := by
      intro q
      have h2 : Real.exp ((2 * t) * Real.log ((q : ℝ) / p)) =
          Real.exp (t * Real.log ((q : ℝ) / p)) ^ 2 := by
        rw [pow_two, ← Real.exp_add]; ring_nf
      rw [hfac, mul_pow, h2]
    have hsQ : Summable fun q : ℕ+ => (Q p q).toReal :=
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hQ p))
    have hQ1 : ∑' q : ℕ+, (Q p q).toReal ≤ 1 := by
      rw [← ENNReal.tsum_toReal_eq fun q => ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.le_tsum q).trans (hQ p))]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hQ p)
    have hy0 : 0 < y p := Real.exp_pos _
    have hy1 : y p ≤ 1 := by
      refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.le ?_)
      exact Real.log_nonpos (by positivity) (by rwa [div_le_one hP])
    -- a claimed bound which is not positive needs no proof
    rcases le_or_gt (y p) (ρ ^ (n + 1) * M) with h5 | h5
    · refine (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc0.le ?_)).trans_le
        zero_le
      have : 0 ≤ e * y p ^ 2 := by positivity
      linarith
    have s1 := ((hs1 p h).mul_left (y p))
    have s2 := ((hs2 p h).mul_left (e * y p ^ 2))
    have s3 := hsQ.mul_left (ρ ^ n * M)
    have hterm : ∀ q : ℕ+, (Q p q).toReal *
        (κ * (4 * e) * (y q - e * y q ^ 2 - ρ ^ n * M)) = κ * (4 * e) *
          (y p * ((Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p))) -
          e * y p ^ 2 * ((Q p q).toReal * Real.exp ((2 * t) * Real.log ((q : ℝ) / p))) -
          ρ ^ n * M * (Q p q).toReal) := by
      intro q; rw [hfac2, hfac]; ring
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_row_le hQ p _
      ((((s1.sub s2).sub s3).mul_left (κ * (4 * e))).congr fun q => (hterm q).symm))
    rw [tsum_congr hterm, tsum_mul_left, (s1.sub s2).tsum_sub s3, s1.tsum_sub s2,
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    set Z1 := ∑' q : ℕ+, (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p))
    set Z2 := ∑' q : ℕ+, (Q p q).toReal * Real.exp ((2 * t) * Real.log ((q : ℝ) / p))
    set q1 := ∑' q : ℕ+, (Q p q).toReal
    have h1 : y p * (1 + 2 * d) ≤ y p * Z1 := by have := hZ1 p h; gcongr
    have h2 : e * y p ^ 2 * Z2 ≤ y p * d := by
      calc _ ≤ e * y p ^ 2 * B := by have := hZ2 p h; gcongr
        _ = (e * B) * (y p * y p) := by ring
        _ ≤ d * (y p * 1) := by gcongr
        _ = _ := by ring
    have hR : 0 < ρ ^ n * M := by positivity
    have h3 : ρ ^ n * M * q1 ≤ ρ ^ n * M := mul_le_of_le_one_right hR.le hQ1
    have h4 : 0 ≤ e * y p ^ 2 := by positivity
    rw [pow_succ ρ n]
    rw [pow_succ ρ n] at h5
    have : ρ ^ n * M * (1 - ρ) ≤ y p * d := by
      calc _ ≤ ρ ^ n * M * (d * ρ) := by gcongr
        _ = (ρ ^ n * ρ * M) * d := by ring
        _ ≤ y p * d := by gcongr
    nlinarith

end CriticalFK.P390
