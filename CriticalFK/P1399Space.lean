import CriticalFK.P1399Core
import CriticalFK.P574Typical

/-! P1399: levels of one residue class are separated, and the number of levels is of order `N`. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical BigOperators Topology
namespace CriticalFK.P1399
open I01 S20

variable {c : ScaleParameters} {s : ℕ → LargeParameters}

theorem level_range (hs : AdmissibleSequence c s) (n : ℕ) {i : ℤ} (hi : i ∈ logLevels c (s n)) :
    0 ≤ Real.log c.shellRatio * i ∧ Real.log c.shellRatio * i ≤ c.exponents.b * (s n).N := by
  obtain ⟨hR, hlog⟩ := P574.log_ratio hs
  have hl : 0 < Real.log c.shellRatio := (Real.log_pos (by norm_num)).trans_le hlog
  have hf := P398.valid_facts hs.1
  have hN : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have h3 := (div_le_iff₀ hl).1 (Int.ceil_le.1 h1)
  have h4 := (le_div_iff₀ hl).1 (Int.le_floor.1 h2)
  have h5 : 0 ≤ c.aPlus * (s n).N := mul_nonneg (by linarith [hf.2.2.2.2.2.1]) hN
  have h6 : c.bMinus * (s n).N ≤ c.exponents.b * (s n).N :=
    mul_le_mul_of_nonneg_right hf.2.2.2.2.2.2.1.le hN
  constructor <;> linarith [mul_comm (i : ℝ) (Real.log c.shellRatio)]

/-- Times and perimeters are large at all levels. -/
theorem level_large (hs : AdmissibleSequence c s) {M : ℝ} (hM : 1 ≤ M) :
    ∀ᶠ n in atTop, ∀ i ∈ logLevels c (s n), 0 < levelTime c (s n) i ∧
      0 < Real.log (levelTime c (s n) i) ∧ M ≤ levelPerimeter c (s n) i := by
  have hδ := (P398.valid_facts hs.1).1
  have hL : Tendsto (fun n => c.exponents.delta / 2 * Real.log (s n).pStar) atTop atTop :=
    (Real.tendsto_log_atTop.comp hs.2.1).const_mul_atTop (by linarith)
  filter_upwards [P398.units hs 0, hL.eventually_ge_atTop (Real.pi ^ 2 * M)] with n hu hn i hi
  obtain ⟨h0, h1⟩ := level_range hs n hi
  obtain ⟨hT, h2, -⟩ := hu _ h0 (by linarith)
  have hr : 0 < levelTime c (s n) i := mul_pos hT (Real.exp_pos _)
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h3 : Real.pi ^ 2 * M ≤ Real.log (levelTime c (s n) i) := hn.trans h2
  have h4 : 1 ≤ Real.log (levelTime c (s n) i) := by nlinarith
  refine ⟨hr, by linarith, ?_⟩
  have h5 : 1 ≤ levelTime c (s n) i := by
    by_contra h
    push Not at h
    have := Real.log_nonpos hr.le h.le
    linarith
  change M ≤ 2 / Real.pi ^ 2 * levelTime c (s n) i * Real.log (levelTime c (s n) i)
  have h6 : 0 < Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h6]
  nlinarith

/-- Units at a deeper level. -/
theorem level_shift (s : LargeParameters) (hR : 2 ≤ c.shellRatio) {i j : ℤ} {m : ℕ} (hij : i + m ≤ j)
    (hr : 0 < levelTime c s i) (hl : 0 < Real.log (levelTime c s i)) :
    levelTime c s j ≤ levelTime c s i / (c.shellRatio : ℝ) ^ m ∧
      levelPerimeter c s j ≤ levelPerimeter c s i / (c.shellRatio : ℝ) ^ m := by
  have hR0 : (0 : ℝ) < c.shellRatio := by exact_mod_cast (by omega : 0 < c.shellRatio)
  have hlog : 0 < Real.log c.shellRatio := Real.log_pos (by exact_mod_cast (by omega : 1 < c.shellRatio))
  set h : ℝ := Real.log c.shellRatio * ((j : ℝ) - i) with hh
  have hm : (m : ℝ) ≤ (j : ℝ) - i := by
    have : ((i + m : ℤ) : ℝ) ≤ j := Int.cast_le.2 hij
    push_cast at this; linarith
  have h0 : 0 ≤ h := mul_nonneg hlog.le ((Nat.cast_nonneg m).trans hm)
  have e1 : levelTime c s j = levelTime c s i * Real.exp (-h) := by
    simp only [levelTime, tangentTime, mul_assoc, ← Real.exp_add]
    congr 2; rw [hh]; ring
  have e2 : Real.exp (-h) ≤ ((c.shellRatio : ℝ) ^ m)⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.exp_log (pow_pos hR0 m), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    rw [hh, mul_comm]
    exact mul_le_mul_of_nonneg_left hm hlog.le
  constructor
  · rw [e1, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left e2 hr.le
  · have e3 : Real.log (levelTime c s j) = Real.log (levelTime c s i) - h := by
      rw [e1, Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hc : 0 < 2 / Real.pi ^ 2 := by positivity
    change 2 / Real.pi ^ 2 * levelTime c s j * Real.log (levelTime c s j) ≤
      2 / Real.pi ^ 2 * levelTime c s i * Real.log (levelTime c s i) / _
    rw [e3, e1, div_eq_mul_inv]
    calc _ = (2 / Real.pi ^ 2 * levelTime c s i) * Real.exp (-h) * (Real.log (levelTime c s i) - h) := by ring
      _ ≤ (2 / Real.pi ^ 2 * levelTime c s i) * Real.exp (-h) * Real.log (levelTime c s i) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 / Real.pi ^ 2 * levelTime c s i * Real.log (levelTime c s i)) * Real.exp (-h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)

theorem spacing (hs : AdmissibleSequence c s) (e : PassageCase) (he : e.regime.Valid) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ᶠ n in atTop,
      (∀ i ∈ logLevels c (s n), 0 < levelTime c (s n) i ∧
        1 ≤ seamNear e (levelPerimeter c (s n) i) ∧
        seamNear e (levelPerimeter c (s n) i) ≤ seamFar e (levelPerimeter c (s n) i)) ∧
      ∀ i ∈ logLevels c (s n), ∀ j ∈ logLevels c (s n), i ≠ j → i % m₀ = j % m₀ →
        Sep e (levelTime c (s n)) (levelPerimeter c (s n)) i j ∨
        Sep e (levelTime c (s n)) (levelPerimeter c (s n)) j i := by
  obtain ⟨h1, h2, -, -, h3, h4, -⟩ := he
  have hR := (P574.log_ratio hs).1
  have hη : (0 : ℝ) < e.regime.eta := by exact_mod_cast h1
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast h3
  have hD : 20 * (e.regime.v : ℝ) < e.regime.D := by exact_mod_cast h4
  have hb : (0 : ℝ) < e.regime.outerBefore := by exact_mod_cast h1.trans (h2.trans_le (min_le_left _ _))
  have ha : (0 : ℝ) < e.regime.outerAfter := by exact_mod_cast h1.trans (h2.trans_le (min_le_right _ _))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    ((e.regime.outerBefore : ℝ) / e.regime.eta + e.regime.outerAfter / e.regime.eta +
      e.regime.D / e.regime.v) (by exact_mod_cast (by omega : 1 < c.shellRatio) : (1 : ℝ) < c.shellRatio)
  have hq1 : 0 < (e.regime.outerBefore : ℝ) / e.regime.eta := by positivity
  have hq2 : 0 < (e.regime.outerAfter : ℝ) / e.regime.eta := by positivity
  have hq3 : 0 < (e.regime.D : ℝ) / e.regime.v := div_pos (by linarith) hv
  set X := (c.shellRatio : ℝ) ^ m
  have hX : 0 < X := by linarith
  have g1 : (e.regime.outerBefore : ℝ) < X * e.regime.eta := (div_lt_iff₀ hη).1 (by linarith)
  have g2 : (e.regime.outerAfter : ℝ) < X * e.regime.eta := (div_lt_iff₀ hη).1 (by linarith)
  have g3 : (e.regime.D : ℝ) < X * e.regime.v := (div_lt_iff₀ hv).1 (by linarith)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : 20 < (e.regime.D : ℝ) / e.regime.v := (lt_div_iff₀ hv).2 hD
    simp only [X, pow_zero] at hm
    linarith
  refine ⟨m, Nat.pos_of_ne_zero hm0, ?_⟩
  filter_upwards [level_large hs (M := 1 + 1 / (e.regime.v : ℝ))
    (by have : 0 < 1 / (e.regime.v : ℝ) := by positivity
        linarith)] with n hn
  have hsep : ∀ i ∈ logLevels c (s n), ∀ j ∈ logLevels c (s n), i + m ≤ j →
      Sep e (levelTime c (s n)) (levelPerimeter c (s n)) i j := by
    intro i hi j hj hij
    obtain ⟨hr, hl, hP⟩ := hn i hi
    obtain ⟨k1, k2⟩ := level_shift (c := c) (s n) hR hij hr hl
    have hP0 : 0 < levelPerimeter c (s n) i := by
      have : 0 < 1 / (e.regime.v : ℝ) := by positivity
      linarith
    have k1' := (le_div_iff₀ hX).1 k1
    have k2' := (le_div_iff₀ hX).1 k2
    have hrj := (hn j hj).1
    refine ⟨Nat.floor_le_floor ?_, Nat.floor_le_floor ?_, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]; nlinarith
    · simp only [ite_true]; nlinarith
    · have hPj : 0 < levelPerimeter c (s n) j := by
        have : 0 < 1 / (e.regime.v : ℝ) := by positivity
        linarith [(hn j hj).2.2]
      have k3 : (e.regime.D : ℝ) * levelPerimeter c (s n) j < e.regime.v * levelPerimeter c (s n) i := by
        nlinarith
      have k4 : ((seamFar e (levelPerimeter c (s n) j) : ℕ) : ℝ) ≤ e.regime.D * levelPerimeter c (s n) j :=
        Nat.floor_le (mul_nonneg (by linarith) hPj.le)
      have k5 : (e.regime.v : ℝ) * levelPerimeter c (s n) i ≤ (seamNear e (levelPerimeter c (s n) i) : ℕ) :=
        Nat.le_ceil _
      exact_mod_cast (k4.trans_lt k3).trans_le k5
  refine ⟨fun i hi => ?_, fun i hi j hj hij hmod => ?_⟩
  · obtain ⟨hr, -, hP⟩ := hn i hi
    have hvP : (e.regime.v : ℝ) + 1 ≤ e.regime.v * levelPerimeter c (s n) i := by
      have := mul_le_mul_of_nonneg_left hP hv.le
      rwa [mul_add, mul_one, mul_one_div_cancel hv.ne'] at this
    have hP0 : 0 < levelPerimeter c (s n) i := by
      have : 0 < 1 / (e.regime.v : ℝ) := by positivity
      linarith
    refine ⟨hr, Nat.one_le_ceil_iff.2 (by linarith), Nat.le_floor ?_⟩
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ (e.regime.v : ℝ) * levelPerimeter c (s n) i)).le
    unfold seamNear
    nlinarith
  · have hdvd : ∀ {i j : ℤ}, i % m = j % m → i < j → i + m ≤ j := fun {i j} h hlt => by
      have h1 : (m : ℤ) ∣ j - i := Int.ModEq.dvd h
      have := Int.le_of_dvd (by omega) h1
      omega
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hsep i hi j hj (hdvd hmod h))
    · exact Or.inr (hsep j hj i hi (hdvd hmod.symm h))

/-- The number of levels is between two multiples of `N`. -/
theorem level_count (hs : AdmissibleSequence c s) : ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ ∀ᶠ n in atTop,
    1 ≤ (s n).N ∧ α * (s n).N ≤ (logLevels c (s n)).card ∧
      ((logLevels c (s n)).card : ℝ) ≤ β * (s n).N := by
  have hl : 0 < Real.log c.shellRatio := (Real.log_pos (by norm_num)).trans_le (P574.log_ratio hs).2
  set γ := (c.bMinus - c.aPlus) / Real.log c.shellRatio with hγ
  have hγ0 : 0 < γ := div_pos (by linarith [hs.1.2.2.1]) hl
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  refine ⟨γ / 2, γ + 1, by positivity, by positivity, ?_⟩
  filter_upwards [hN.eventually_ge_atTop (2 / γ), hs.2.2.2.1.eventually_ge_atTop 1] with n h1 h2
  have h3 := P574.levels_lower c (s n)
  have h4 := (div_le_iff₀ hγ0).1 h1
  have h5 : (1 : ℝ) ≤ (s n).N := by exact_mod_cast h2
  refine ⟨h2, by rw [← hγ] at h3; linarith, ?_⟩
  have hf := Int.floor_le (c.bMinus * (s n).N / Real.log c.shellRatio)
  have hc := Int.le_ceil (c.aPlus * (s n).N / Real.log c.shellRatio)
  have h6 : γ * (s n).N = c.bMinus * (s n).N / Real.log c.shellRatio -
      c.aPlus * (s n).N / Real.log c.shellRatio := by rw [hγ]; ring
  have h7 : ((logLevels c (s n)).card : ℤ) = max (⌊c.bMinus * (s n).N / Real.log c.shellRatio⌋ + 1 -
      ⌈c.aPlus * (s n).N / Real.log c.shellRatio⌉) 0 := by
    unfold logLevels; rw [Int.card_Icc, Int.toNat_eq_max]
  have h8 : ((logLevels c (s n)).card : ℝ) = max ((⌊c.bMinus * (s n).N / Real.log c.shellRatio⌋ : ℝ) + 1 -
      (⌈c.aPlus * (s n).N / Real.log c.shellRatio⌉ : ℝ)) 0 := by exact_mod_cast h7
  rw [h8]
  refine max_le (by linarith) (by positivity)

end CriticalFK.P1399
