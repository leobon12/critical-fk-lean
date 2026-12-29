import CriticalFK.P1298Plan

/-! Elementary sums: Gaussian lattice sums, counts, words of one sweep, geometric runs. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1431
open I01 P1298

theorem exp_sum (s : ℝ) (hs : 1 ≤ s) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-((n : ℝ) / s))) ≤ ENNReal.ofReal (2 * s) := by
  have hP0 : 0 < s := by linarith
  have hq0 : 0 ≤ Real.exp (-s⁻¹) := (Real.exp_pos _).le
  have hq1 : Real.exp (-s⁻¹) < 1 := Real.exp_lt_one_iff.2 (by simpa using hP0)
  have hs' := hasSum_geometric_of_lt_one hq0 hq1
  have e : ∀ n : ℕ, Real.exp (-((n : ℝ) / s)) = Real.exp (-s⁻¹) ^ n := fun n => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs'.summable, hs'.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : Real.exp (-s⁻¹) ≤ (1 + s⁻¹)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp s⁻¹])
  have h7 : (2 * s)⁻¹ ≤ 1 - (1 + s⁻¹)⁻¹ := by
    have : 1 - (1 + s⁻¹)⁻¹ = (s + 1)⁻¹ := by field_simp; ring
    rw [this]; exact inv_anti₀ (by positivity) (by linarith)
  rw [← inv_inv (2 * s)]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Gaussian sum over the integers at scale s. -/
theorem gauss_sum (s : ℝ) (hs : 1 ≤ s) :
    ∑' k : ℤ, ENNReal.ofReal (Real.exp (-((k : ℝ) / s) ^ 2 / 2)) ≤
      ENNReal.ofReal (4 * Real.exp 1 * s) := by
  have hP0 : 0 < s := by linarith
  let f : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-((k : ℝ) / s) ^ 2 / 2))
  have hb : ∀ (x : ℝ), Real.exp (-x ^ 2 / 2) ≤ Real.exp 1 * Real.exp (-x) := fun x => by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - 1)])
  have h1 : ∑' n : ℕ, f n ≤ ENNReal.ofReal (Real.exp 1 * (2 * s)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right (exp_sum s hs) _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using hb ((n : ℝ) / s))
  have h2 : ∑' n : ℕ, f (-(n + 1 : ℤ)) ≤ ENNReal.ofReal (Real.exp 1 * (2 * s)) := by
    refine le_trans ?_ h1
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (Nat.succ_injective) fun n : ℕ => f n)
    refine tsum_congr fun n => ?_
    simp only [f]; congr 3; push_cast; ring
  have h3 := HasSum.of_nat_of_neg_add_one (f := f) ENNReal.summable.hasSum ENNReal.summable.hasSum
  change ∑' k, f k ≤ _
  rw [h3.tsum_eq]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem count_upper (T : ℝ) (hT : 1 ≤ T) :
    ∑' n : ℕ, S13.positiveCountMass T n ≤ ENNReal.ofReal (2 * Real.exp 2 * T) := by
  have h : ENNReal.ofReal (2 * Real.exp 2 * T) =
      ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (2 * T) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [h]
  refine le_trans ?_ (mul_le_mul_right (exp_sum T hT) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
  unfold S13.positiveCountMass
  split_ifs
  · exact zero_le
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ((n : ℝ) / T - 2)]))

theorem count_lower (P : ℝ) (hP : 1 < P) :
    ENNReal.ofReal (P / 2 * Real.exp (-1)) ≤ ∑' n : ℕ, S13.positiveCountMass P n := by
  have hP0 : 0 < P := by linarith
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊P⌋₊,
      ENNReal.ofReal (Real.exp (-1)) ≤ S13.positiveCountMass P n := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have h3 : (n : ℝ) / P ≤ 1 := (div_le_one hP0).2 ((Nat.le_floor_iff hP0.le).1 h2)
    have h4 : 0 ≤ (n : ℝ) / P := by positivity
    rw [S13.positiveCountMass, ite_eq_right (by omega)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.Icc 1 ⌊P⌋₊))
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (1 : ℝ) ≤ ⌊P⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hP.le)
  have h6 := Nat.lt_floor_add_one P
  have h7 : P / 2 ≤ ⌊P⌋₊ := by linarith
  gcongr

/-- Short counts; the count zero has mass zero. -/
theorem count_short (T x : ℝ) (hx : 0 ≤ x) :
    ∑' n : ℕ, (if (n : ℝ) < x then S13.positiveCountMass T n else 0) ≤ ENNReal.ofReal x := by
  have h1 : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (if (n : ℝ) < x then S13.positiveCountMass T n else 0) = 0 := by
    intro n hn
    split_ifs with h
    · have h2 : n ≤ ⌊x⌋₊ := Nat.le_floor h.le
      have h3 : n = 0 := by
        by_contra h3
        exact hn (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h3, h2⟩)
      rw [h3, S13.positiveCountMass_zero]
    · rfl
  rw [tsum_eq_sum h1]
  have h2 : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (if (n : ℝ) < x then S13.positiveCountMass T n else 0) ≤ 1 := by
    intro n _
    split_ifs
    · unfold S13.positiveCountMass
      split_ifs
      · exact zero_le
      · rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
        nlinarith [sq_nonneg ((n : ℝ) / T - 1)]
    · exact zero_le
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.floor_le hx)

theorem word_length_sum (n : ℕ) :
    (∑' w : List S08.RawMove, if w.length = n then P1297.rawWordWeight w else 0) = 1 :=
  P309.rawWordMass_sum _ raw_law.2.2.1 n

/-- Words weighted by a function of their length. -/
theorem word_sum (g : ℕ → ℝ≥0∞) :
    ∑' w : List S08.RawMove, g w.length * P1297.rawWordWeight w = ∑' n, g n := by
  have h1 : ∀ w : List S08.RawMove, g w.length * P1297.rawWordWeight w =
      ∑' n, g n * if w.length = n then P1297.rawWordWeight w else 0 := by
    intro w
    rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
    simp
  rw [tsum_congr h1, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, word_length_sum, mul_one]

theorem runLaw_sum (n : ℕ) : ∑' d : ℤ, runLaw n d = 1 := by
  unfold runLaw
  rw [ENNReal.tsum_comm]
  refine Eq.trans (tsum_congr fun r => ?_) (P1402.mixFactor_mean n)
  rw [tsum_ite_eq']

/-- Sums of products over a finite index type. -/
theorem tsum_pi {ι : Type*} [Fintype ι] {A : Type*} (w : ι → A → ℝ≥0∞) :
    ∑' x : ι → A, ∏ i, w i (x i) = ∏ i, ∑' a, w i a := by
  let e := Fintype.equivFin ι
  rw [← (e.arrowCongr (Equiv.refl A)).symm.tsum_eq, ← e.symm.prod_comp,
    ← P309.tsum_fin_prod (Fintype.card ι) fun j a => w (e.symm j) a]
  refine tsum_congr fun x => ?_
  rw [← e.symm.prod_comp]
  simp [Equiv.arrowCongr]

theorem one_lt_peeling {P : ℝ} (hP : 1 < P) : 1 < F05.peelingTime P := by
  have h2 : 0 < Real.log P := Real.log_pos hP
  have h3 := Real.log_le_self (x := P) (by linarith)
  unfold F05.peelingTime
  rw [lt_div_iff₀ h2, one_mul]
  have h4 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

end CriticalFK.P1431
