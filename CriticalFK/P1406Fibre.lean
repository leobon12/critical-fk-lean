import CriticalFK.P1406First
import CriticalFK.P1430Rows
import CriticalFK.P1302CosetLow
import CriticalFK.P1302BlockRows

/-! Gaussian tail of the rows of one block, given a first stage of order P. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1406
open I01

variable (c : FiniteChartCode) (b : Fin c.blocks)

abbrev RawOf := ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length

theorem retained_bound {B P : ℝ} {a : RawOf c b} (ha : a ∈ tame c b B P) (q : S12.LocalRowKind)
    (z : ℤ) (h : localRetainedRow (compiledLayout c b) a q = some z) : |(z : ℝ)| ≤ B * P := by
  cases q <;> simp only [localRetainedRow, Option.map_eq_some_iff, reduceCtorEq] at h
  case outerSize j =>
    obtain ⟨i, -, rfl⟩ := h
    have := ha.2.1 i
    rwa [Int.cast_natCast, Nat.abs_cast]
  case sweepLeft j =>
    obtain ⟨i, -, rfl⟩ := h
    exact not_lt.1 fun hn => ha.1 i (Or.inl hn)
  case sweepRight j =>
    obtain ⟨i, -, rfl⟩ := h
    exact not_lt.1 fun hn => ha.1 i (Or.inr hn)

/-- Discrepancies and constants of the rows. -/
def rowShift (a : RawOf c b) : F07.IntVec (c.dim b) :=
  (compiledProgram c).compile.C (localDiscrepancy (compiledLayout c b) a) b +
    (compiledProgram c).compile.c b

theorem shift_bound : ∃ W : ℝ, 0 ≤ W ∧ ∀ (B P : ℝ), 1 < P → ∀ a ∈ tame c b B P,
    ∀ i, |(rowShift c b a i : ℝ)| ≤ W * P := by
  let p := (compiledProgram c).compile
  let t : ℝ := (compiledLayout c b).chunks.length
  let u : Fin c.key.schema.chunks → F07.IntVec (c.dim b) := fun j => p.C (Pi.single j 1) b
  refine ⟨∑ i, ((∑ j, t * |(u j i : ℝ)|) + |(p.c b i : ℝ)|), by positivity, fun B P hP a ha i => ?_⟩
  have hP0 : 0 < P := by linarith
  have hd : ∀ j, |(localDiscrepancy (compiledLayout c b) a j : ℝ)| ≤ t * P := by
    intro j
    unfold localDiscrepancy
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ P fun k _ => ?_).trans
      (by simp [t]))
    split_ifs
    · exact ha.2.2 k
    · simp [hP0.le]
  have he : p.C (localDiscrepancy (compiledLayout c b) a) b i =
      ∑ j, localDiscrepancy (compiledLayout c b) a j * u j i := by
    conv_lhs => rw [← Finset.univ_sum_single (localDiscrepancy (compiledLayout c b) a)]
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (localDiscrepancy (compiledLayout c b) a j) : F07.IntVec _) =
        localDiscrepancy (compiledLayout c b) a j • Pi.single j (1:ℤ) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul]; rfl
  have h1 : |(rowShift c b a i : ℝ)| ≤ ((∑ j, t * |(u j i : ℝ)|) + |(p.c b i : ℝ)|) * P := by
    have e : (rowShift c b a i : ℝ) =
        (∑ j, (localDiscrepancy (compiledLayout c b) a j : ℝ) * (u j i : ℝ)) + (p.c b i : ℝ) := by
      change ((p.C (localDiscrepancy (compiledLayout c b) a) b i + p.c b i : ℤ) : ℝ) = _
      rw [he]; push_cast; rfl
    rw [e, add_mul, Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) (le_mul_of_one_le_right (abs_nonneg _) hP.le))
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hd j) (abs_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun i => (∑ j, t * |(u j i : ℝ)|) + |(p.c b i : ℝ)|) (fun i _ => by positivity)
    (Finset.mem_univ i)) hP0.le)

/-- The local fibre contains a point of order P. -/
theorem base_point (hc : c.Separable) (B : ℝ) (hB : 0 ≤ B) : ∃ A : ℝ, 0 ≤ A ∧ ∀ P : ℝ, 1 < P →
    ∀ a ∈ tame c b B P, ∃ o ∈ localReferenceFiber (compiledProgram c).compile b
      (compiledLayout c b) a, ∀ i, |(o i : ℝ)| ≤ A * P := by
  let p := (compiledProgram c).compile
  obtain ⟨W, hW, hs⟩ := shift_bound c b
  choose y hy using fun k : Fin (firstPositions c b).length =>
    hc.2.2.1.1.1 b (Pi.single k 1)
  let u : Fin (firstPositions c b).length → F07.IntVec (c.dim b) := fun k => p.M (y k) b
  have hu : ∀ k k', u k (firstPositions c b)[k'] = (Pi.single k 1 : _ → ℤ) k' := fun k k' =>
    congrFun (hy k) k'
  refine ⟨W + ∑ k, ∑ i, (B + W) * |(u k i : ℝ)|, by positivity, fun P hP a ha => ?_⟩
  have hP0 : 0 < P := by linarith
  let w := rowShift c b a
  let r : Fin (firstPositions c b).length → ℤ := fun k =>
    (localRetainedRow (compiledLayout c b) a (p.rowKind b (firstPositions c b)[k])).getD 0
  have hr : ∀ k, |(r k : ℝ)| ≤ B * P := by
    intro k
    simp only [r]
    cases h : localRetainedRow (compiledLayout c b) a (p.rowKind b (firstPositions c b)[k]) with
    | none => simp only [Option.getD_none, Int.cast_zero, abs_zero]; positivity
    | some z => exact retained_bound c b ha _ z h
  let o : F07.IntVec (c.dim b) := (∑ k, (r k - w (firstPositions c b)[k]) • u k) + w
  refine ⟨o, ⟨?_, fun i z hz => ?_⟩, fun i => ?_⟩
  · change (∑ k, (r k - w (firstPositions c b)[k]) • u k) + w - w ∈ p.lattice b
    rw [add_sub_cancel_right]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ⟨y k, rfl⟩
  · have hm : i ∈ firstPositions c b := List.mem_filter.2 ⟨List.mem_finRange i,
      P1298.local_row_retained _ a c.rows[b][i] z hz⟩
    obtain ⟨j, hj, hij⟩ := List.getElem_of_mem hm
    let k : Fin (firstPositions c b).length := ⟨j, hj⟩
    have hk : (firstPositions c b)[k] = i := hij
    have h2 : r k = z := by
      simp only [r]
      rw [hk]
      exact congrArg (Option.getD · 0) hz
    change (∑ k, (r k - w (firstPositions c b)[k]) • u k) i + w i = z
    rw [← hk, Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Pi.smul_apply, hu, Pi.single_eq_same, h2]; simp
    · intro k' _ hne
      rw [Pi.smul_apply, hu, Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
    · simp
  · have e : (o i : ℝ) = (∑ k, ((r k : ℝ) - w (firstPositions c b)[k]) * (u k i : ℝ)) + w i := by
      simp only [o, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; rfl
    rw [e, add_comm, add_mul, Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add (hs B P hP a ha i)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
    have h1 : |(r k : ℝ) - w (firstPositions c b)[k]| ≤ (B + W) * P := by
      rw [add_mul]
      exact (abs_sub _ _).trans (add_le_add (hr k) (hs B P hP a ha _))
    rw [abs_mul]
    calc _ ≤ (B + W) * P * |(u k i : ℝ)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (B + W) * |(u k i : ℝ)| * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := fun i => (B + W) * |(u k i : ℝ)|) (fun i _ => by positivity)
          (Finset.mem_univ i)) hP0.le

/-- Outside a large box the weight is small against the weight at scale √2·P. -/
theorem weight_tail {d : ℕ} {P B : ℝ} (hP : 0 < P) (hB : 0 ≤ B) (o : Fin d → ℤ)
    (h : ∃ i, B * P < |(o i : ℝ)|) : S13.gaussianWeight P 1 0 o ≤
      ENNReal.ofReal (Real.exp (-(B ^ 2 / 4))) * S13.gaussianWeight (Real.sqrt 2 * P) 1 0 o := by
  obtain ⟨i, hi⟩ := h
  unfold S13.gaussianWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have e : ∑ i, ((o i : ℝ) / (Real.sqrt 2 * P) - (0 : Fin d → ℝ) i) ^ 2 =
      (∑ i, ((o i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.zero_apply, sub_zero, sub_zero, div_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow]
    field_simp
  have h1 : B ^ 2 ≤ ∑ i, ((o i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => ((o i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i))
    rw [Pi.zero_apply, sub_zero, ← sq_abs ((o i : ℝ) / P), abs_div, abs_of_pos hP]
    exact pow_le_pow_left₀ hB ((lt_div_iff₀ hP).2 hi).le 2
  rw [e]
  linarith

theorem fibre_tail (hc : c.Separable) (B₁ : ℝ) (hB₁ : 0 ≤ B₁) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : ℝ, 1 < P → ∀ a ∈ tame c b B₁ P,
      S13.completionLaw (chartReferenceRecipe c b) P a {o | ∃ i, B * P < |(o i : ℝ)|} ≤
        ENNReal.ofReal ε := by
  obtain ⟨x, P₀, m, hx⟩ := P552.compilable_realized c hc.1
  obtain ⟨A, hA, hbase⟩ := base_point c b hc B₁ hB₁
  obtain ⟨C, hC, hpoint⟩ := P1302.coset_point_le ((compiledProgram c).compile.lattice b)
    (fun k : Fin (firstPositions c b).length => (firstPositions c b)[k])
  let rk := Module.finrank ℤ ((compiledProgram c).compile.lattice b)
  let n₁ := rk - (2 * (compiledLayout c b).sweeps.length + (compiledLayout c b).chunks.length)
  let n₂ := rk - Fintype.card (Fin (firstPositions c b).length)
  have hn : n₁ ≤ n₂ := by
    have := P1430.positions_le c hc b
    simp only [n₁, n₂, Fintype.card_fin]; omega
  let g := Real.exp (-(c.dim b * A ^ 2 / 2))
  let K := (8 * Real.sqrt 2) ^ n₁ * C / g
  have hg : 0 < g := Real.exp_pos _
  have hK : 0 < K := by positivity
  let B := 2 * Real.sqrt (K / ε)
  have hexp : Real.exp (-(B ^ 2 / 4)) * K ≤ ε := by
    have e : B ^ 2 / 4 = K / ε := by
      simp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [e, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (K / ε)
    calc K = K / ε * ε := by field_simp
      _ ≤ Real.exp (K / ε) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  refine ⟨B, by positivity, fun P hP a ha => ?_⟩
  have hP0 : 0 < P := by linarith
  let F := localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a
  obtain ⟨o, ho, hoA⟩ := hbase P hP a ha
  set Z := S13.atomicLaw (S13.fiberMass F P 1 0) univ with hZ
  have hZ0 : Z ≠ 0 := (P309.fiberMass_total_pos F ⟨o, ho⟩ P 1 0).ne'
  have hZt : Z ≠ ∞ := (P309.fiberMass_total_lt_top F P 1 hP0 one_pos 0).ne
  -- normalizer
  have h1 : ENNReal.ofReal (P ^ n₂) * ENNReal.ofReal g ≤ ENNReal.ofReal C * Z := by
    refine le_trans (mul_le_mul_right ?_ _) (hpoint P hP.le F ?_ o ho)
    · unfold S13.gaussianWeight
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have : ∑ i, ((o i : ℝ) / P - (0 : Fin (c.dim b) → ℝ) i) ^ 2 ≤ ∑ _i : Fin (c.dim b), A ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Pi.zero_apply, sub_zero, ← sq_abs ((o i : ℝ) / P), abs_div, abs_of_pos hP0]
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hP0).2 (hoA i)) 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    · intro o' ho' v hv hv0
      refine ⟨?_, fun i z hz => ?_⟩
      · rw [add_sub_right_comm]
        exact Submodule.add_mem _ ho'.1 hv
      · have hi : i ∈ firstPositions c b := List.mem_filter.2 ⟨List.mem_finRange i,
          P1298.local_row_retained _ a c.rows[b][i] z hz⟩
        obtain ⟨j, hj, hij⟩ := List.getElem_of_mem hi
        have h0 : v i = 0 := by rw [← hij]; exact hv0 ⟨j, hj⟩
        rw [Pi.add_apply, h0, add_zero]
        exact ho'.2 i z hz
  -- tail
  have h2 : S13.atomicLaw (S13.fiberMass F P 1 0) {o | ∃ i, B * P < |(o i : ℝ)|} ≤
      ENNReal.ofReal (Real.exp (-(B ^ 2 / 4))) * ENNReal.ofReal (8 * (Real.sqrt 2 * P)) ^ n₁ := by
    have hQ : 1 ≤ Real.sqrt 2 * P := by
      have : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
      nlinarith
    refine le_trans ?_ (mul_le_mul_right (P1302.completion_total hc hx hQ b a).2 _)
    rw [P309.atomicLaw_univ, S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun o => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hoT : o ∈ {o : Fin (c.dim b) → ℤ | ∃ i, B * P < |(o i : ℝ)|}
    · rw [indicator_of_mem hoT, Pi.one_apply, mul_one]
      by_cases hoF : o ∈ F
      · exact (le_of_eq (ite_eq_left hoF)).trans ((weight_tail hP0 (by positivity : 0 ≤ B) o hoT).trans
          (mul_le_mul_right (le_of_eq (ite_eq_left hoF).symm) _))
      · simp [S13.fiberMass, hoF]
    · rw [indicator_of_notMem hoT, mul_zero]; exact zero_le
  change S13.normalizeOr _ (S13.atomicLaw (S13.fiberMass F P 1 0)) _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨hZ0, hZt⟩), Measure.smul_apply, smul_eq_mul, ← hZ,
    mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul (h2.trans ?_)
  have hPn : 0 < P ^ n₂ * g := by positivity
  have h3 : ENNReal.ofReal (P ^ n₂ * g / C) ≤ Z := by
    rw [ENNReal.ofReal_div_of_pos hC, ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.div_le_of_le_mul (by rw [mul_comm Z]; exact h1)
  refine le_trans ?_ (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : P ^ n₁ ≤ P ^ n₂ := pow_le_pow_right₀ hP.le hn
  have h5 : (8 * Real.sqrt 2) ^ n₁ = K * (g / C) := by simp only [K]; field_simp
  calc _ = Real.exp (-(B ^ 2 / 4)) * K * (g / C) * P ^ n₁ := by
        rw [← mul_assoc 8, mul_pow (8 * Real.sqrt 2) P n₁, h5]; ring
    _ ≤ ε * (g / C) * P ^ n₂ := by gcongr
    _ = _ := by ring

end CriticalFK.P1406
