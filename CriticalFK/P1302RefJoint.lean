import CriticalFK.P1302RefUp

/-! P1302: all blocks of the reference together. The probability that the blocks agree with given
first coordinates Y and nuisance discrepancies e has the natural order in P, times one endpoint
mass for each retained sweep. The rows of a block read the discrepancies of all blocks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

variable {c : FiniteChartCode}

abbrev RawOf (c : FiniteChartCode) (b : Fin c.blocks) :=
  ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length
abbrev DiskOf (c : FiniteChartCode) (b : Fin c.blocks) :=
  Fin (compiledLayout c b).terminals.length → S13.TaggedDisk

/-- The blocks, stage by stage. -/
def stages (c : FiniteChartCode) :
    (((b : Fin c.blocks) → RawOf c b) × ((b : Fin c.blocks) → Fin (c.dim b) → ℤ)) ×
      ((b : Fin c.blocks) → DiskOf c b) ≃ BlockAtoms c where
  toFun z b := ((z.1.1 b, z.1.2 b), z.2 b)
  invFun a := ((fun b => (a b).1.1, fun b => (a b).1.2), fun b => (a b).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Values of the rows, from Y, the nuisance discrepancies and the first stages of all blocks. -/
def rowsOf (c : FiniteChartCode) (Y : F07.IntVec c.firsts) (e : F07.IntVec c.key.schema.chunks)
    (r : (b : Fin c.blocks) → RawOf c b) (b : Fin c.blocks) : Fin (c.dim b) → ℤ :=
  (compiledProgram c).eval Y (fun j => e j + ∑ b, localDiscrepancy (compiledLayout c b) (r b) j) b

theorem stage_sums (P : ℝ) (Y : F07.IntVec c.firsts) (e : F07.IntVec c.key.schema.chunks) :
    (Measure.pi fun b => referenceBlockLaw c b P) {a | Y ∈ completionFiber c a e} ≤
      ∑' r : (b : Fin c.blocks) → RawOf c b, ∏ b,
        (S13.completionLaw (chartReferenceRecipe c b) P (r b) {rowsOf c Y e r b} *
          S13.firstLaw (chartReferenceRecipe c b) P {r b}) := by
  have hprob : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) :=
    fun b => I01.D7_14_actual_of S13.reference_probability c b P
  rw [← Measure.tsum_indicator_apply_singleton _ _ (to_countable _).measurableSet,
    ← (stages c).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun r => ?_
  have hterm : ∀ (o : (b : Fin c.blocks) → Fin (c.dim b) → ℤ) (d : (b : Fin c.blocks) → DiskOf c b),
      {a | Y ∈ completionFiber c a e}.indicator
        (fun a => (Measure.pi fun b => referenceBlockLaw c b P) {a}) (stages c ((r,o),d)) =
      if o = rowsOf c Y e r then (∏ b, S13.terminalLaw (chartReferenceRecipe c b) (o b) {d b}) *
        ∏ b, (S13.completionLaw (chartReferenceRecipe c b) P (r b) {o b} *
          S13.firstLaw (chartReferenceRecipe c b) P {r b}) else 0 := by
    intro o d
    have hiff : stages c ((r,o),d) ∈ {a | Y ∈ completionFiber c a e} ↔ o = rowsOf c Y e r :=
      ⟨fun h => funext fun b => (h b).symm, fun h b => (congrFun h b).symm⟩
    by_cases h : o = rowsOf c Y e r
    · rw [Set.indicator_of_mem (hiff.2 h), ite_eq_left h, Measure.pi_singleton,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ =>
        P562.referenceExperiment_atom (chartReferenceRecipe c b) P (r b) (o b) (d b)
    · rw [Set.indicator_of_notMem (fun h' => h (hiff.1 h')), ite_eq_right h]
  simp_rw [hterm]
  rw [tsum_eq_single (rowsOf c Y e r) fun o ho => by simp [ho]]
  simp only [ite_true]
  rw [ENNReal.tsum_mul_right]
  refine mul_le_of_le_one_left' ?_
  rw [P562.tsum_fin_dependent_prod fun b (d : DiskOf c b) =>
    S13.terminalLaw (chartReferenceRecipe c b) (rowsOf c Y e r b) {d}]
  refine Finset.prod_le_one fun b _ => ?_
  have : IsProbabilityMeasure (S13.terminalLaw (chartReferenceRecipe c b) (rowsOf c Y e r b)) :=
    S13.normalizeOr_probability _ _
  have h := Measure.tsum_indicator_apply_singleton
    (S13.terminalLaw (chartReferenceRecipe c b) (rowsOf c Y e r b)) univ .univ
  simp only [Set.indicator_univ] at h
  rw [h]
  exact prob_le_one

/-- Order of one block. -/
theorem block_order {s t r : ℕ} (hr : 2 * s + t ≤ r) {C P T : ℝ} (hC : 0 < C) (hP : 0 < P)
    (hT : 0 < T) :
    ENNReal.ofReal C * (ENNReal.ofReal (P ^ (r - (2 * s + t))))⁻¹ *
      (ENNReal.ofReal (Real.exp (-2) * T) ^ s * ENNReal.ofReal (Real.exp (-2) * P) ^ t)⁻¹ ≤
      ENNReal.ofReal (C * Real.exp 2 ^ (s + t)) *
        ENNReal.ofReal (T ^ (-(s : ℤ)) * P ^ (2 * (s : ℤ) - r)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * s + t + k := ⟨r - (2*s+t), by omega⟩
  have hk : 2 * s + t + k - (2 * s + t) = k := by omega
  have he := Real.exp_pos (-2)
  rw [hk, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : Real.exp 2 = (Real.exp (-2))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h2 : (2 * (s : ℤ) - ((2 * s + t + k : ℕ) : ℤ)) = -((t + k : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, inv_pow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, mul_pow, pow_add P, pow_add _ s t]
  have := he.ne'
  field_simp

theorem fibre_joint (hc : c.Separable) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P →
    ∀ (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts),
      (Measure.pi fun b => referenceBlockLaw c b P) {a | Y ∈ completionFiber c a e} ≤
        ENNReal.ofReal C * ∏ b, (ENNReal.ofReal (blockScale c b P) *
          ∏ i : Fin (compiledLayout c b).sweeps.length,
            greenMass P (sweepEnd c Y (compiledLayout c b).sweeps[i])) := by
  obtain ⟨x, P₀, m, hx⟩ := P552.compilable_realized c hc.1
  choose C hC hpoint using fun b => completion_point hc b
  refine ⟨∏ b, (C b * Real.exp 2 ^ (blockSweeps c b + (compiledLayout c b).chunks.length)),
    Finset.prod_pos fun b _ => by have := hC b; positivity, fun P hP e Y => ?_⟩
  have hP0 : 0 < P := by linarith
  refine (stage_sums P Y e).trans ?_
  let κ : Fin c.blocks → ℝ≥0∞ := fun b => ENNReal.ofReal (C b) * (ENNReal.ofReal (P ^ (blockRank c b -
    (2 * blockSweeps c b + (compiledLayout c b).chunks.length))))⁻¹
  let F : (b : Fin c.blocks) → RawOf c b → ℝ≥0∞ := fun b a =>
    if Meets a (fun i => sweepEnd c Y (compiledLayout c b).sweeps[i])
      (fun j => firstValue c Y (.outer (compiledLayout c b).chunks[j].val)) then
        S13.normalizeOr (referenceCemetery _ _)
          (S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)) {a} else 0
  have hb : ∀ (r : (b : Fin c.blocks) → RawOf c b) b,
      S13.completionLaw (chartReferenceRecipe c b) P (r b) {rowsOf c Y e r b} *
        S13.firstLaw (chartReferenceRecipe c b) P {r b} ≤ κ b * F b (r b) := by
    intro r b
    have h1 := hpoint b P hP (r b) (rowsOf c Y e r b)
    by_cases h : rowsOf c Y e r b ∈
        localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) (r b)
    · rw [ite_eq_left h] at h1
      have h2 : F b (r b) = S13.firstLaw (chartReferenceRecipe c b) P {r b} :=
        ite_eq_left (meets_of_fiber hc b (r b) Y _ h)
      rw [h2]
      exact mul_le_mul' h1 le_rfl
    · rw [ite_eq_right h] at h1
      rw [le_antisymm h1 zero_le, zero_mul]
      exact zero_le
  calc _ ≤ ∑' r : (b : Fin c.blocks) → RawOf c b, ∏ b, (κ b * F b (r b)) :=
        ENNReal.tsum_le_tsum fun r => Finset.prod_le_prod fun b _ => hb r b
    _ = ∏ b, (κ b * ∑' a, F b a) := by
        rw [P562.tsum_fin_dependent_prod fun b a => κ b * F b a]
        exact Finset.prod_congr rfl fun b _ => ENNReal.tsum_mul_left
    _ ≤ ∏ b, (ENNReal.ofReal (C b * Real.exp 2 ^ (blockSweeps c b +
          (compiledLayout c b).chunks.length)) * (ENNReal.ofReal (blockScale c b P) *
          ∏ i : Fin (compiledLayout c b).sweeps.length,
            greenMass P (sweepEnd c Y (compiledLayout c b).sweeps[i]))) := by
        refine Finset.prod_le_prod fun b _ => ?_
        have h3 := first_meets (compiledLayout c b) hP (referenceCemetery _ _)
          (fun i => sweepEnd c Y (compiledLayout c b).sweeps[i])
          (fun j => firstValue c Y (.outer (compiledLayout c b).chunks[j].val))
        refine (mul_le_mul' le_rfl h3).trans ?_
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul' (block_order (completion_total hc hx hP.le b
          (referenceCemetery _ _)).1 (hC b) hP0 (peelingTime_pos hP)) le_rfl
    _ = _ := by
        rw [Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun b _ => by
          have := hC b; positivity]

end CriticalFK.P1302
