import CriticalFK.P1302Defs
import CriticalFK.P1117Final
import CriticalFK.P1116Main

/-! P1302: in a tube all Gaussian factors of the nuisance mass are bounded below, and the powers
of the envelope split into those of the blocks and of the normalizer. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

/-- The least Gaussian factor in the tube number K. -/
def floorFactor (K : ℝ) : ℝ := Real.exp (-(K + 1) ^ 2 / 2)

theorem floorFactor_pos (K : ℝ) : 0 < floorFactor K := Real.exp_pos _

/-- In a tube the raw weights are at most a constant times the full nuisance mass. -/
theorem words_le_mass {c : FiniteChartCode} {x : PalmSample} {P K : ℝ} {m : MosaicMarks}
    (hc : c.Separable) (hx : c.Realized x P m) (hP : 1 < P) (hK : 1 ≤ K)
    (hb : InBounds c K P x m) :
    ENNReal.ofReal (floorFactor K) ^ (c.key.schema.chunks + c.firsts + c.key.schema.sweeps) *
        nuisanceWords (rawChartKey c x P m).2 ≤
      nuisanceMass c P (rawChartKey c x P m).1 (rawChartKey c x P m).2 := by
  obtain ⟨-, hY, hT, -, he, -⟩ := hb
  obtain ⟨-, -, hf, hw⟩ := P1117.Gap4_of c x P m hc hx
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < F05.peelingTime P := by
    unfold F05.peelingTime
    have := Real.log_pos hP
    positivity
  have h1 : ENNReal.ofReal (floorFactor K) ^ c.key.schema.chunks ≤
      ∏ j, if c.chunkRetained j then (if (rawChartKey c x P m).2.1 j = 0 then 1 else 0) else
        ENNReal.ofReal (Real.exp (-((rawChartKey c x P m).2.1 j : ℝ) ^ 2 / (2 * P))) := by
    have : ENNReal.ofReal (floorFactor K) ^ c.key.schema.chunks =
        ∏ _j : Fin c.key.schema.chunks, ENNReal.ofReal (floorFactor K) := by simp
    rw [this]
    refine Finset.prod_le_prod fun j _ => ?_
    by_cases hj : c.chunkRetained j
    · simp only [hj, rawChartKey, ite_true]
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (K+1)]))
    · simp only [hj, rawChartKey, ite_false]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have := he j
      have h2 : ((chartCoordinates c.key x P m).e j : ℝ) ^ 2 ≤ K ^ 2 * P := by
        rw [← sq_abs]
        calc _ ≤ (K * Real.sqrt P) ^ 2 := by gcongr
          _ = _ := by rw [mul_pow, Real.sq_sqrt hP0.le]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
  have h2 : ENNReal.ofReal (floorFactor K) ^ c.firsts ≤ S13.fiberMass
      (completionFiber c (rawChartKey c x P m).1 (rawChartKey c x P m).2.1) P 1 0
        (rawChartKey c x P m).2.2.1 := by
    simp only [S13.fiberMass, hf, ite_true, S13.gaussianWeight]
    rw [← ENNReal.ofReal_pow (floorFactor_pos K).le, floorFactor, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : ∑ i, (((rawChartKey c x P m).2.2.1 i : ℝ) / P - (0 : Fin c.firsts → ℝ) i) ^ 2 ≤
        ∑ _i : Fin c.firsts, (K+1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hY i
      change (((chartCoordinates c.key x P m).Y i : ℝ) / P - 0) ^ 2 ≤ _
      rw [sub_zero, ← sq_abs, abs_div, abs_of_pos hP0]
      have : |((chartCoordinates c.key x P m).Y i : ℝ)| / P ≤ K + 1 := by
        rw [div_le_iff₀ hP0]; nlinarith
      gcongr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have h3 : ENNReal.ofReal (floorFactor K) ^ c.key.schema.sweeps *
      nuisanceWords (rawChartKey c x P m).2 ≤
      ∏ i, if c.sweepRetained i.val then (if (rawChartKey c x P m).2.2.2 i = [] then 1 else 0) else
        if wordEndpoint ((rawChartKey c x P m).2.2.2 i) =
          (firstValue c (rawChartKey c x P m).2.2.1 (.sweepLeft i),
            firstValue c (rawChartKey c x P m).2.2.1 (.sweepRight i))
        then S13.positiveCountMass (F05.peelingTime P) ((rawChartKey c x P m).2.2.2 i).length *
          (((rawChartKey c x P m).2.2.2 i).map fun z =>
            ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z)).prod else 0 := by
    have : ENNReal.ofReal (floorFactor K) ^ c.key.schema.sweeps =
        ∏ _j : Fin c.key.schema.sweeps, ENNReal.ofReal (floorFactor K) := by simp
    rw [this, nuisanceWords, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    by_cases hi : c.sweepRetained i.val
    · simp only [hi, rawChartKey, ite_true, mul_one]
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (K+1)]))
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_left (hw i hi)]
      refine mul_le_mul_left ?_ _
      have hl : ((rawChartKey c x P m).2.2.2 i).length = (chartCoordinates c.key x P m).elapsed i := by
        simp only [rawChartKey, hi, ite_false, List.length_map]
        exact P562.actualSweep_length c x P m hx i
      obtain ⟨t1, t2⟩ := hT i
      have hn : (chartCoordinates c.key x P m).elapsed i ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at t1
        have : 0 < F05.peelingTime P / K := by positivity
        linarith
      rw [hl, S13.positiveCountMass, ite_eq_right hn]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      set r : ℝ := ((chartCoordinates c.key x P m).elapsed i : ℝ) / F05.peelingTime P
      have r1 : 0 ≤ r := by positivity
      have r2 : r ≤ K := (div_le_iff₀ hT0).mpr t2
      nlinarith
  calc _ = (ENNReal.ofReal (floorFactor K) ^ c.key.schema.chunks *
        ENNReal.ofReal (floorFactor K) ^ c.firsts) *
          (ENNReal.ofReal (floorFactor K) ^ c.key.schema.sweeps *
            nuisanceWords (rawChartKey c x P m).2) := by ring
    _ ≤ _ := by
      unfold nuisanceMass
      exact mul_le_mul' (mul_le_mul' h1 h2) h3

theorem mem_layout {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ}
    (hi : i ∈ (compiledLayout c b).sweeps) : SlotRowQuery.left i ∈ c.rows[b] := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap] at hi
  obtain ⟨q, hq, he⟩ := hi
  have hq' : q = .left i := by cases q <;> simp_all
  exact hq' ▸ hq

/-- Sweeps are counted once: in one block, or free. -/
theorem sweeps_split {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hc : c.Separable) (hx : c.Realized x P m) :
    (c.key.schema.sweeps : ℤ) = ∑ b, (blockSweeps c b : ℤ) + freeSweeps c := by
  have h1 : ∀ b, blockSweeps c b =
      (Finset.univ.filter fun i : Fin c.key.schema.sweeps => i.val ∈ (compiledLayout c b).sweeps).card := by
    intro b
    have hn : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
    rw [blockSweeps, ← List.toFinset_card_of_nodup hn]
    symm
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
      fun i hi => ?_
    · simpa using hi
    · have hi := List.mem_toFinset.mp hi
      exact ⟨⟨i, P1116.layout_sweep_lt hx b hi⟩, by simpa using hi, rfl⟩
  have h2 : (Finset.univ.filter fun i : Fin c.key.schema.sweeps => c.sweepRetained i.val) =
      Finset.univ.biUnion fun b => Finset.univ.filter
        fun i : Fin c.key.schema.sweeps => i.val ∈ (compiledLayout c b).sweeps := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Iff.rfl
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c.key.schema.sweeps)))
    (fun i => c.sweepRetained i.val)
  rw [h2, Finset.card_biUnion] at h3
  · simp only [← h1, Finset.card_univ, Fintype.card_fin] at h3
    rw [← h3, freeSweeps]
    push_cast
    rfl
  · intro b _ b' _ hb
    refine Finset.disjoint_left.mpr fun i hi hi' => hb ?_
    exact P1118.sweep_owner hc (mem_layout (by simpa using hi)) (mem_layout (by simpa using hi'))

theorem prod_zpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ b ∈ s, a ^ f b = a ^ ∑ b ∈ s, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]

theorem peelingTime_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  unfold F05.peelingTime
  have := Real.log_pos hP
  positivity

/-- Powers of the envelope. -/
theorem scale_split {c : FiniteChartCode} {P : ℝ} (hP : 1 < P)
    (hs : (c.key.schema.sweeps : ℤ) = ∑ b, (blockSweeps c b : ℤ) + freeSweeps c) :
    envScale c P * nuisanceScale c P = ∏ b, blockScale c b P := by
  have hP0 : P ≠ 0 := by linarith
  have hT := (peelingTime_pos hP).ne'
  have hr : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [envScale, nuisanceScale, blockScale]
  rw [Finset.prod_mul_distrib, prod_zpow_sum _ hT, prod_zpow_sum _ hP0]
  have e1 : ∑ b, -(blockSweeps c b : ℤ) = -(c.key.schema.sweeps : ℤ) + freeSweeps c := by
    rw [Finset.sum_neg_distrib, hs]; ring
  have e2 : ∑ b, (2 * (blockSweeps c b : ℤ) - blockRank c b) =
      (2 * (c.key.schema.sweeps : ℤ) - c.firsts) +
        ((c.firsts : ℤ) - (∑ b, (blockRank c b : ℤ)) - 2 * freeSweeps c) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]; ring
  rw [e1, e2, zpow_add₀ hT, zpow_add₀ hP0]
  have e3 : Real.sqrt P ^ (-(freeChunks c : ℤ)) * Real.sqrt P ^ (freeChunks c : ℤ) = 1 := by
    rw [← zpow_add₀ hr]; simp
  linear_combination (F05.peelingTime P ^ (-(c.key.schema.sweeps : ℤ)) *
    P ^ (2 * (c.key.schema.sweeps : ℤ) - c.firsts) * F05.peelingTime P ^ (freeSweeps c : ℤ) *
    P ^ ((c.firsts : ℤ) - (∑ b, (blockRank c b : ℤ)) - 2 * freeSweeps c)) * e3

end CriticalFK.P1302
