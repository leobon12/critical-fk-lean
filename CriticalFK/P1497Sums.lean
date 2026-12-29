import CriticalFK.P1431Total

/-! The free sum over all nuisance variables, with one large nuisance discrepancy. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1497
open I01 P1298 P1431

/-- Weight of all nuisance discrepancies. -/
def chunkWeight (c : FiniteChartCode) (P : ℝ) (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ :=
  ∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))

/-- A large discrepancy costs a Gaussian factor, at the price of the double variance.
A retained discrepancy is zero, so both sides vanish. -/
theorem chunkWeight_tail (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (R : ℝ) (hR : 0 ≤ R)
    (j₀ : Fin c.key.schema.chunks) (e : F07.IntVec c.key.schema.chunks)
    (he : R < |(e j₀ : ℝ) / Real.sqrt P|) :
    chunkWeight c P e ≤ ENNReal.ofReal (Real.exp (-R ^ 2 / 4)) * chunkWeight c (2 * P) e := by
  have hP0 : 0 < P := by linarith
  unfold chunkWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase (a := j₀) _ (fun j => if c.chunkRetained j then
      (if e j = 0 then (1 : ℝ≥0∞) else 0) else
      ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * (2 * P))))) (Finset.mem_univ j₀),
    ← mul_assoc]
  refine mul_le_mul' ?_ (Finset.prod_le_prod fun j _ => ?_)
  · by_cases h : c.chunkRetained j₀
    · have h0 : e j₀ ≠ 0 := by
        intro h0
        rw [h0] at he
        simp only [Int.cast_zero, zero_div, abs_zero] at he
        linarith
      simp [h, h0]
    · simp only [h, ite_false]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : R ^ 2 ≤ (e j₀ : ℝ) ^ 2 / P := by
        have h2 : R ^ 2 ≤ |(e j₀ : ℝ) / Real.sqrt P| ^ 2 := pow_le_pow_left₀ hR he.le 2
        rwa [sq_abs, div_pow, Real.sq_sqrt hP0.le] at h2
      have h3 : -(e j₀ : ℝ) ^ 2 / (2 * P) = -((e j₀ : ℝ) ^ 2 / P) / 2 := by field_simp
      have h4 : -(e j₀ : ℝ) ^ 2 / (2 * (2 * P)) = -((e j₀ : ℝ) ^ 2 / P) / 4 := by
        field_simp; ring
      rw [h3, h4]
      linarith
  · split_ifs
    · exact le_rfl
    · exact le_rfl
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))

/-- The sum over integers and words, without the completion equations. -/
theorem rest_sum (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) :
    ∑' u : F07.IntVec c.firsts × (Fin c.key.schema.sweeps → List S08.RawMove),
        S13.gaussianWeight P 1 0 u.1 * ∏ i, P1297.sweepWordMass c P u.1 i (u.2 i) ≤
      ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
        ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^ Fintype.card (FreeSweep c) := by
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  let g (_ : FreeSweep c) (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0
  have e3 : ∀ Y : F07.IntVec c.firsts, S13.gaussianWeight P 1 0 Y =
      ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / P) ^ 2 / 2)) := by
    intro Y
    rw [P309.gaussianWeight_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, g i (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) => P1297.sweepWordMass c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      simp only [P1297.sweepWordMass, h2, ite_true, tsum_ite_eq, le_refl]
    · rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
  have e5 : ∀ i : FreeSweep c, ∑' z, g i z ≤ ENNReal.ofReal (2 * Real.exp 2 * T) := by
    intro i
    simp only [g]
    rw [ENNReal.tsum_comm]
    simp only [tsum_ite_eq']
    rw [word_sum]
    exact count_upper T hT.le
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  simp only [e3]
  refine (paired_sum φ hφ P hP.le g).trans (mul_le_mul_right ?_ _)
  refine (Finset.prod_le_prod fun i _ => e5 i).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ]

/-- **The free sum with a large discrepancy.** -/
theorem free_tail (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (R : ℝ) (hR : 0 ≤ R)
    (j₀ : Fin c.key.schema.chunks) :
    ∑' n : NuisanceStage c, (if R < |(n.1 j₀ : ℝ) / Real.sqrt P| then freeMass c P n else 0) ≤
      ENNReal.ofReal (Real.exp (-R ^ 2 / 4)) *
        ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt (2 * P)) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^ Fintype.card (FreeSweep c)) := by
  let G (u : F07.IntVec c.firsts × (Fin c.key.schema.sweeps → List S08.RawMove)) : ℝ≥0∞ :=
    S13.gaussianWeight P 1 0 u.1 * ∏ i, P1297.sweepWordMass c P u.1 i (u.2 i)
  have h1 : ∀ n : NuisanceStage c,
      (if R < |(n.1 j₀ : ℝ) / Real.sqrt P| then freeMass c P n else 0) ≤
        ENNReal.ofReal (Real.exp (-R ^ 2 / 4)) * chunkWeight c (2 * P) n.1 * G n.2 := by
    intro n
    split_ifs with h
    · have e : freeMass c P n = chunkWeight c P n.1 * G n.2 := mul_assoc _ _ _
      rw [e]
      exact mul_le_mul_left (chunkWeight_tail c P hP R hR j₀ n.1 h) _
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  exact mul_le_mul' (mul_le_mul_right (chunk_free_sum c (2 * P) (by linarith)) _)
    (rest_sum c P hP)

end CriticalFK.P1497
