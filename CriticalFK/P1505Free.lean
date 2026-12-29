import CriticalFK.P1431Total

/-! A long nuisance sweep, or one with a large endpoint, gains a factor exp(-A/2) in the free
nuisance mass, against wider Gaussian weights whose free sum has the same order. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1505
open I01 P1298 P1431

/-- Duration and scaled endpoints of a word. -/
def wordSize (P : ℝ) (w : List S08.RawMove) : ℝ :=
  max ((w.length : ℝ) / F05.peelingTime P)
    (max |((wordEndpoint w).1 : ℝ) / P| |((wordEndpoint w).2 : ℝ) / P|)

/-- Exponential majorant of the count weight. -/
def wideCount (T : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp 2 * Real.exp (-((n : ℝ) / (2 * T))))

def wideWord (c : FiniteChartCode) (P : ℝ) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) (w : List S08.RawMove) : ℝ≥0∞ :=
  if c.sweepRetained i.val then (if w = [] then 1 else 0) else
    if wordEndpoint w = (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i)) then
      wideCount (F05.peelingTime P) w.length * P1297.rawWordWeight w else 0

def gauss {D : ℕ} (s : ℝ) (Y : Fin D → ℤ) : ℝ≥0∞ :=
  ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / s) ^ 2 / 2))

def chunkWeight (c : FiniteChartCode) (P : ℝ) (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ :=
  ∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))

/-- The free mass with wider weights. -/
def wideMass (c : FiniteChartCode) (P : ℝ) (n : NuisanceStage c) : ℝ≥0∞ :=
  chunkWeight c P n.1 * gauss (2 * P) n.2.1 * ∏ i, wideWord c P n.2.1 i (n.2.2 i)

theorem free_eq (c : FiniteChartCode) (P : ℝ) (n : NuisanceStage c) :
    freeMass c P n = chunkWeight c P n.1 * gauss P n.2.1 *
      ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i) := by
  have e3 : S13.gaussianWeight P 1 0 n.2.1 = gauss P n.2.1 := by
    rw [P309.gaussianWeight_prod]
    exact Finset.prod_congr rfl fun k _ => by simp
  rw [freeMass, e3]
  rfl

theorem prod_gain {ι : Type*} [Fintype ι] (f g : ι → ℝ≥0∞) (h : ∀ j, f j ≤ g j) (i : ι)
    (η : ℝ≥0∞) (hi : f i ≤ η * g i) : ∏ j, f j ≤ η * ∏ j, g j := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ i), ← mul_assoc]
  exact mul_le_mul' hi (Finset.prod_le_prod fun j _ => h j)

theorem count_wide (T : ℝ) (hT : 0 < T) (n : ℕ) : S13.positiveCountMass T n ≤ wideCount T n := by
  unfold S13.positiveCountMass wideCount
  split_ifs
  · exact zero_le
  · rw [← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : (n : ℝ) / (2 * T) = (n : ℝ) / T / 2 := by field_simp
    have h2 : 0 ≤ (n : ℝ) / T := by positivity
    rw [h1]
    nlinarith [sq_nonneg ((n : ℝ) / T - 2)]

theorem count_gain (T : ℝ) (n : ℕ) (A : ℝ) (hA : A < (n : ℝ) / T) :
    S13.positiveCountMass T n ≤ ENNReal.ofReal (Real.exp (-A / 2)) * wideCount T n := by
  unfold S13.positiveCountMass wideCount
  split_ifs
  · exact zero_le
  · rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : (n : ℝ) / (2 * T) = (n : ℝ) / T / 2 := by
      rw [div_div, mul_comm]
    rw [h1]
    nlinarith [sq_nonneg ((n : ℝ) / T - 2)]

theorem half_div (y P : ℝ) : y / (2 * P) = y / P / 2 := by rw [div_div, mul_comm]

theorem gauss_wide {D : ℕ} (P : ℝ) (Y : Fin D → ℤ) : gauss P Y ≤ gauss (2 * P) Y := by
  refine Finset.prod_le_prod fun k _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [half_div]
  nlinarith [sq_nonneg ((Y k : ℝ) / P)]

theorem gauss_gain {D : ℕ} (P : ℝ) (Y : Fin D → ℤ) (k : Fin D) (A : ℝ) (hA : 2 ≤ A)
    (h : A < |(Y k : ℝ) / P|) :
    gauss P Y ≤ ENNReal.ofReal (Real.exp (-A / 2)) * gauss (2 * P) Y := by
  refine prod_gain _ _ (fun k => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) k _ ?_
  · rw [half_div]
    nlinarith [sq_nonneg ((Y k : ℝ) / P)]
  · rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, half_div]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : A * A ≤ ((Y k : ℝ) / P) ^ 2 := by
      rw [← sq_abs]; nlinarith
    nlinarith

theorem word_wide (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) (w : List S08.RawMove) :
    P1297.sweepWordMass c P Y i w ≤ wideWord c P Y i w := by
  unfold P1297.sweepWordMass wideWord
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact mul_le_mul_left (count_wide _ (peelingTime_pos hP) _) _
  · exact le_rfl

/-- **The gain.** -/
theorem free_gain (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (i : FreeSweep c) (A : ℝ)
    (hA : 2 ≤ A) (n : NuisanceStage c) (h : A < wordSize P (n.2.2 i.1)) :
    freeMass c P n ≤ ENNReal.ofReal (Real.exp (-A / 2)) * wideMass c P n := by
  obtain ⟨φ, -, hv⟩ := sweep_coordinates c
  rw [free_eq, wideMass]
  have hw := fun j => word_wide c P hP n.2.1 j (n.2.2 j)
  by_cases he : wordEndpoint (n.2.2 i.1) =
      (firstValue c n.2.1 (.sweepLeft i.1), firstValue c n.2.1 (.sweepRight i.1))
  swap
  · have h0 : P1297.sweepWordMass c P n.2.1 i.1 (n.2.2 i.1) = 0 := by
      rw [P1297.sweepWordMass, ite_eq_right i.2, ite_eq_right he]
    rw [Finset.prod_eq_zero (Finset.mem_univ i.1) h0, mul_zero]
    exact zero_le
  have hg : ∀ k, A < |(n.2.1 k : ℝ) / P| → chunkWeight c P n.1 * gauss P n.2.1 *
      ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i) ≤ ENNReal.ofReal (Real.exp (-A / 2)) *
        (chunkWeight c P n.1 * gauss (2 * P) n.2.1 * ∏ i, wideWord c P n.2.1 i (n.2.2 i)) := by
    intro k hk
    refine (mul_le_mul' (mul_le_mul_right (gauss_gain P n.2.1 k A hA hk) _)
      (Finset.prod_le_prod fun j _ => hw j)).trans (le_of_eq (by ring))
  rcases lt_max_iff.1 h with h | h
  · have h1 : P1297.sweepWordMass c P n.2.1 i.1 (n.2.2 i.1) ≤
        ENNReal.ofReal (Real.exp (-A / 2)) * wideWord c P n.2.1 i.1 (n.2.2 i.1) := by
      rw [P1297.sweepWordMass, wideWord, ite_eq_right i.2, ite_eq_right i.2, ite_eq_left he,
        ite_eq_left he, ← mul_assoc]
      exact mul_le_mul_left (count_gain _ _ A h) _
    refine (mul_le_mul' (mul_le_mul_right (gauss_wide P n.2.1) _)
      (prod_gain _ _ hw i.1 _ h1)).trans (le_of_eq (by ring))
  · rw [he] at h
    rcases lt_max_iff.1 h with h | h
    · exact hg _ (by rw [← (hv n.2.1 i).1]; exact h)
    · exact hg _ (by rw [← (hv n.2.1 i).2]; exact h)

theorem wideCount_sum (T : ℝ) (hT : 1 < T) :
    ∑' n : ℕ, wideCount T n ≤ ENNReal.ofReal (4 * Real.exp 2 * T) := by
  have h : ENNReal.ofReal (4 * Real.exp 2 * T) =
      ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (2 * (2 * T)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [h]
  refine le_trans ?_ (mul_le_mul_right (exp_sum (2 * T) (by linarith)) _)
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => le_of_eq (ENNReal.ofReal_mul (by positivity))

/-- The free sum of the wide weights. -/
theorem wide_sum (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) :
    ∑' n : NuisanceStage c, wideMass c P n ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * (2 * P)) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          ENNReal.ofReal (4 * Real.exp 2 * F05.peelingTime P) ^ Fintype.card (FreeSweep c)) := by
  set T := F05.peelingTime P with hTdef
  have hT : 1 < T := one_lt_peeling hP
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  let g (_ : FreeSweep c) (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then wideCount T w.length * P1297.rawWordWeight w else 0
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, wideWord c P Y i (w i)) ≤ ∏ i : FreeSweep c, g i (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) => wideWord c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      simp only [wideWord, h2, ite_true, tsum_ite_eq, le_refl]
    · rw [wideWord, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
  have e5 : ∀ i : FreeSweep c, ∑' z, g i z ≤ ENNReal.ofReal (4 * Real.exp 2 * T) := by
    intro i
    refine le_trans (le_of_eq ?_) (wideCount_sum T hT)
    simp only [g]
    rw [ENNReal.tsum_comm, ← word_sum]
    refine tsum_congr fun w => ?_
    rw [tsum_ite_eq']
  have e6 : ∏ i, ∑' z, g i z ≤
      ENNReal.ofReal (4 * Real.exp 2 * T) ^ Fintype.card (FreeSweep c) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod fun i _ => e5 i
  have e1 : ∀ n : NuisanceStage c, wideMass c P n = chunkWeight c P n.1 *
      (gauss (2 * P) n.2.1 * ∏ i, wideWord c P n.2.1 i (n.2.2 i)) := fun n => mul_assoc _ _ _
  rw [tsum_congr e1, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine mul_le_mul' (chunk_free_sum c P hP) ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  exact (paired_sum φ hφ (2 * P) (by linarith) g).trans (mul_le_mul_right e6 _)

end CriticalFK.P1505
