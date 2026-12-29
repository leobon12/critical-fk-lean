import CriticalFK.P1431

/-! The free sum over all nuisance variables, when the length of one sweep lies in a set E which
carries few counts. Short and long durations are treated together. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1509
open I01 P1298 P1431

/-- The lengths in E carry at most the count mass η·T_P. -/
def FewCounts (E : ℕ → Prop) (η P : ℝ) : Prop :=
  ∑' n : ℕ, (if E n then S13.positiveCountMass (F05.peelingTime P) n else 0) ≤
    ENNReal.ofReal (η * F05.peelingTime P)

theorem count_long (T R : ℝ) (hT : 1 ≤ T) :
    ∑' n : ℕ, (if R * T < (n : ℝ) then S13.positiveCountMass T n else 0) ≤
      ENNReal.ofReal (2 * Real.exp (4 - R) * T) := by
  have hT0 : 0 < T := by linarith
  have h : ENNReal.ofReal (2 * Real.exp (4 - R) * T) =
      ENNReal.ofReal (Real.exp (4 - R)) * ENNReal.ofReal (2 * T) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [h]
  refine le_trans ?_ (mul_le_mul_right (exp_sum T hT) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs with hn
  · rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    unfold S13.positiveCountMass
    split_ifs
    · exact zero_le
    · have h1 : R < (n : ℝ) / T := (lt_div_iff₀ hT0).2 hn
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ((n : ℝ) / T - 3)]))
  · exact zero_le

/-- Lengths outside [δ T_P, R T_P]. -/
theorem few_outside (P : ℝ) (hP : 1 < P) (δ R : ℝ) (hδ : 0 ≤ δ) :
    FewCounts (fun n => (n : ℝ) < δ * F05.peelingTime P ∨ R * F05.peelingTime P < (n : ℝ))
      (δ + 2 * Real.exp (4 - R)) P := by
  have hT : 1 < F05.peelingTime P := one_lt_peeling hP
  unfold FewCounts
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add (count_short (F05.peelingTime P) _ (by positivity))
    (count_long (F05.peelingTime P) R hT.le))
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases h1 : (n : ℝ) < δ * F05.peelingTime P
  · simp only [h1, true_or, ite_true]; exact le_self_add
  · simp only [h1, false_or, ite_false, zero_add, le_refl]

/-- The free sum with one sweep whose length lies in E. -/
theorem free_sum (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (i₀ : FreeSweep c)
    (E : ℕ → Prop) (η : ℝ) (hE : FewCounts E η P) :
    ∑' n : NuisanceStage c, (if E (n.2.2 i₀.1).length then
        freeMass c P n else 0) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          (ENNReal.ofReal (η * F05.peelingTime P) *
            ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^
              (Fintype.card (FreeSweep c) - 1))) := by
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  let r (i : Fin c.key.schema.sweeps) (m : ℕ) : ℝ≥0∞ :=
    if i = i₀.1 then (if E m then 1 else 0) else 1
  let g (i : FreeSweep c) (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then
      r i.1 w.length * S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0
  let ch (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j,
        (if c.chunkRetained j then (if e j = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P))))
  let γ : (Y : F07.IntVec c.firsts) → ℝ≥0∞ :=
    fun Y => ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / P) ^ 2 / 2))
  have e1 : ∀ n : NuisanceStage c, (if E (n.2.2 i₀.1).length then
      freeMass c P n else 0) = ch n.1 * (γ n.2.1 *
        ∏ i, r i (n.2.2 i).length * P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) := by
    intro n
    have e2 : ∏ i, r i (n.2.2 i).length = if E (n.2.2 i₀.1).length then 1 else 0 := by
      simp only [r]
      rw [Finset.prod_ite_eq' Finset.univ i₀.1
        (fun i => if E (n.2.2 i).length then (1:ℝ≥0∞) else 0),
        ite_eq_left (Finset.mem_univ _)]
    have e3 : S13.gaussianWeight P 1 0 n.2.1 = γ n.2.1 := by
      rw [P309.gaussianWeight_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp
    rw [Finset.prod_mul_distrib, e2, freeMass, e3]
    split_ifs
    · rw [one_mul]; exact mul_assoc _ _ _
    · simp
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, r i (w i).length * P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, g i (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) =>
      r i w.length * P1297.sweepWordMass c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      have h3 : i.1 ≠ i₀.1 := fun h => i₀.2 (h ▸ h2)
      simp only [P1297.sweepWordMass, h2, ite_true, r, h3, ite_false, one_mul, tsum_ite_eq, le_refl]
    · rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
      split_ifs
      · exact (mul_assoc _ _ _).symm
      · exact mul_zero _
  have e5 : ∀ i : FreeSweep c, ∑' z, g i z = ∑' m, r i.1 m * S13.positiveCountMass T m := by
    intro i
    simp only [g]
    rw [ENNReal.tsum_comm, ← word_sum]
    refine tsum_congr fun w => ?_
    rw [tsum_ite_eq']
  have e6 : ∏ i, ∑' z, g i z ≤ ENNReal.ofReal (η * T) *
      ENNReal.ofReal (2 * Real.exp 2 * T) ^ (Fintype.card (FreeSweep c) - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    refine mul_le_mul' ?_ ?_
    · rw [e5]
      simp only [r, ite_true, ite_mul, one_mul, zero_mul]
      exact hE
    · rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i₀),
        ← Finset.prod_const]
      refine Finset.prod_le_prod fun i hi => ?_
      have h3 : i.1 ≠ i₀.1 := fun h => Finset.ne_of_mem_erase hi (Subtype.ext h)
      rw [e5]
      simp only [r, h3, ite_false, one_mul]
      exact count_upper T hT.le
  rw [tsum_congr e1, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine mul_le_mul' (chunk_free_sum c P hP) ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  exact (paired_sum φ hφ P hP.le g).trans (mul_le_mul_right e6 _)

end CriticalFK.P1509
