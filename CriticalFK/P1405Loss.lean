import CriticalFK.P1431
import CriticalFK.P1430Density
import CriticalFK.P1427

/-! The scaled completion mass which the duration cutoff removes is small on average over the
blocks: short AND long durations. The two sums are those of P1431 with a general event. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1405
open I01 P1298 P1431

/-- Scaled mass of the completions whose sweep number i has a length in the event p. -/
def eventTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (i : Fin c.key.schema.sweeps) (p : ℕ → Prop) : ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c,
    if p (n.2.2 i).length then nuisanceMass c P a n else 0

/-- `P1431.free_sum` with a general event for the length of one sweep. -/
theorem free_sum (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (i₀ : FreeSweep c)
    (p : ℕ → Prop) (δ : ℝ) (hδ : ∑' n : ℕ, (if p n then
      S13.positiveCountMass (F05.peelingTime P) n else 0) ≤ ENNReal.ofReal (δ * F05.peelingTime P)) :
    ∑' n : NuisanceStage c, (if p (n.2.2 i₀.1).length then
        freeMass c P n else 0) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          (ENNReal.ofReal (δ * F05.peelingTime P) *
            ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^
              (Fintype.card (FreeSweep c) - 1))) := by
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  let r (i : Fin c.key.schema.sweeps) (m : ℕ) : ℝ≥0∞ :=
    if i = i₀.1 then (if p m then 1 else 0) else 1
  let g (i : FreeSweep c) (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then
      r i.1 w.length * S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0
  let ch (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j,
        (if c.chunkRetained j then (if e j = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P))))
  let γ : (Y : F07.IntVec c.firsts) → ℝ≥0∞ :=
    fun Y => ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / P) ^ 2 / 2))
  have e1 : ∀ n : NuisanceStage c, (if p (n.2.2 i₀.1).length then
      freeMass c P n else 0) = ch n.1 * (γ n.2.1 *
        ∏ i, r i (n.2.2 i).length * P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) := by
    intro n
    have e2 : ∏ i, r i (n.2.2 i).length = if p (n.2.2 i₀.1).length then 1 else 0 := by
      simp only [r]
      rw [Finset.prod_ite_eq' Finset.univ i₀.1
        (fun i => if p (n.2.2 i).length then (1:ℝ≥0∞) else 0),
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
  have e6 : ∏ i, ∑' z, g i z ≤ ENNReal.ofReal (δ * T) *
      ENNReal.ofReal (2 * Real.exp 2 * T) ^ (Fintype.card (FreeSweep c) - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    refine mul_le_mul' ?_ ?_
    · rw [e5]
      simp only [r, ite_true, ite_mul, one_mul, zero_mul]
      exact hδ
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

/-- Mean of the scaled mass of one event over blocks whose retained durations are long. -/
theorem loss_mean (c : FiniteChartCode) (hc : c.Separable) (δ' C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ' * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (i₀ : FreeSweep c) (p : ℕ → Prop) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ∑' n : ℕ, (if p n then
      S13.positiveCountMass (F05.peelingTime P) n else 0) ≤ ENNReal.ofReal (δ * F05.peelingTime P)) :
    ∫⁻ a in longBlocks c δ' P, eventTotal c P a i₀.1 p
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤ ENNReal.ofReal (meanConst c C * δ) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (n : NuisanceStage c) : ℝ≥0∞ :=
    if p (n.2.2 i₀.1).length then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ' P,
      (if p (n.2.2 i₀.1).length then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if p (n.2.2 i₀.1).length then
        nuisanceMass c P a n else 0) = S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ' C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ' P, eventTotal c P a i₀.1 p ∂μ ≤
      completionScale c P * ((∑' n, sh n) * κ) := by
    unfold eventTotal
    rw [lintegral_const_mul _ (measurable_of_countable _),
      lintegral_tsum fun n => (measurable_of_countable _).aemeasurable, ← ENNReal.tsum_mul_right]
    exact mul_le_mul_right (ENNReal.tsum_le_tsum h1) _
  have h3 : κ = ENNReal.ofReal (C ^ c.blocks *
      (P ^ ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
    rw [hκ, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  obtain ⟨φ, hφ, -⟩ := sweep_coordinates c
  have hD : 2 * Fintype.card (FreeSweep c) ≤ c.firsts := by
    have := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hs : 1 ≤ Fintype.card (FreeSweep c) := Fintype.card_pos_iff.2 ⟨i₀⟩
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (free_sum c P hP i₀ p δ hδ) _) _).trans ?_)
  rw [h3, completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (powers_cancel P T (Real.sqrt P) (4 * Real.exp 1)
    (2 * Real.exp 2) δ (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity) hδ0.le
    (by positivity) _ _ _ _ _ hs hD (rank_le c))

/-- Lengths which the cutoff number m touches. -/
def touched (m : ℕ) (T : ℝ) (n : ℕ) : Prop :=
  (n : ℝ) < 2 / ((m : ℝ) + 1) * T ∨ ((m : ℝ) + 1) * T < n

theorem count_long (T M : ℝ) (hT : 1 ≤ T) :
    ∑' n : ℕ, (if M * T < n then S13.positiveCountMass T n else 0) ≤
      ENNReal.ofReal (4 * Real.exp (3 / 2) * Real.exp (-M / 2) * T) := by
  have hT0 : 0 < T := by linarith
  have h : ENNReal.ofReal (4 * Real.exp (3 / 2) * Real.exp (-M / 2) * T) =
      ENNReal.ofReal (Real.exp (3 / 2) * Real.exp (-M / 2)) * ENNReal.ofReal (2 * (2 * T)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [h]
  refine le_trans ?_ (mul_le_mul_right (exp_sum (2 * T) (by linarith)) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs with hn
  · unfold S13.positiveCountMass
    split_ifs
    · exact zero_le
    · rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : M < (n : ℝ) / T := (lt_div_iff₀ hT0).2 hn
      have h2 : (n : ℝ) / (2 * T) = (n : ℝ) / T / 2 := by field_simp
      rw [h2]
      nlinarith [sq_nonneg ((n : ℝ) / T - 2)]
  · exact zero_le

theorem count_touched (T : ℝ) (hT : 1 ≤ T) (m : ℕ) :
    ∑' n : ℕ, (if touched m T n then S13.positiveCountMass T n else 0) ≤
      ENNReal.ofReal ((2 + 8 * Real.exp (3 / 2)) / ((m : ℝ) + 1) * T) := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have h1 : ∀ n : ℕ, (if touched m T n then S13.positiveCountMass T n else 0) ≤
      (if (n : ℝ) < 2 / ((m : ℝ) + 1) * T then S13.positiveCountMass T n else 0) +
        (if ((m : ℝ) + 1) * T < n then S13.positiveCountMass T n else 0) := by
    intro n
    by_cases h : touched m T n
    · rw [ite_eq_left h]
      rcases h with h | h
      · rw [ite_eq_left h]; exact le_self_add
      · rw [ite_eq_left h]; exact le_add_self
    · rw [ite_eq_right h]; exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add]
  refine (add_le_add (count_short T _ (by positivity)) (count_long T _ hT)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (-((m : ℝ) + 1) / 2) ≤ 2 / ((m : ℝ) + 1) := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp (((m : ℝ) + 1) / 2)]
  calc _ ≤ 2 / ((m : ℝ) + 1) * T + 4 * Real.exp (3 / 2) * (2 / ((m : ℝ) + 1)) * T := by gcongr
    _ = _ := by field_simp; ring

/-- **The cutoff costs little** outside a small set of blocks. -/
theorem loss_small (c : FiniteChartCode) (hc : c.Separable) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (P₀ : ℝ), ∀ m ≥ M, ∀ P ≥ P₀, 1 < P →
      (Measure.pi fun b => referenceBlockLaw c b P)
        {a | ENNReal.ofReal ε ≤ eventTotal c P a i (touched m (F05.peelingTime P))} ≤
          ENNReal.ofReal ε := by
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  set A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ' := ε / (2 * (A₀ + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C, P₀, hd⟩ := P1430.Gap5_of P1427.Gap2_of c hc δ' hδ'
  set A := meanConst c |C|
  have hA : 0 ≤ A := by simp only [A, meanConst]; positivity
  set E := 2 + 8 * Real.exp (3 / 2)
  have hE : 0 < E := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * A * E / ε ^ 2)
  refine ⟨M, P₀, fun m hm P hP₀ hP => ?_⟩
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  let δ := E / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have := fun b => blockLaw_probability c b P
  have hP0 : 0 < P := by linarith
  have hmean := loss_mean c hc δ' |C| P (abs_nonneg C) hP (fun b o n d =>
    (hd P hP₀ hP b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) ⟨i, hi⟩
      (touched m (F05.peelingTime P)) δ hδ (count_touched _ (one_lt_peeling hP).le m)
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  let W : Set (BlockAtoms c) :=
    {a | ENNReal.ofReal ε ≤ eventTotal c P a i (touched m (F05.peelingTime P))}
  have hW : MeasurableSet W := (Set.to_countable _).measurableSet
  have h1 : μ (W ∩ longBlocks c δ' P) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← Measure.restrict_apply hW]
    refine (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
      (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hmean _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hε]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hε]
    have h2 : 2 * A * E / ε ^ 2 ≤ (m : ℝ) + 1 :=
      hM.trans ((Nat.cast_le.2 hm).trans (by linarith))
    rw [div_le_iff₀ (by positivity)] at h2
    simp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ hm1]
    nlinarith
  have h2 : μ (longBlocks c δ' P)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    refine (short_blocks c P hP δ' hδ').trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : sweepTotal c * (2 * Real.exp 1 * δ') = A₀ / (A₀ + 1) * (ε / 2) := by
      simp only [δ', A₀]; field_simp
    have h3 : A₀ / (A₀ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [h2]
    nlinarith
  change μ W ≤ _
  calc μ W ≤ μ (W ∩ longBlocks c δ' P ∪ (longBlocks c δ' P)ᶜ) := measure_mono fun a ha => by
        by_cases h : a ∈ longBlocks c δ' P
        · exact .inl ⟨ha, h⟩
        · exact .inr h
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P1405
