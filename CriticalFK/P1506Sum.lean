import CriticalFK.P1431

/-! The free nuisance sum and the mean of the scaled mass, for an arbitrary event of raw words
in one free sweep: only the free count mass of the event enters. The proofs follow
`P1431.free_sum` and `P1431.short_mean`, where the event is a short length. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1506
open I01 P1298 P1431

/-- Scaled mass of the completions whose sweep number i lies in E. -/
def eventTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (i : Fin c.key.schema.sweeps) (E : Set (List S08.RawMove)) : ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c,
    if n.2.2 i ∈ E then nuisanceMass c P a n else 0

/-- The free sum with an event of words in one sweep (compare `P1431.free_sum`). -/
theorem event_free (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (i₀ : FreeSweep c)
    (δ : ℝ) (E : Set (List S08.RawMove))
    (hE : ∑' w : List S08.RawMove, (if w ∈ E then
      S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w else 0) ≤
        ENNReal.ofReal (δ * F05.peelingTime P)) :
    ∑' n : NuisanceStage c, (if n.2.2 i₀.1 ∈ E then
        freeMass c P n else 0) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          (ENNReal.ofReal (δ * F05.peelingTime P) *
            ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^
              (Fintype.card (FreeSweep c) - 1))) := by
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  let r (i : Fin c.key.schema.sweeps) (m : List S08.RawMove) : ℝ≥0∞ :=
    if i = i₀.1 then (if m ∈ E then 1 else 0) else 1
  let g (i : FreeSweep c) (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then
      r i.1 w * S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0
  let ch (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j,
        (if c.chunkRetained j then (if e j = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P))))
  let γ : (Y : F07.IntVec c.firsts) → ℝ≥0∞ :=
    fun Y => ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / P) ^ 2 / 2))
  have e1 : ∀ n : NuisanceStage c, (if n.2.2 i₀.1 ∈ E then
      freeMass c P n else 0) = ch n.1 * (γ n.2.1 *
        ∏ i, r i (n.2.2 i) * P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) := by
    intro n
    have e2 : ∏ i, r i (n.2.2 i) = if n.2.2 i₀.1 ∈ E then 1 else 0 := by
      simp only [r]
      rw [Finset.prod_ite_eq' Finset.univ i₀.1
        (fun i => if n.2.2 i ∈ E then (1:ℝ≥0∞) else 0),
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
      ∏ i, r i (w i) * P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, g i (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) =>
      r i w * P1297.sweepWordMass c P Y i w,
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
  have e5 : ∀ i : FreeSweep c, ∑' z, g i z = ∑' w : List S08.RawMove,
      r i.1 w * S13.positiveCountMass T w.length * P1297.rawWordWeight w := by
    intro i
    simp only [g]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun w => ?_
    rw [tsum_ite_eq']
  have e6 : ∏ i, ∑' z, g i z ≤ ENNReal.ofReal (δ * T) *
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
      rw [word_sum]
      exact count_upper T hT.le
  rw [tsum_congr e1, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine mul_le_mul' (chunk_free_sum c P hP) ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  exact (paired_sum φ hφ P hP.le g).trans (mul_le_mul_right e6 _)

/-- Mean of the scaled mass of the event over blocks whose retained durations are long. -/
theorem event_mean (c : FiniteChartCode) (hc : c.Separable) (δ' C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ' * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (i₀ : FreeSweep c) (δ : ℝ) (hδ : 0 < δ) (E : Set (List S08.RawMove))
    (hE : ∑' w : List S08.RawMove, (if w ∈ E then
      S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w else 0) ≤
        ENNReal.ofReal (δ * F05.peelingTime P)) :
    ∫⁻ a in longBlocks c δ' P, eventTotal c P a i₀.1 E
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
    if n.2.2 i₀.1 ∈ E then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ' P,
      (if n.2.2 i₀.1 ∈ E then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if n.2.2 i₀.1 ∈ E then
        nuisanceMass c P a n else 0) = S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ' C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ' P, eventTotal c P a i₀.1 E ∂μ ≤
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
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (event_free c P hP i₀ δ E hE) _) _).trans ?_)
  rw [h3, completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (powers_cancel P T (Real.sqrt P) (4 * Real.exp 1)
    (2 * Real.exp 2) δ (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity) hδ.le
    (by positivity) _ _ _ _ _ hs hD (rank_le c))

end CriticalFK.P1506
