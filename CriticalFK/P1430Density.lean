import CriticalFK.P1430Lattice
import CriticalFK.P1430First
import CriticalFK.P1430Rows

/-! `P1298.Gap5`: uniform row density of one block. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1430
open I01

/-- One completion value: the terminal stage has mass one, the fibre law is bounded by K. -/
theorem reference_point {A O D : Type} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace D] [Countable A] [Countable O] [MeasurableSingletonClass A]
    [MeasurableSingletonClass O] (r : S13.ReferenceRecipe A O D) (P : ℝ) (S G : Set A) (o : O)
    (K : ℝ≥0∞) (hK : ∀ a, S13.completionLaw r P a {o} ≤ if a ∈ G then K else 0) :
    S13.referenceExperiment r P {z | z.1.1 ∈ S ∧ z.1.2 = o} ≤
      K * S13.firstLaw r P (S ∩ G) := by
  have : IsProbabilityMeasure (S13.firstLaw r P) := S13.normalizeOr_probability _ _
  have := S13.kernelOrZero_markov (S13.completionLaw r P) (measurable_of_countable _)
    (fun _ => S13.normalizeOr_probability _ _)
  have := S13.kernelOrZero_markov (fun z : A × O => S13.terminalLaw r z.2)
    (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
  have hm : MeasurableSet {z : A × O | z.1 ∈ S ∧ z.2 = o} := (Set.to_countable _).measurableSet
  have h1 : S13.referenceExperiment r P {z | z.1.1 ∈ S ∧ z.1.2 = o} =
      (S13.referenceExperiment r P).fst {z : A × O | z.1 ∈ S ∧ z.2 = o} := by
    rw [Measure.fst_apply hm]; rfl
  rw [h1, S13.referenceExperiment, Measure.fst_compProd, Measure.compProd_apply hm,
    ← lintegral_indicator_const (Set.to_countable (S ∩ G)).measurableSet]
  refine lintegral_mono fun a => ?_
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
  by_cases ha : a ∈ S
  · have e : Prod.mk a ⁻¹' {z : A × O | z.1 ∈ S ∧ z.2 = o} = {o} := by ext x; simp [ha]
    rw [e]
    refine (hK a).trans (le_of_eq ?_)
    by_cases hg : a ∈ G <;> simp [ha, hg]
  · have e : Prod.mk a ⁻¹' {z : A × O | z.1 ∈ S ∧ z.2 = o} = ∅ := by ext x; simp [ha]
    rw [e, measure_empty]; exact zero_le

/-- The bound for one block, with the powers of P not yet collected. -/
theorem block_bound (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
      Module.finrank ℤ ((compiledProgram c).compile.lattice b) ≤
        r + ((compiledLayout c b).chunks.length + 2 * (compiledLayout c b).sweeps.length) ∧
      ∀ (P ℓ : ℝ) (K : ℝ≥0∞), 1 < P →
        (∀ m : ℕ, ℓ ≤ m → ∀ z : ℤ × ℤ, S12.endpointLaw m {z} ≤ K) →
        ∀ (o : Fin (c.dim b) → ℤ) (n : Fin (compiledLayout c b).chunks.length → ℕ)
          (d : Fin (compiledLayout c b).chunks.length → ℤ),
        referenceBlockLaw c b P {z | (∀ i, ℓ ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ r)⁻¹) * (K ^ (compiledLayout c b).sweeps.length *
          ENNReal.ofReal ((P / 2 * Real.exp (-1))⁻¹) ^ (compiledLayout c b).chunks.length *
          ∏ j, P1298.runLaw (n j) (d j)) := by
  obtain ⟨L', hL', hr⟩ := zero_rows ((compiledProgram c).compile.lattice b)
    (firstPositions c b).toFinset
  obtain ⟨C, hC, hfib⟩ := fibre_point L'
  refine ⟨C * 2 ^ (compiledLayout c b).chunks.length, Module.finrank ℤ L', by positivity, ?_, fun P ℓ K hP hK o n d => ?_⟩
  · have h1 := (firstPositions c b).toFinset_card_le
    have h2 := positions_le c hc b
    exact hr.trans (Nat.add_le_add_left (h1.trans h2) _)
  choose p q hpq using endpoint_rows c hc b
  let F := localReferenceFiber (compiledProgram c).compile b (compiledLayout c b)
  let S : Set (ReferenceRaw (compiledLayout c b).sweeps.length
      (compiledLayout c b).chunks.length) :=
    {a | (∀ i, ℓ ≤ (a.1.1 i : ℝ)) ∧ a.2.1 = n ∧ rawDiscrepancy a = d}
  have h1 : ∀ a, S13.completionLaw (chartReferenceRecipe c b) P a {o} ≤
      if a ∈ {a | o ∈ F a} then
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ L')⁻¹) else 0 := by
    intro a
    refine hfib P hP (F a) (P1298.local_fibre_nonempty c hc b a) ?_ o
    intro x hx v hv
    obtain ⟨hv1, hv2⟩ := hL' v hv
    refine ⟨?_, fun i z hz => ?_⟩
    · rw [add_sub_right_comm]
      exact Submodule.add_mem _ hx.1 hv1
    · have hi : i ∈ firstPositions c b := List.mem_filter.2 ⟨List.mem_finRange i,
        P1298.local_row_retained _ a c.rows[b][i] z hz⟩
      rw [Pi.add_apply, hv2 i (List.mem_toFinset.2 hi), add_zero]
      exact hx.2 i z hz
  have h2 := reference_point (chartReferenceRecipe c b) P S {a | o ∈ F a} o _ h1
  have h3 : S ∩ {a | o ∈ F a} ⊆ goodFirst ℓ (fun i => (o (p i), o (q i))) n d := by
    rintro a ⟨ha, ho⟩
    exact ⟨fun i => ⟨ha.1 i, hpq i a o ho⟩, ha.2⟩
  have h4 := first_bound P1298.raw_law (compiledLayout c b) P hP ℓ K hK
    (referenceCemetery (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)
    (fun i => (o (p i), o (q i))) n d
  have h5 : {z : BlockAtom c b | (∀ i, ℓ ≤ (z.1.1.1.1 i : ℝ)) ∧
      z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} =
      {z | z.1.1 ∈ S ∧ z.1.2 = o} := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [h5]
  refine (h2.trans (mul_le_mul_right ((measure_mono h3).trans h4) _)).trans (le_of_eq ?_)
  have h6 : (2 : ℝ≥0∞) ^ (compiledLayout c b).chunks.length =
      ENNReal.ofReal (2 ^ (compiledLayout c b).chunks.length) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [← mul_assoc, h6, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- Uniform row density of one block. -/
theorem Gap5_of : CriticalFK.P1298.Gap5 := by
  intro h2 c hc δ hδ
  obtain ⟨D, P₀, hD⟩ := h2 δ hδ
  choose C r hC hr hb using block_bound c hc
  let E : ℝ := max D 1
  have hE : 0 < E := lt_max_of_lt_right one_pos
  let s : Fin c.blocks → ℕ := fun b => (compiledLayout c b).sweeps.length
  let t : Fin c.blocks → ℕ := fun b => (compiledLayout c b).chunks.length
  let G : Fin c.blocks → ℝ := fun b => C b * E ^ s b * (2 * Real.exp 1) ^ t b
  have hG : ∀ b, 0 < G b := fun b => by
    have := hC b
    simp only [G]; positivity
  refine ⟨∑ b, G b, P₀, fun P hP hP1 b o n d => ?_⟩
  have hP0 : 0 < P := by linarith
  refine (hb b P (δ * F05.peelingTime P) (ENNReal.ofReal (E / P ^ 2)) hP1
    (fun m hm z => (hD P hP hP1 m hm z).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))) o n d).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hq : 0 ≤ (P / 2 * Real.exp (-1))⁻¹ := by positivity
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hq,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (hC b).le (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (P / 2 * Real.exp (-1))⁻¹ = 2 * Real.exp 1 / P := by
    rw [Real.exp_neg]; field_simp
  have e2 : C b * (P ^ r b)⁻¹ * ((E / P ^ 2) ^ s b * ((P / 2 * Real.exp (-1))⁻¹) ^ t b) =
      G b * (P ^ (r b + (t b + 2 * s b)))⁻¹ := by
    rw [e1, div_pow, div_pow, pow_add, pow_add, pow_mul]
    simp only [G]; field_simp
  rw [e2]
  refine mul_le_mul (Finset.single_le_sum (fun b _ => (hG b).le) (Finset.mem_univ b)) ?_
    (by positivity) (Finset.sum_nonneg fun b _ => (hG b).le)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hP1.le (hr b))

end CriticalFK.P1430
