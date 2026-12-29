import CriticalFK.P1956Block

/-! P1956: row density of one block and of all blocks, with a property of every retained word. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1956
open I01 P1298 P1430

/-- Row density of one block; the bounds M of the layers are factors. -/
theorem block_event (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) :
    ∃ G : ℝ, 0 < G ∧ ∀ (P δ : ℝ), 1 < P → ∀ (Q : Fin (compiledLayout c b).sweeps.length → List S08.RawMove → Prop)
      (M : Fin (compiledLayout c b).sweeps.length → ℝ), (∀ i, 0 ≤ M i) →
      (∀ i z, layer P δ (Q i) z ≤ ENNReal.ofReal (M i * (F05.peelingTime P / P ^ 2))) →
      ∀ (o : Fin (c.dim b) → ℤ) (n : Fin (compiledLayout c b).chunks.length → ℕ) (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ) ∧ Q i (rawWord z.1.1 i)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (G * (∏ i, M i) * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j) := by
  obtain ⟨L', hL', hr⟩ := zero_rows ((compiledProgram c).compile.lattice b) (firstPositions c b).toFinset
  obtain ⟨C, hC, hfib⟩ := fibre_point L'
  set s := (compiledLayout c b).sweeps.length with hs
  set t := (compiledLayout c b).chunks.length with ht
  set r := Module.finrank ℤ L'
  have hrank : Module.finrank ℤ ((compiledProgram c).compile.lattice b) ≤ r + (t + 2 * s) :=
    hr.trans (Nat.add_le_add_left ((firstPositions c b).toFinset_card_le.trans (positions_le c hc b)) _)
  refine ⟨C * 2 ^ t * (2 * Real.exp 1) ^ s * (2 * Real.exp 1) ^ t, by positivity, fun P δ hP Q M hM hlay o n d => ?_⟩
  have hP0 : 0 < P := by linarith
  have hT := P1431.one_lt_peeling hP
  set T := F05.peelingTime P with hTd
  have hT0 : 0 < T := by linarith
  have hM' : 0 ≤ ∏ i, M i := Finset.prod_nonneg fun i _ => hM i
  choose p q hpq using endpoint_rows c hc b
  let F := localReferenceFiber (compiledProgram c).compile b (compiledLayout c b)
  let S : Set (ReferenceRaw s t) := {a | (∀ i, δ * T ≤ (a.1.1 i : ℝ) ∧ Q i (rawWord a i)) ∧ a.2.1 = n ∧ rawDiscrepancy a = d}
  have h1 : ∀ a, S13.completionLaw (chartReferenceRecipe c b) P a {o} ≤
      if a ∈ {a | o ∈ F a} then ENNReal.ofReal (C * (P ^ r)⁻¹) else 0 := by
    intro a
    refine hfib P hP (F a) (P1298.local_fibre_nonempty c hc b a) ?_ o
    intro x hx v hv
    obtain ⟨hv1, hv2⟩ := hL' v hv
    refine ⟨?_, fun i z hz => ?_⟩
    · rw [add_sub_right_comm]
      exact Submodule.add_mem _ hx.1 hv1
    · have hi : i ∈ firstPositions c b := List.mem_filter.2 ⟨List.mem_finRange i, P1298.local_row_retained _ a c.rows[b][i] z hz⟩
      rw [Pi.add_apply, hv2 i (List.mem_toFinset.2 hi), add_zero]
      exact hx.2 i z hz
  have h2 := reference_point (chartReferenceRecipe c b) P S {a | o ∈ F a} o _ h1
  have h3 : S ∩ {a | o ∈ F a} ⊆ goodFirst (δ * T) Q (fun i => (o (p i), o (q i))) n d := by
    rintro a ⟨ha, ho⟩
    exact ⟨fun i => ⟨(ha.1 i).1, hpq i a o ho, (ha.1 i).2⟩, ha.2⟩
  let K : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.exp 1) ^ s * (∏ i, M i) * (P ^ (2 * s))⁻¹)
  have hK : ∀ z : Fin s → ℤ × ℤ, ∏ i, layer P δ (Q i) (z i) ≤ (∑' n, S13.positiveCountMass T n) ^ s * K := by
    intro z
    have e : ENNReal.ofReal (T / 2 * Real.exp (-1)) ^ s * K = ∏ i, ENNReal.ofReal (M i * (T / P ^ 2)) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_prod_of_nonneg fun i _ => by have := hM i; positivity]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_neg, pow_mul]
      have h0 : (T / 2 * (Real.exp 1)⁻¹) ^ s * (2 * Real.exp 1) ^ s = T ^ s := by rw [← mul_pow]; congr 1; field_simp
      rw [div_pow T, ← h0]; field_simp; rfl
    refine (Finset.prod_le_prod fun i _ => hlay i (z i)).trans (e.symm.le.trans (mul_le_mul_left ?_ _))
    exact pow_le_pow_left' (P1431.count_lower T hT) s
  have h4 := first_event (compiledLayout c b) P δ hP Q K hK (referenceCemetery s t) (fun i => (o (p i), o (q i))) n d
  have h5 : {z : BlockAtom c b | (∀ i, δ * T ≤ (z.1.1.1.1 i : ℝ) ∧ Q i (rawWord z.1.1 i)) ∧
      z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} = {z | z.1.1 ∈ S ∧ z.1.2 = o} := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [h5]
  refine (h2.trans (mul_le_mul_right ((measure_mono h3).trans h4) _)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h6 : (2 : ℝ≥0∞) ^ t = ENNReal.ofReal (2 ^ t) := by rw [ENNReal.ofReal_pow (by norm_num)]; simp
  have hq : 0 ≤ (P / 2 * Real.exp (-1))⁻¹ := by positivity
  rw [h6, ← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (P / 2 * Real.exp (-1))⁻¹ = 2 * Real.exp 1 / P := by rw [Real.exp_neg]; field_simp
  have e2 : C * (P ^ r)⁻¹ * 2 ^ t * ((2 * Real.exp 1) ^ s * (∏ i, M i) * (P ^ (2 * s))⁻¹ * (P / 2 * Real.exp (-1))⁻¹ ^ t) =
      C * 2 ^ t * (2 * Real.exp 1) ^ s * (2 * Real.exp 1) ^ t * (∏ i, M i) * (P ^ (r + (t + 2 * s)))⁻¹ := by
    rw [e1, div_pow, pow_add, pow_add]; field_simp
  refine le_trans (le_of_eq (by rw [← e2])) (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hP.le hrank)) (by positivity))

/-- Blocks whose retained words are long and have the property Q of their sweep number. -/
def goodBlocks (c : FiniteChartCode) (δ P : ℝ) (Q : ℕ → List S08.RawMove → Prop) : Set (BlockAtoms c) :=
  {a | ∀ b i, δ * F05.peelingTime P ≤ ((a b).1.1.1.1 i : ℝ) ∧ Q (compiledLayout c b).sweeps[i] (rawWord (a b).1.1 i)}

/-- **The density of the rows of all blocks.** -/
theorem fibre_event (c : FiniteChartCode) (hc : c.Separable) (δ P : ℝ) (hP : 1 < P) (Q : ℕ → List S08.RawMove → Prop) (C : Fin c.blocks → ℝ)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ) ∧ Q (compiledLayout c b).sweeps[i] (rawWord z.1.1 i)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C b * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts) :
    (Measure.pi fun b => referenceBlockLaw c b P) {a | a ∈ goodBlocks c δ P Q ∧ Y ∈ completionFiber c a e} ≤
      ∏ b, ENNReal.ofReal (C b * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
  have := fun b => blockLaw_probability c b P
  choose k i hk hi using fun b j => P1431.outer_coordinate c hc b j
  let D := (b : Fin c.blocks) → Fin (compiledLayout c b).chunks.length → ℤ
  let o (d : D) (b : Fin c.blocks) : Fin (c.dim b) → ℤ := (compiledProgram c).eval Y
    (fun j => e j + ∑ b, ∑ i : Fin (compiledLayout c b).chunks.length,
      if (compiledLayout c b).chunks[i] = j then d b i else 0) b
  let n (b : Fin c.blocks) (j : Fin (compiledLayout c b).chunks.length) : ℕ := (Y (k b j)).toNat
  let S (d : D) (b : Fin c.blocks) : Set (BlockAtom c b) :=
    {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ) ∧ Q (compiledLayout c b).sweeps[i] (rawWord z.1.1 i)) ∧
          z.1.2 = o d b ∧ z.1.1.2.1 = n b ∧ rawDiscrepancy z.1.1 = d b}
  have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
    blocks_supported c hc P hP
  have hsub : {a : BlockAtoms c | a ∈ goodBlocks c δ P Q ∧
      Y ∈ completionFiber c a e} ≤ᵐ[Measure.pi fun b => referenceBlockLaw c b P]
      (⋃ d : D, univ.pi (S d) : Set (BlockAtoms c)) := by
    filter_upwards [hsup] with a ha hY
    obtain ⟨h1, h2⟩ := hY
    refine mem_iUnion.2 ⟨fun b => rawDiscrepancy (a b).1.1, fun b _ => ⟨h1 b, (h2 b).symm, ?_, rfl⟩⟩
    funext j
    have h3 := (ha b).2 (i b j) _ (hi b j (a b).1.1)
    have h4 := congrFun (h2 b) (i b j)
    rw [hk b j, h3] at h4
    simp only [n, h4, Int.toNat_natCast]
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
  simp only [Measure.pi_pi]
  refine (ENNReal.tsum_le_tsum fun d => Finset.prod_le_prod fun b _ =>
    h b (o d b) (n b) (d b)).trans (le_of_eq ?_)
  rw [P562.tsum_fin_dependent_prod fun b (d : Fin (compiledLayout c b).chunks.length → ℤ) =>
    ENNReal.ofReal (C b * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
      ∏ j, runLaw (n b j) (d j)]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [ENNReal.tsum_mul_left, P309.tsum_fin_prod _ fun j d => runLaw (n b j) d]
  simp only [P1431.runLaw_sum, Finset.prod_const_one, mul_one]

end CriticalFK.P1956
