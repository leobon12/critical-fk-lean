import CriticalFK.P1298Disc
import CriticalFK.P1298Blocks

/-! The discrepancy of the retained blocks vanishes at the perimeter scale. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

theorem raw_mass_ne_zero (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P) :
    S13.atomicLaw (S13.rawReferenceMass (sweeps := (compiledLayout c b).sweeps.length)
      (chunks := (compiledLayout c b).chunks.length) stepDecorationMass P) univ ≠ 0 := by
  rw [P309.atomicLaw_univ]
  let fw (a : Σ lengths : Fin (compiledLayout c b).sweeps.length → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
        stepDecorationMass (a.2 i k).1 (a.2 i k).2
  let cw (a : Σ _ : Fin (compiledLayout c b).chunks.length → ℕ,
      Fin (compiledLayout c b).chunks.length → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  change (∑' a : S13.RawReferenceStage StepDecoration _ _, fw a.1 * cw a.2) ≠ 0
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hp : 0 < F05.peelingTime P := by
    have := Real.log_pos hP
    have : 0 < P := by linarith
    unfold F05.peelingTime
    positivity
  rw [show (∑' a, fw a) = _ from P562.decorated_words_sum raw_law _ P,
    show (∑' a, cw a) = _ from P562.chunks_sum _ P]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => (P308.D7_14_counts_of _ hp).1.ne')
    (Finset.prod_ne_zero_iff.2 fun _ _ => (P308.D7_14_counts_of _ (by linarith)).1.ne')

theorem block_mass_ne_zero (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P) :
    S13.atomicLaw (P1402.blockMass (compiledLayout c b) P) univ ≠ 0 := by
  rw [P1402.block_total]; exact raw_mass_ne_zero c b P hP

/-- Chebyshev for one retained chunk of the normalized first stage. -/
theorem first_chebyshev (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P)
    (i : Fin (compiledLayout c b).chunks.length) (η : ℝ) (hη : 0 < η) :
    S13.firstLaw (chartReferenceRecipe c b) P {a | η ≤ |(rawDiscrepancy a i : ℝ)| / |P|} ≤
      ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P)) := by
  have hP0 : 0 < P := by linarith
  let mass := P1402.blockMass (compiledLayout c b) P
  let M := S13.atomicLaw mass
  have htop : M univ ≠ ∞ := (P562.block_total_lt_top raw_law _ P hP).ne
  have hsum : M univ = ∑' a, mass a := P309.atomicLaw_univ _
  have hbig : M {a | η ≤ |(rawDiscrepancy a i : ℝ)| / |P|} ≤
      ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P)) * M univ := by
    have h1 : ENNReal.ofReal ((η * P) ^ 2) * M {a | η ≤ |(rawDiscrepancy a i : ℝ)| / |P|} ≤
        ENNReal.ofReal (192 * Real.exp 5 * P) * M univ := by
      rw [hsum]
      refine le_trans ?_ (block_second_moment _ P hP i)
      change _ * S13.atomicLaw mass _ ≤ _
      rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet,
        ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun a => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
      by_cases ha : a ∈ {a : ReferenceRaw (compiledLayout c b).sweeps.length
          (compiledLayout c b).chunks.length | η ≤ |(rawDiscrepancy a i : ℝ)| / |P|}
      · rw [indicator_of_mem ha, Pi.one_apply, mul_one, mul_comm]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have h2 : η * P ≤ |(rawDiscrepancy a i : ℝ)| := by
          have := ha
          rw [mem_ofPred_eq, abs_of_pos hP0, le_div_iff₀ hP0] at this
          exact this
        have h3 : (rawDiscrepancy a i : ℝ) = (a.2.2 i).sum - a.2.1 i := by
          simp only [rawDiscrepancy, Int.cast_sub, Int.cast_natCast]
        rw [← h3, ← sq_abs (rawDiscrepancy a i : ℝ)]
        gcongr
      · rw [indicator_of_notMem ha, mul_zero, mul_zero]; exact zero_le
    have h4 : 0 < (η * P) ^ 2 := by positivity
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 h4).ne')
      (.inl ENNReal.ofReal_ne_top)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos h4]
    congr 2; field_simp
  change S13.normalizeOr _ M _ ≤ _
  by_cases h0 : M univ = 0
  · exact absurd h0 (block_mass_ne_zero c b P hP)
  · rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul]
    calc _ ≤ (M univ)⁻¹ * (ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P)) * M univ) :=
          mul_le_mul_right hbig _
      _ = ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P)) * ((M univ)⁻¹ * M univ) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

theorem discrepancy_vanishes (c : FiniteChartCode) : DiscrepancyVanishes c := by
  intro δ hδ
  let N : ℝ := ∑ b : Fin c.blocks, ((compiledLayout c b).chunks.length : ℝ)
  have hN : 0 ≤ N := by positivity
  set η : ℝ := δ / (N + 1)
  have hη : 0 < η := by positivity
  have hlim : Tendsto (fun P : ℝ => ∑ b : Fin c.blocks,
      ∑ _i : Fin (compiledLayout c b).chunks.length,
        ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P : ℝ => ENNReal.ofReal (192 * Real.exp 5 / (η ^ 2 * P))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        (tendsto_id.const_mul_atTop (by positivity)))
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin c.blocks)) fun b _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin (compiledLayout c b).chunks.length))
        fun _ _ => h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 1] with P hP
  have := fun b => blockLaw_probability c b P
  let E (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length) : Set (BlockAtoms c) :=
    {a | η ≤ |(rawDiscrepancy (a b).1.1 i : ℝ)| / |P|}
  have hsub : {a | δ ≤ discrepancySize c P a} ⊆ ⋃ b, ⋃ i, E b i := by
    intro a ha
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    have h1 : discrepancySize c P a ≤ N * η := by
      unfold discrepancySize
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      refine (Finset.sum_le_card_nsmul _ _ η fun i _ => (not_le.1 (hn b i)).le).trans ?_
      simp
    have h2 : N * η < δ := by
      simp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact absurd (le_trans (show δ ≤ _ from ha) h1) (not_le.2 h2)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun b _ => (measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
  have hmp := measurePreserving_eval (μ := fun b => referenceBlockLaw c b P) b
  let S : Set (ReferenceRaw (compiledLayout c b).sweeps.length
    (compiledLayout c b).chunks.length) := {a | η ≤ |(rawDiscrepancy a i : ℝ)| / |P|}
  have h3 : (Measure.pi fun b => referenceBlockLaw c b P) (E b i) =
      referenceBlockLaw c b P {z | z.1.1 ∈ S} := by
    rw [← hmp.measure_preimage]
    · rfl
    · exact ((measurable_fst.comp measurable_fst)
        S.to_countable.measurableSet).nullMeasurableSet
  rw [h3]
  exact (reference_first (chartReferenceRecipe c b) P S).le.trans
    (first_chebyshev c b P hP i η hη)

end CriticalFK.P1298
