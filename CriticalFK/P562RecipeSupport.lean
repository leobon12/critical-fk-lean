import CriticalFK.P562Support
import CriticalFK.P529
import CriticalFK.P1402Bias

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P562
open I01

attribute [local irreducible] compiledProgram compiledLayout

theorem referenceExperiment_atom {A O D : Type}
    [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace D]
    [Countable A] [Countable O] [MeasurableSingletonClass A]
    [MeasurableSingletonClass O] [MeasurableSingletonClass D]
    (r : S13.ReferenceRecipe A O D) (P : ℝ) (a : A) (o : O) (d : D) :
    S13.referenceExperiment r P {((a,o),d)} =
      S13.terminalLaw r o {d} *
      (S13.completionLaw r P a {o} * S13.firstLaw r P {a}) := by
  haveI : IsProbabilityMeasure (S13.firstLaw r P) := S13.normalizeOr_probability _ _
  haveI := S13.kernelOrZero_markov (S13.completionLaw r P) (measurable_of_countable _)
    (fun _ => S13.normalizeOr_probability _ _)
  haveI := S13.kernelOrZero_markov (fun z : A × O => S13.terminalLaw r z.2)
    (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
  have hs : ({((a,o),d)} : Set ((A × O) × D)) = {(a,o)} ×ˢ {d} := by ext z; simp
  have ht : ({(a,o)} : Set (A × O)) = {a} ×ˢ {o} := by ext z; simp
  rw [S13.referenceExperiment, hs, Measure.compProd_apply_prod
    (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton,
    S13.kernelOrZero_apply _ (measurable_of_countable _), ht,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, S13.kernelOrZero_apply _ (measurable_of_countable _)]

theorem terminal_product_total {n : ℕ} (p : Fin n → ℕ) :
    S13.atomicLaw (fun ds : Fin n → S13.TaggedDisk =>
      ∏ i, S13.terminalAtomMass (some (p i)) (ds i)) univ = 1 := by
  rw [P309.atomicLaw_univ, P309.tsum_fin_prod]
  simp [P529.terminal_mass_sum]

theorem terminal_normalized_pos {n : ℕ} (q : Fin n → Option ℕ)
    (d : Fin n → S13.TaggedDisk) (cemetery : Fin n → S13.TaggedDisk)
    (hd : ∀ i, q i = some (d i).1)
    (hp : ∀ i, 0 < S13.terminalAtomMass (some (d i).1) (d i)) :
    0 < S13.normalizeOr cemetery
      (S13.atomicLaw (fun ds : Fin n → S13.TaggedDisk =>
        ∏ i, S13.terminalAtomMass (q i) (ds i))) {d} := by
  apply normalized_atom_pos
  · simp_rw [hd]
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne')
  · simp_rw [hd]
    rw [terminal_product_total]
    exact ENNReal.one_lt_top

/-- The three stages give positive mass to a compatible concrete block. -/
theorem referenceBlock_atom_pos (c : FiniteChartCode) (b : Fin c.blocks)
    (P : ℝ) (hP : 0 < P) (a : BlockAtom c b)
    (hr : 0 < S13.rawReferenceMass stepDecorationMass P a.1.1)
    (ht : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P
      (sweeps := (compiledLayout c b).sweeps.length)
      (chunks := (compiledLayout c b).chunks.length)) univ < ∞)
    (hf : a.1.2 ∈ localReferenceFiber (compiledProgram c).compile b
      (compiledLayout c b) a.1.1)
    (hd : ∀ i, terminalDegree (compiledProgram c).compile b a.1.2
      (compiledLayout c b).terminals[i] = some (a.2 i).1)
    (hp : ∀ i, 0 < S13.terminalAtomMass (some (a.2 i).1) (a.2 i)) :
    0 < referenceBlockLaw c b P {a} := by
  change 0 < S13.referenceExperiment
    (localReferenceRecipe (compiledProgram c) b (compiledLayout c b)) P {a}
  change 0 < S13.referenceExperiment
    (localReferenceRecipe (compiledProgram c) b (compiledLayout c b)) P {((a.1.1,a.1.2),a.2)}
  rw [referenceExperiment_atom]
  apply ENNReal.mul_pos
  · apply ne_of_gt
    exact terminal_normalized_pos
      (fun i => terminalDegree (compiledProgram c).compile b a.1.2
        (compiledLayout c b).terminals[i]) a.2 _ hd hp
  · apply mul_ne_zero
    · apply ne_of_gt
      dsimp only [S13.completionLaw, localReferenceRecipe, S13.finiteReferenceRecipe]
      apply normalized_atom_pos
      · change 0 < S13.fiberMass _ P 1 0 a.1.2
        simp [S13.fiberMass, hf, S13.gaussianWeight, Real.exp_pos]
      · exact P309.fiberMass_total_lt_top _ P 1 hP (by norm_num) 0
    · exact (normalized_atom_pos (P1402.blockMass (compiledLayout c b) P) _ _
        (ENNReal.mul_pos hr.ne' (P1402.headBias_ne_zero _ _))
        (by rw [P1402.block_total]; exact ht)).ne'

end CriticalFK.P562
