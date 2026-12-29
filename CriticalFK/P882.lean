import CriticalFK.P597Plan
import CriticalFK.P562RecipeSupport
import CriticalFK.P1298Fibre
import CriticalFK.P967Disks
import CriticalFK.P1402Bias

/-! P882: the exact change of size of the finite reference sampler (Gap1 of P597).
The three normalized stages have the same null atoms at all sizes above one, so on the
countable carrier the ratio of the atoms is a density; the private tapes cancel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P882
open I01 P597

/-- Normalizing (with a common cemetery) keeps the null atoms: they are read off from the
null atoms of the weight. -/
theorem normalizeOr_atom_zero {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (w w' : A → ℝ≥0∞) (cem : A) (h : ∀ a, w a = 0 ↔ w' a = 0)
    (hf : S13.atomicLaw w univ < ∞) (hf' : S13.atomicLaw w' univ < ∞) (a : A) :
    S13.normalizeOr cem (S13.atomicLaw w) {a} = 0 ↔
      S13.normalizeOr cem (S13.atomicLaw w') {a} = 0 := by
  have hz : S13.atomicLaw w univ = 0 ↔ S13.atomicLaw w' univ = 0 := by
    simp only [P309.atomicLaw_univ, ENNReal.tsum_eq_zero, h]
  by_cases h0 : S13.atomicLaw w univ = 0
  · rw [S13.normalizeOr, S13.normalizeOr, ite_eq_left (Or.inl h0), ite_eq_left (Or.inl (hz.1 h0))]
  · have h0' : S13.atomicLaw w' univ ≠ 0 := fun k => h0 (hz.2 k)
    have e : S13.atomicLaw w {a} = w a := Measure.sum_smul_dirac_singleton
    have e' : S13.atomicLaw w' {a} = w' a := Measure.sum_smul_dirac_singleton
    rw [S13.normalizeOr, S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, hf.ne⟩),
      ite_eq_right (not_or.2 ⟨h0', hf'.ne⟩), Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
      smul_eq_mul, e, e', mul_eq_zero, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.inv_eq_zero]
    simp only [hf.ne, hf'.ne, false_or, h a]

theorem count_zero (s : ℝ) (n : ℕ) : S13.positiveCountMass s n = 0 ↔ n = 0 := by
  by_cases h : n = 0 <;> simp [S13.positiveCountMass, h, Real.exp_pos]

/-- The size enters the raw weight only through strictly positive factors. -/
theorem raw_zero {s t : ℕ} (P P' : ℝ) (a : ReferenceRaw s t) :
    S13.rawReferenceMass stepDecorationMass P a = 0 ↔
      S13.rawReferenceMass stepDecorationMass P' a = 0 := by
  simp only [S13.rawReferenceMass, mul_eq_zero, Finset.prod_eq_zero_iff, count_zero]

/-- The same with the size-biased run of the central ring (K32): the bias does not see the size. -/
theorem biased_zero {k : ℕ} (l : ReferenceLayout k) (P P' : ℝ) (a : ReferenceRaw l.sweeps.length l.chunks.length) :
    P1402.blockMass l P a = 0 ↔ P1402.blockMass l P' a = 0 := by
  simp only [P1402.blockMass, mul_eq_zero, raw_zero P P' a]

theorem fiber_zero {d : ℕ} (F : Set (Fin d → ℤ)) (P P' σ : ℝ) (m : Fin d → ℝ) (o : Fin d → ℤ) :
    S13.fiberMass F P σ m o = 0 ↔ S13.fiberMass F P' σ m o = 0 := by
  by_cases h : o ∈ F <;> simp [S13.fiberMass, h, S13.gaussianWeight, not_le.2 (Real.exp_pos _)]

/-- The null atoms of a block are the same at all sizes above one, cemeteries included. -/
theorem block_zero (c : FiniteChartCode) (b : Fin c.blocks) {P P' : ℝ} (hP : 1 < P)
    (hP' : 1 < P') (a : BlockAtom c b) :
    referenceBlockLaw c b P {a} = 0 ↔ referenceBlockLaw c b P' {a} = 0 := by
  obtain ⟨⟨x, o⟩, d⟩ := a
  have e (Q : ℝ) := P562.referenceExperiment_atom
    (localReferenceRecipe (compiledProgram c) b (compiledLayout c b)) Q x o d
  change S13.referenceExperiment (localReferenceRecipe (compiledProgram c) b
      (compiledLayout c b)) P _ = 0 ↔ S13.referenceExperiment
      (localReferenceRecipe (compiledProgram c) b (compiledLayout c b)) P' _ = 0
  rw [e, e, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · exact normalizeOr_atom_zero _ _ _ (fun o => fiber_zero _ P P' 1 0 o)
      (P309.fiberMass_total_lt_top _ P 1 (by linarith) one_pos 0)
      (P309.fiberMass_total_lt_top _ P' 1 (by linarith) one_pos 0) o
  · exact normalizeOr_atom_zero (P1402.blockMass (compiledLayout c b) P) (P1402.blockMass (compiledLayout c b) P') _
      (fun x => biased_zero _ P P' x)
      ((P1402.block_total _ P).trans_lt (P562.rawReferenceMass_total_lt_top P1298.raw_law _ _ P hP))
      ((P1402.block_total _ P').trans_lt (P562.rawReferenceMass_total_lt_top P1298.raw_law _ _ P' hP')) x

/-- Real-valued atomic ratios are a density on a countable carrier. -/
theorem ratio_density {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ a, μ {a} = 0 → ν {a} = 0) :
    μ.withDensity (fun a => ENNReal.ofReal (ν {a} / μ {a}).toReal) = ν := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton]
  by_cases h0 : μ {a} = 0
  · rw [h0, h a h0, mul_zero]
  · rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (measure_ne_top ν _) h0),
      ENNReal.div_mul_cancel h0 (measure_ne_top μ _)]

/-- Without any support condition the ratio has total weight at most the new mass. -/
theorem ratio_mass {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (μ ν : Measure A) : (∫⁻ a, ENNReal.ofReal (ν {a} / μ {a}).toReal ∂μ) ≤ ν univ := by
  rw [lintegral_countable']
  calc _ ≤ ∑' a, ν {a} := ENNReal.tsum_le_tsum fun a =>
        (mul_le_mul' ENNReal.ofReal_toReal_le le_rfl).trans (ENNReal.mul_le_of_le_div le_rfl)
    _ = ν univ := by
        rw [← lintegral_one, lintegral_countable']
        simp

theorem likelihood_measurable (c : FiniteChartCode) (b : Fin c.blocks) (P P' : ℝ) :
    Measurable (rawLikelihood c b P P') := measurable_of_countable _

/-- Reading the raw block in the old units, for one Borel family of costs. -/
theorem read_measurable (d : ReferenceProblem) (hF : d.F.Borel) (j : ℕ) :
    Measurable (fun z : BlockAtom d.c d.b × BlockSeeds =>
      (blockParameter z.1 (d.P j), blockPayload z.1 z.2 (d.P j) (d.F j d.c d.b))) :=
  P967.readout_borel.1 d.c d.b (d.P j) _ (hF j d.c d.b)

/-- The weighted projection is the image of the reweighted raw law. -/
theorem projection_eq (d : ReferenceProblem) (hF : d.F.Borel) (j : ℕ) :
    weightProjection (d.lift j) =
      ((augmentedReferenceLaw d.c d.b (d.P j)).withDensity fun z =>
        ENNReal.ofReal (rawLikelihood d.c d.b (d.P j) (d.P' j) z.1)).map fun z =>
        (blockParameter z.1 (d.P j), blockPayload z.1 z.2 (d.P j) (d.F j d.c d.b)) := by
  have hr := read_measurable d hF j
  have hl : Measurable fun z : BlockAtom d.c d.b × BlockSeeds =>
      rawLikelihood d.c d.b (d.P j) (d.P' j) z.1 :=
    (likelihood_measurable _ _ _ _).comp measurable_fst
  have hw : Measurable fun z : Pair × ℝ => ENNReal.ofReal z.2 :=
    ENNReal.measurable_ofReal.comp measurable_snd
  ext s hs
  rw [weightProjection, ReferenceProblem.lift, Measure.map_apply measurable_fst hs,
    withDensity_apply _ (measurable_fst hs), Measure.map_apply hr hs,
    withDensity_apply _ (hr hs), setLIntegral_map (measurable_fst hs) hw (hr.prodMk hl)]
  rfl

theorem Gap1_of : CriticalFK.P597.Gap1 := by
  intro d hd
  obtain ⟨-, hP, hP', -, hF, -⟩ := hd
  have hb (Q : ℝ) : IsProbabilityMeasure (referenceBlockLaw d.c d.b Q) :=
    P529.D7_14_actual_of d.c d.b Q
  have hs := P551.blockSeeds_probability
  have hl (j : ℕ) : Measurable fun a : BlockAtom d.c d.b =>
      ENNReal.ofReal (rawLikelihood d.c d.b (d.P j) (d.P' j) a) := measurable_of_countable _
  refine ⟨fun j => P551.BlockReferenceProbability_of P967.readout_borel d.c d.b _ _
    (hF j d.c d.b), fun j => ?_, ?_⟩
  · rw [projection_eq d hF j]
    have : IsFiniteMeasure ((augmentedReferenceLaw d.c d.b (d.P j)).withDensity fun z =>
        ENNReal.ofReal (rawLikelihood d.c d.b (d.P j) (d.P' j) z.1)) := by
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
      have e : (∫⁻ z, ENNReal.ofReal (rawLikelihood d.c d.b (d.P j) (d.P' j) z.1)
          ∂augmentedReferenceLaw d.c d.b (d.P j)) =
          ∫⁻ a, ENNReal.ofReal (rawLikelihood d.c d.b (d.P j) (d.P' j) a)
            ∂referenceBlockLaw d.c d.b (d.P j) := by
        have h := lintegral_prod (μ := referenceBlockLaw d.c d.b (d.P j)) (ν := blockSeedsLaw) _
          ((hl j).comp measurable_fst).aemeasurable
        simp only [Function.comp_apply, lintegral_const, measure_univ, mul_one] at h
        exact h
      rw [e]
      exact (ratio_mass _ _).trans_eq measure_univ
    infer_instance
  · filter_upwards [hP.eventually_gt_atTop 1, hP'.eventually_gt_atTop 1] with j h1 h2
    have key : (referenceBlockLaw d.c d.b (d.P j)).withDensity (fun a =>
        ENNReal.ofReal (rawLikelihood d.c d.b (d.P j) (d.P' j) a)) =
        referenceBlockLaw d.c d.b (d.P' j) :=
      ratio_density _ _ fun a => (block_zero d.c d.b h1 h2 a).1
    rw [projection_eq d hF j, ReferenceProblem.reunit]
    congr 1
    rw [augmentedReferenceLaw, augmentedReferenceLaw, ← key, prod_withDensity_left (hl j)]

end CriticalFK.P882
