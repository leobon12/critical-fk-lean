import CriticalFK.P1495Mean
import CriticalFK.P1330Plan
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1428Main
import CriticalFK.P1429
import CriticalFK.P1430Density

/-! `P1330.Gap1`: eventual tails of the first-scale integers of the completed reference law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1495
open I01 P1298 P1431

theorem lowerMass (c : FiniteChartCode) (hc : c.Separable) : LowerMass c :=
  lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc)

theorem rowDensity (c : FiniteChartCode) (hc : c.Separable) : RowDensity c :=
  P1430.Gap5_of P1427.Gap2_of c hc

/-- The rows of every block are bounded at scale P, by the extracted weak limits. -/
theorem rows_tight (hB : I01.BlockReadoutBorel) : OnBlockCharts fun p _ _ c => ∀ η : ℝ, 0 < η →
    ∃ K : ℝ, ∀ᶠ j in atTop, (Measure.pi fun b => referenceBlockLaw c b (p.scale j))
      {a | ¬ ∀ b i, |rowsOf c (p.scale j) a b i| ≤ K} ≤ ENNReal.ofReal η := by
  intro Ω _ p F L hex c hc η hη
  let g (b : Fin c.blocks) (x : BlockParameter × BlockPayload) : ℝ :=
    ∑ i : Fin (c.dim b), |x.1.1 i.val|
  have hg : ∀ b, Continuous (g b) := fun b => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i.val).comp continuous_fst.fst).abs
  let η' := η / (c.blocks + 1)
  have hη' : 0 < η' := by positivity
  have hprob : ∀ b j, IsProbabilityMeasure (referencePairLaw c b (p.scale j) (F j c b)) := by
    intro b j
    have := P1297.scalarRecordLaw_probability hB c (p.scale j) (F j c) (hex.2.1.1 j c)
    rw [← P1330.scalarRecord_block hB c (p.scale j) (F j c) (hex.2.1.1 j c) b]
    exact (Measure.isProbabilityMeasure_map_iff
      (((measurable_pi_apply b).comp measurable_snd).aemeasurable)).2 inferInstance
  choose K hK using fun b => read_tight _ _ (hprob b) (hex.2.2.1 c b).1 (hex.2.2.1 c b).2
    (g b) (hg b) (ENNReal.ofReal η') (ENNReal.ofReal_pos.2 hη')
  refine ⟨∑ b, (K b : ℝ), ?_⟩
  filter_upwards [eventually_all.2 hK] with j hj
  have := fun b => blockLaw_probability c b (p.scale j)
  have := P562.blockSeedsLaw_probability
  let A (b : Fin c.blocks) : Set (BlockAtom c b) :=
    {z | (K b : ℝ) ≤ ∑ i, |(z.1.2 i : ℝ) / p.scale j|}
  have hA : ∀ b, (Measure.pi fun b => referenceBlockLaw c b (p.scale j)) {a | a b ∈ A b} ≤
      ENNReal.ofReal η' := by
    intro b
    have h1 := (measurePreserving_eval (fun b => referenceBlockLaw c b (p.scale j)) b).measure_preimage
      (s := A b) (Set.to_countable _).measurableSet.nullMeasurableSet
    refine (le_of_eq h1).trans (le_trans (le_of_eq ?_) (hj b).le)
    rw [referencePairLaw, Measure.map_apply (hB.1 c b _ _ (hex.2.1.1 j c b))
      (isClosed_le continuous_const (hg b)).measurableSet]
    have h2 : (fun z : BlockAtom c b × BlockSeeds =>
        (blockParameter z.1 (p.scale j), blockPayload z.1 z.2 (p.scale j) (F j c b))) ⁻¹'
          {x | (K b : ℝ) ≤ g b x} = A b ×ˢ univ := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, g, parameter_row, mem_prod, mem_univ, and_true, A]
    rw [h2, augmentedReferenceLaw, Measure.prod_prod, measure_univ, mul_one]
  have hsub : {a : BlockAtoms c | ¬ ∀ b i, |rowsOf c (p.scale j) a b i| ≤ ∑ b, (K b : ℝ)} ⊆
      ⋃ b, {a | a b ∈ A b} := by
    intro a ha
    simp only [mem_ofPred_eq, not_forall, not_le] at ha
    obtain ⟨b, i, h⟩ := ha
    refine mem_iUnion.2 ⟨b, ?_⟩
    have h1 : (K b : ℝ) ≤ ∑ b, (K b : ℝ) :=
      Finset.single_le_sum (f := fun b => (K b : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ b)
    have h2 := Finset.single_le_sum (f := fun i => |rowsOf c (p.scale j) a b i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (h1.trans h.le).trans h2
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun b _ => hA b).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (c.blocks : ℝ) * η' = c.blocks / (c.blocks + 1) * η := by simp only [η']; ring
  rw [h3]
  exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))

/-- A cutoff which beats a given constant. -/
theorem exists_cutoff (M t : ℝ) (hM : 0 ≤ M) (ht : 0 < t) :
    ∃ R : ℝ, 0 ≤ R ∧ M * Real.exp (-R ^ 2 / 4) ≤ t := by
  refine ⟨2 * Real.sqrt (M / t), by positivity, ?_⟩
  have h1 : -(2 * Real.sqrt (M / t)) ^ 2 / 4 = -(M / t) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h2 := Real.add_one_le_exp (M / t)
  rw [h1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h3 : M = t * (M / t) := by field_simp
  nlinarith

theorem Gap1_of (hB : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P1330.Gap1 := by
  intro Ω _ p F L hex c hc i ε hε
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0' : 0 < (r : ℝ) := by exact_mod_cast hr0
  let η : ℝ := r / 5
  have hη : 0 < η := by positivity
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  obtain ⟨K, hK⟩ := rows_tight hB Ω p F L hex c hc η hη
  obtain ⟨κ, P₀, hκ, hlow⟩ := lowerMass c hc K
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  set A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ := η / (A₀ + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨C, P₁, hd⟩ := rowDensity c hc δ hδ
  have hM : 0 ≤ tailConst c |C| := by unfold tailConst; positivity
  obtain ⟨R, hR0, hR⟩ := exists_cutoff (tailConst c |C|) (η * (η * κ)) hM (by positivity)
  refine ⟨R, ?_⟩
  have hdis := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c κ hκ).comp hP))
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  filter_upwards [hK, hdis, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀,
    hP.eventually_ge_atTop P₁] with j h1 h2 h3 h4 h5
  have := fun b => blockLaw_probability c b (p.scale j)
  set P := p.scale j
  let μ := Measure.pi fun b => referenceBlockLaw c b P
  let S : Set (NuisanceStage c) := {n | R < |(n.2.1 i : ℝ) / P|}
  let A : Set (BlockAtoms c) := {a | ¬ ∀ b i, |rowsOf c P a b i| ≤ K}
  let D : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c P a}
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (η * κ) ≤ stageTotal c P a S}
  have hW : MeasurableSet W := (Set.to_countable _).measurableSet
  have e1 : μ (W ∩ longBlocks c δ P) ≤ ENNReal.ofReal η := by
    have hmean := tail_mean c hc δ |C| P (abs_nonneg C) h3 (fun b o n d =>
      (hd P h5 h3 b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) i R hR0
    rw [← Measure.restrict_apply hW]
    refine (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (hmean.trans (ENNReal.ofReal_le_ofReal hR)) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (mul_div_cancel_right₀ _ (by positivity)))
  have e2 : μ (longBlocks c δ P)ᶜ ≤ ENNReal.ofReal η := by
    refine (short_blocks c P h3 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    have h6 : sweepTotal c * (2 * Real.exp 1 * δ) = A₀ / (A₀ + 1) * η := by
      simp only [δ, A₀]; field_simp
    rw [h6]
    exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))
  have e3 : μ W ≤ ENNReal.ofReal η + ENNReal.ofReal η := by
    refine le_trans (measure_mono fun a ha => ?_) ((measure_union_le _ _).trans (add_le_add e1 e2))
    by_cases h : a ∈ longBlocks c δ P
    · exact .inl ⟨ha, h⟩
    · exact .inr h
  have e4 := reference_tail c hc P h3 S κ η hκ hη (A ∪ D) (by
    intro a ha hq
    rw [mem_union, not_or] at hq
    exact hlow P h4 h3 a ha (not_not.1 hq.1) (not_le.1 hq.2).le)
  change completedReferenceLaw c P {k | k.2 ∈ S} ≤ ε
  calc _ ≤ _ := e4
    _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + (ENNReal.ofReal η + ENNReal.ofReal η) +
        ENNReal.ofReal η :=
      add_le_add (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) e3) le_rfl
    _ = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) hη.le]
      congr 1; simp only [η]; ring
    _ ≤ ε := by rw [ENNReal.ofReal_coe_nnreal]; exact hr.le

end CriticalFK.P1495
