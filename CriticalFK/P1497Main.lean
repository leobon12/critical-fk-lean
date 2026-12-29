import CriticalFK.P1330Plan
import CriticalFK.P551Basic
import CriticalFK.P1427
import CriticalFK.P1430Density
import CriticalFK.P1497Mean

/-! Tails of the nuisance discrepancies from the lower bound of the scaled normalizer. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1497
open I01 P1298 P1431

/-- The rows of one block are bounded in probability at the scale P. -/
theorem block_rows_tail (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (b : Fin c.blocks)
    (P : ℕ → ℝ) (r : ℕ → LocalReading c b) (hr : ∀ j, Measurable (r j))
    (ν : Measure (BlockParameter × BlockPayload)) (hν : IsProbabilityMeasure ν)
    (h : S03.WeakLimit (fun j => referencePairLaw c b (P j) (r j)) ν)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ j in atTop, referenceBlockLaw c b (P j)
      {a | (K : ℝ) ≤ ∑ i : Fin (c.dim b), |(a.1.2 i : ℝ) / P j|} ≤ ε := by
  have hseeds := P562.blockSeedsLaw_probability
  let g : BlockParameter × BlockPayload → ℝ := fun e => ∑ i : Fin (c.dim b), |e.1.1 i.val|
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i.val).comp continuous_fst.fst).abs
  obtain ⟨K, hK⟩ := read_tight _ ν
    (fun j => P551.BlockReferenceProbability_of hB c b (P j) (r j) (hr j)) hν h g hg ε hε
  refine ⟨K, hK.mono fun j hj => ?_⟩
  refine le_trans (le_of_eq ?_) hj.le
  rw [referencePairLaw, Measure.map_apply (hB.1 c b (P j) (r j) (hr j))
    (isClosed_le continuous_const hg).measurableSet, augmentedReferenceLaw]
  have e : (fun z : BlockAtom c b × BlockSeeds =>
      (blockParameter z.1 (P j), blockPayload z.1 z.2 (P j) (r j))) ⁻¹' {x | (K : ℝ) ≤ g x} =
      {a | (K : ℝ) ≤ ∑ i : Fin (c.dim b), |(a.1.2 i : ℝ) / P j|} ×ˢ univ := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true, g, parameter_row]
  rw [e, Measure.prod_prod, measure_univ, mul_one]

/-- Blocks with a row larger than K·P. -/
def largeRows (c : FiniteChartCode) (P K : ℝ) : Set (BlockAtoms c) :=
  {a | ∃ b, K ≤ ∑ i : Fin (c.dim b), |rowsOf c P a b i|}

theorem rows_tail (hB : I01.BlockReadoutBorel) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L)
    (c : FiniteChartCode) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ j in atTop, (Measure.pi fun b => referenceBlockLaw c b (p.scale j))
      (largeRows c (p.scale j) K) ≤ ENNReal.ofReal ε := by
  have hη : 0 < ENNReal.ofReal (ε / (c.blocks + 1)) := ENNReal.ofReal_pos.2 (by positivity)
  choose K hK using fun b => block_rows_tail hB c b p.scale (fun j => F j c b)
    (fun j => hex.2.1.1 j c b) (L.reference c b) (hex.2.2.1 c b).1 (hex.2.2.1 c b).2 _ hη
  refine ⟨∑ b, (K b : ℝ), (eventually_all.2 hK).mono fun j hj => ?_⟩
  have := fun b => blockLaw_probability c b (p.scale j)
  let E (b : Fin c.blocks) : Set (BlockAtom c b) :=
    {a | (K b : ℝ) ≤ ∑ i : Fin (c.dim b), |(a.1.2 i : ℝ) / p.scale j|}
  have hsub : largeRows c (p.scale j) (∑ b, (K b : ℝ)) ⊆ ⋃ b, Function.eval b ⁻¹' E b := by
    rintro a ⟨b, hb⟩
    exact mem_iUnion.2 ⟨b, (Finset.single_le_sum (f := fun b => (K b : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ b)).trans hb⟩
  have hE : ∀ b, (Measure.pi fun b => referenceBlockLaw c b (p.scale j))
      (Function.eval b ⁻¹' E b) ≤ ENNReal.ofReal (ε / (c.blocks + 1)) := fun b =>
    (le_of_eq ((measurePreserving_eval (fun b => referenceBlockLaw c b (p.scale j)) b).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet)).trans (hj b)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun b _ => hE b).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

theorem gauss_small (A η : ℝ) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ A * Real.exp (-R ^ 2 / 4) ≤ η := by
  refine ⟨4 * (A / η + 1), by positivity, ?_⟩
  set x := A / η with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : Real.exp (-(4 * (x + 1)) ^ 2 / 4) ≤ (x + 1)⁻¹ := by
    rw [neg_div, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [Real.add_one_le_exp ((4 * (x + 1)) ^ 2 / 4)]
  have h2 : A = x * η := by rw [hx]; field_simp
  calc _ ≤ A * (x + 1)⁻¹ := mul_le_mul_of_nonneg_left h1 hA
    _ = η * (x / (x + 1)) := by rw [h2]; ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hη.le
    _ = η := mul_one _

/-- **Tails of the nuisance discrepancies**, from the lower bound of the normalizer. -/
theorem tails_of_lower (hB : I01.BlockReadoutBorel)
    (hl : ∀ c : FiniteChartCode, c.Separable → LowerMass c) : P1330.Gap3 := by
  intro Ω _ p F L hex c hc j₀ ε' hε'
  obtain ⟨ε, hε, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (5 * ε) ≤ ε' := by
    have h1 : 0 < min ε' 1 := lt_min hε' one_pos
    have h2 : min ε' 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨(min ε' 1).toReal / 5, by have := ENNReal.toReal_pos h1.ne' h2; positivity, ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0), ENNReal.ofReal_toReal h2]
    exact min_le_left _ _
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  obtain ⟨K, hK⟩ := rows_tail hB p F L hex c ε hε
  obtain ⟨κ, P₀, hκ, hlow⟩ := hl c hc K
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  let A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ := ε / (A₀ + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨C, P₁, hd⟩ := P1430.Gap5_of P1427.Gap2_of c hc δ hδ
  have hA : 0 ≤ tailConst c |C| := by simp only [tailConst]; positivity
  obtain ⟨R, hR, hsmall⟩ := gauss_small (tailConst c |C|) (ε * (ε * κ)) hA (by positivity)
  have hdisc := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c κ hκ).comp hP))
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨R, ?_⟩
  filter_upwards [hK, hdisc, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀,
    hP.eventually_ge_atTop P₁] with j h1 h2 h3 h4 h5
  have := fun b => blockLaw_probability c b (p.scale j)
  set μ := Measure.pi fun b => referenceBlockLaw c b (p.scale j) with hμ
  let D : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c (p.scale j) a}
  let G := longBlocks c δ (p.scale j)
  let Q := largeRows c (p.scale j) K ∪ D ∪ Gᶜ
  have hshort : μ Gᶜ ≤ ENNReal.ofReal ε := by
    refine (short_blocks c _ h3 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    have h6 : sweepTotal c * (2 * Real.exp 1 * δ) = A₀ / (A₀ + 1) * ε := by
      simp only [δ, A₀]; field_simp
    rw [h6]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).2 (by linarith))
  have hQ : μ Q ≤ ENNReal.ofReal (3 * ε) := by
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add h1 h2)) hshort).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le]
    congr 1; ring
  let S := largeDisc c (p.scale j) R j₀
  have hmean := tail_mean c hc δ |C| (p.scale j) (abs_nonneg C) h3 (fun b o n d =>
    (hd _ h5 h3 b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) j₀ R hR
  have hW : μ {a | a ∉ Q ∧ ENNReal.ofReal (ε * κ) ≤ eventTotal c (p.scale j) a S} ≤
      ENNReal.ofReal ε := by
    let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (ε * κ) ≤ eventTotal c (p.scale j) a S}
    have hWm : MeasurableSet W := (Set.to_countable _).measurableSet
    refine (measure_mono (t := W ∩ G) fun a ha =>
      ⟨ha.2, not_not.1 fun h => ha.1 (.inr h)⟩).trans ?_
    rw [← Measure.restrict_apply hWm]
    refine (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (hmean.trans (ENNReal.ofReal_le_ofReal hsmall)) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  have h6 := event_reference c hc (p.scale j) h3 S κ ε hε Q (by
    intro a ha hq
    simp only [Q, mem_union, not_or] at hq
    refine hlow _ h4 h3 a ha (fun b i => ?_) (not_le.1 hq.1.2).le
    have h7 := not_exists.1 hq.1.1 b
    exact (Finset.single_le_sum (f := fun i => |rowsOf c (p.scale j) a b i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (not_le.1 h7).le)
  refine le_trans (le_of_eq rfl) (h6.trans ((add_le_add (add_le_add hQ hW) le_rfl).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) hε.le, ← ENNReal.ofReal_add (by positivity) hε.le]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hεε

end CriticalFK.P1497
