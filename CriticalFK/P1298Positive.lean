import CriticalFK.P1298Ratio
import CriticalFK.P1298Lower

/-! Nuisance durations are positive at every reference weak limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

/-- Short completions have small conditional probability where the scaled masses are good. -/
theorem short_conditional (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (i : Fin c.key.schema.sweeps) (δ κ ε : ℝ)
    (_hκ : 0 < κ) (hε : 0 < ε)
    (h1 : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n)
    (h2 : shortTotal c P a i δ ≤ ENNReal.ofReal (ε * κ)) :
    nuisanceLaw c P a {n | ((n.2.2 i).length : ℝ) < δ * F05.peelingTime P} ≤
      ENNReal.ofReal ε := by
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP a ha
  have hs0 := completionScale_ne_zero c hP
  have hst : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hsum : S13.atomicLaw (nuisanceMass c P a)
      {n | ((n.2.2 i).length : ℝ) < δ * F05.peelingTime P} =
      ∑' n : NuisanceStage c, if ((n.2.2 i).length : ℝ) < δ * F05.peelingTime P then
        nuisanceMass c P a n else 0 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : ((n.2.2 i).length : ℝ) < δ * F05.peelingTime P
    · simp [hn]
    · simp [hn]
  rw [he, Measure.smul_apply, smul_eq_mul, hsum]
  set T := S13.atomicLaw (nuisanceMass c P a) univ
  have hT : T = ∑' n, nuisanceMass c P a n := P309.atomicLaw_univ _
  rw [← hT] at h1
  set s := ∑' n : NuisanceStage c, if ((n.2.2 i).length : ℝ) < δ * F05.peelingTime P then
        nuisanceMass c P a n else 0
  have h3 : completionScale c P * s ≤ completionScale c P * (ENNReal.ofReal ε * T) := by
    calc _ ≤ ENNReal.ofReal (ε * κ) := h2
      _ = ENNReal.ofReal ε * ENNReal.ofReal κ := ENNReal.ofReal_mul hε.le
      _ ≤ ENNReal.ofReal ε * (completionScale c P * T) := mul_le_mul_right h1 _
      _ = _ := by ring
  have h4 : s ≤ ENNReal.ofReal ε * T := (ENNReal.mul_le_mul_iff_right hs0 hst).1 h3
  calc T⁻¹ * s ≤ T⁻¹ * (ENNReal.ofReal ε * T) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ε * (T⁻¹ * T) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel t0 t1, mul_one]

/-- Probability of a short nuisance sweep under the completed reference law. -/
theorem short_reference (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (i : Fin c.key.schema.sweeps) (δ κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (Q : Set (BlockAtoms c))
    (hlow : ∀ a ∈ supported c, a ∉ Q → ENNReal.ofReal κ ≤
      completionScale c P * ∑' n, nuisanceMass c P a n) :
    completedReferenceLaw c P
        {k | ((k.2.2.2 i).length : ℝ) < δ * F05.peelingTime P} ≤
      (Measure.pi fun b => referenceBlockLaw c b P) Q +
        (Measure.pi fun b => referenceBlockLaw c b P)
          {a | ENNReal.ofReal (ε * κ) ≤ shortTotal c P a i δ} + ENNReal.ofReal ε := by
  have := fun b => blockLaw_probability c b P
  have hprob := fun a => P562.nuisanceLaw_probability c P a
  have hker := S13.kernelOrZero_markov (nuisanceLaw c P) (measurable_of_countable _) hprob
  let S : Set (RawChartKey c) := {k | ((k.2.2.2 i).length : ℝ) < δ * F05.peelingTime P}
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (ε * κ) ≤ shortTotal c P a i δ}
  change completedReferenceLaw c P S ≤ _
  rw [completedReferenceLaw, Measure.compProd_apply hS]
  have hQ : MeasurableSet (Q ∪ W) := (Set.to_countable _).measurableSet
  have hbd : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P),
      S13.kernelOrZero (nuisanceLaw c P) a (Prod.mk a ⁻¹' S) ≤
        (Q ∪ W).indicator 1 a + ENNReal.ofReal ε := by
    have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
      blocks_supported c hc P hP
    filter_upwards [hsup] with a ha
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    by_cases hq : a ∈ Q ∪ W
    · rw [indicator_of_mem hq]
      have := hprob a
      exact prob_le_one.trans le_self_add
    · rw [mem_union, not_or] at hq
      refine le_trans ?_ le_add_self
      exact short_conditional c hc P hP a ha i δ κ ε hκ hε (hlow a ha hq.1)
        (not_le.1 hq.2).le
  refine (lintegral_mono_ae hbd).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hQ, lintegral_const,
    measure_univ, mul_one]
  exact add_le_add (measure_union_le _ _) le_rfl

theorem record_duration (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) : (recordOf c P r z).1.1.2.1 i.val =
      ((z.1.2.2.2 i).length : ℝ) / F05.peelingTime P := by
  change (if i.val < c.key.schema.sweeps then
      ((keyWord c z.1 i.val).length : ℝ) / F05.peelingTime P else 0) = _
  rw [keyWord_free c _ _ hi]
  simp only [i.isLt, ite_true, dite_true, Fin.eta]

/-- Sum of the absolute row numbers in the record. -/
def rowRead (c : FiniteChartCode) (e : ChartRecord c) : ℝ :=
  ∑ b, ∑ i : Fin (c.dim b), |(e.2 b).1.1 i.val|

theorem rowRead_continuous (c : FiniteChartCode) : Continuous (rowRead c) :=
  continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i.val).comp ((continuous_apply b).comp continuous_snd).fst.fst).abs

theorem rowRead_bound (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) (b : Fin c.blocks) (i : Fin (c.dim b)) :
    |rowsOf c P z.1.1 b i| ≤ rowRead c (recordOf c P r z) := by
  have h : rowRead c (recordOf c P r z) = ∑ b, ∑ i, |rowsOf c P z.1.1 b i| := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    exact congrArg abs (parameter_row c P b (z.1.1 b) i)
  rw [h]
  exact (Finset.single_le_sum (f := fun i => |rowsOf c P z.1.1 b i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun b => ∑ i, |rowsOf c P z.1.1 b i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))

/-- **No short nuisance duration in the limit.** -/
theorem durations_positive (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (hc : c.Separable)
    (hl : LowerMass c) (hsm : ShortMass c) (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (ρ : ℕ → (b : Fin c.blocks) → LocalReading c b) (hρ : ∀ j b, Measurable (ρ j b))
    (R : Measure (ChartRecord c)) (hRp : IsProbabilityMeasure R)
    (hR : S03.WeakLimit (fun j => completedRecordLaw c (P j) (ρ j)) R) :
    ∀ᵐ e ∂ R, ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val →
      0 < e.1.1.2.1 i.val := by
  have hprob := fun j => completedRecord_probability' hB c (P j) (ρ j) (hρ j)
  have hrec := fun j => P562.recordOf_measurable hB c (P j) (ρ j) (hρ j)
  have hseeds := P562.blockSeedsLaw_probability
  rw [ae_all_iff]
  intro i
  by_cases hi : c.sweepRetained i.val
  · exact .of_forall fun e h => (h hi).elim
  have hread : Continuous fun e : ChartRecord c => e.1.1.2.1 i.val :=
    (continuous_apply i.val).comp continuous_fst.fst.snd.fst
  have key : ∀ ε : ℝ, 0 < ε → R {e | e.1.1.2.1 i.val ≤ 0} ≤ ENNReal.ofReal (4 * ε) := by
    intro ε hε
    obtain ⟨K, hK⟩ := read_tight _ R hprob hRp hR (rowRead c) (rowRead_continuous c)
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, P₀, hκ, hlow⟩ := hl K
    let ε₁ := min ε (ε * κ)
    have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
    obtain ⟨δ, P₁, hδ, hshort⟩ := hsm i hi ε₁ hε₁
    have hop : IsOpen {e : ChartRecord c | e.1.1.2.1 i.val < δ} :=
      isOpen_lt hread continuous_const
    have hd := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c κ hκ).comp hP))
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine (measure_mono fun e (he : _ ≤ (0:ℝ)) => he.trans_lt hδ).trans
      (open_le _ R hprob hRp hR _ hop _ ?_)
    filter_upwards [hK, hd, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀,
      hP.eventually_ge_atTop P₁] with j h1 h2 h3 h4 h5
    have hT := peelingTime_pos h3
    have := (P562.CompletedReferenceProbability_of c hc (P j) h3).1
    let S : Set (RawChartKey c) := {k | ((k.2.2.2 i).length : ℝ) < δ * F05.peelingTime (P j)}
    let A : Set (BlockAtoms c) := {a | (K:ℝ) ≤ ∑ b, ∑ i, |rowsOf c (P j) a b i|}
    let D : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c (P j) a}
    have e1 : completedRecordLaw c (P j) (ρ j) {e | e.1.1.2.1 i.val < δ} =
        completedReferenceLaw c (P j) S := by
      rw [completedRecordLaw, Measure.map_apply (hrec j) hop.measurableSet]
      have h : recordOf c (P j) (ρ j) ⁻¹' {e | e.1.1.2.1 i.val < δ} = S ×ˢ univ := by
        ext z
        simp only [mem_preimage, mem_ofPred_eq, record_duration c _ _ z i hi, mem_prod, mem_univ,
          and_true, S]
        exact div_lt_iff₀ hT
      rw [h, Measure.prod_prod, measure_univ, mul_one]
    have e2 : (Measure.pi fun b => referenceBlockLaw c b (P j)) A ≤ ENNReal.ofReal ε := by
      rw [← ref_fst c hc (P j) h3 A]
      refine le_trans (le_of_eq ?_) h1.le
      rw [completedRecordLaw, Measure.map_apply (hrec j)
        (isClosed_le continuous_const (rowRead_continuous c)).measurableSet]
      congr 1
      ext z
      have h : rowRead c (recordOf c (P j) (ρ j) z) = ∑ b, ∑ i, |rowsOf c (P j) z.1.1 b i| :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
          congrArg abs (parameter_row c (P j) b (z.1.1 b) i)
      simp only [mem_ofPred_eq, mem_preimage, A, h]
    have e3 := short_reference c hc (P j) h3 i δ κ ε hκ hε (A ∪ D) (by
      intro a ha hq
      rw [mem_union, not_or] at hq
      refine hlow (P j) h4 h3 a ha (fun b i => ?_) (not_le.1 hq.2).le
      refine le_trans ?_ (not_le.1 hq.1).le
      exact (Finset.single_le_sum (f := fun i => |rowsOf c (P j) a b i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun b => ∑ i, |rowsOf c (P j) a b i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)))
    have e4 : (Measure.pi fun b => referenceBlockLaw c b (P j))
        {a | ENNReal.ofReal (ε * κ) ≤ shortTotal c (P j) a i δ} ≤ ENNReal.ofReal ε :=
      (measure_mono fun a (ha : _ ≤ _) =>
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ha).trans
        ((hshort (P j) h5 h3).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    rw [e1]
    calc _ ≤ _ := e3
      _ ≤ (ENNReal.ofReal ε + ENNReal.ofReal ε) + ENNReal.ofReal ε + ENNReal.ofReal ε :=
        add_le_add (add_le_add ((measure_union_le _ _).trans (add_le_add e2 h2)) e4) le_rfl
      _ = ENNReal.ofReal (4 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le,
          ← ENNReal.ofReal_add (by positivity) hε.le]
        congr 1; ring
  have hz : R {e | e.1.1.2.1 i.val ≤ 0} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    have := key (ε/4) (by positivity)
    rwa [show 4 * ((ε:ℝ)/4) = ε by ring, ENNReal.ofReal_coe_nnreal] at this
  have : ∀ᵐ e ∂ R, 0 < e.1.1.2.1 i.val := by
    rw [ae_iff]; simpa only [not_lt] using hz
  filter_upwards [this] with e he _ using he

end CriticalFK.P1298
