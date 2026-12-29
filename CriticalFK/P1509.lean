import CriticalFK.P1509Event
import CriticalFK.P1332Plan
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1428Main
import CriticalFK.P1429
import CriticalFK.P1430Density

/-! `P1332.Gap2`: the duration cutoff loses little mass, uniformly along the extraction. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1509
open I01 P1297 P1298 P1332 P1431

theorem rowDensity (c : FiniteChartCode) (hc : c.Separable) : RowDensity c :=
  P1430.Gap5_of P1427.Gap2_of c hc

theorem lowerMass (c : FiniteChartCode) (hc : c.Separable) : LowerMass c :=
  lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc)

/-- Sum of the absolute row numbers of all blocks. -/
def rowSum (c : FiniteChartCode) (y : RowNumbers c) : ℝ := ∑ b, ∑ i, |y b i|

theorem rowSum_bound (c : FiniteChartCode) (y : RowNumbers c) (b : Fin c.blocks)
    (i : Fin (c.dim b)) : |y b i| ≤ rowSum c y :=
  (Finset.single_le_sum (f := fun i => |y b i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun b => ∑ i, |y b i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))

theorem rowSum_continuous (c : FiniteChartCode) : Continuous (rowSum c) :=
  continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_apply b)).abs

/-- The rows are tight along the extraction. -/
theorem rows_tight (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℕ → ℝ)
    (r : ℕ → (b : Fin c.blocks) → LocalReading c b) (hr : ∀ j b, Measurable (r j b))
    (ν : Fin c.blocks → Measure (BlockParameter × BlockPayload))
    (hν : ∀ b, IsProbabilityMeasure (ν b))
    (hw : ∀ b, S03.WeakLimit (fun j => referencePairLaw c b (P j) (r j b)) (ν b))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ j in atTop, (Measure.pi fun b => referenceBlockLaw c b (P j))
      {a | (K:ℝ) ≤ rowSum c (rowsOf c (P j) a)} ≤ ε := by
  have hm := fun j => blockRead_measurable hB c (P j) (r j) (hr j)
  have hg : Continuous fun x : BlockReadings c => rowSum c (readingRows c x) :=
    (rowSum_continuous c).comp (readingRows_continuous c)
  obtain ⟨K, hK⟩ := read_tight _ (Measure.pi ν)
    (fun j => (Measure.isProbabilityMeasure_map_iff (hm j).aemeasurable).2 inferInstance)
    inferInstance (blockRead_weak hB c P r hr ν hν hw) _ hg ε hε
  refine ⟨K, hK.mono fun j hj => le_trans (le_of_eq ?_) hj.le⟩
  have := P562.blockSeedsLaw_probability
  have := fun b => blockLaw_probability c b (P j)
  rw [Measure.map_apply (hm j) (isClosed_le continuous_const hg).measurableSet]
  have h : blockRead c (P j) (r j) ⁻¹' {x | (K:ℝ) ≤ rowSum c (readingRows c x)} =
      {a | (K:ℝ) ≤ rowSum c (rowsOf c (P j) a)} ×ˢ univ := by
    ext t
    have h1 : readingRows c (blockRead c (P j) (r j) t) = rowsOf c (P j) t.1 :=
      rowsFrom_params c (P j) t.1
    simp only [mem_preimage, mem_ofPred_eq, h1, mem_prod, mem_univ, and_true]
  rw [h, blockTapeLaw, Measure.prod_prod, measure_univ, mul_one]

/-- A nuisance sweep has its length in a set of few counts with small probability. -/
theorem length_small (c : FiniteChartCode) (hc : c.Separable) (P : ℕ → ℝ)
    (hP : Tendsto P atTop atTop)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, ∀ᶠ j in atTop,
      (Measure.pi fun b => referenceBlockLaw c b (P j))
        {a | (K:ℝ) ≤ rowSum c (rowsOf c (P j) a)} ≤ ε)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ E : ℕ → Prop, FewCounts E η (P j) →
      completedReferenceLaw c (P j) {k | E (k.2.2.2 i).length} ≤ ENNReal.ofReal (4 * ε) := by
  obtain ⟨K, hK⟩ := ht (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨κ, P₀, hκ, hlow⟩ := lowerMass c hc K
  have hε₁ : 0 < min ε (ε * κ) := lt_min hε (by positivity)
  obtain ⟨η, P₁, hη, hsm⟩ := event_small c hc (rowDensity c hc) i hi _ hε₁
  have hd := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c κ hκ).comp hP))
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hK, hd, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀,
    hP.eventually_ge_atTop P₁] with j h1 h2 h3 h4 h5 E hE
  let A : Set (BlockAtoms c) := {a | (K:ℝ) ≤ rowSum c (rowsOf c (P j) a)}
  let D : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c (P j) a}
  have e3 := event_reference c hc (P j) h3 i E κ ε hκ hε (A ∪ D) (by
    intro a ha hq
    rw [mem_union, not_or] at hq
    exact hlow (P j) h4 h3 a ha (fun b i => (rowSum_bound c _ b i).trans (not_le.1 hq.1).le)
      (not_le.1 hq.2).le)
  have e4 : (Measure.pi fun b => referenceBlockLaw c b (P j))
      {a | ENNReal.ofReal (ε * κ) ≤ eventTotal c (P j) a i E} ≤ ENNReal.ofReal ε :=
    (measure_mono fun a (ha : _ ≤ _) =>
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ha).trans
      ((hsm (P j) h5 h3 E hE).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  calc _ ≤ _ := e3
    _ ≤ (ENNReal.ofReal ε + ENNReal.ofReal ε) + ENNReal.ofReal ε + ENNReal.ofReal ε :=
      add_le_add (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) e4) le_rfl
    _ = ENNReal.ofReal (4 * ε) := by
      rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le,
        ← ENNReal.ofReal_add (by positivity) hε.le]
      congr 1; ring

/-- The cutoff is one between 2/(m+1) and m+1. -/
theorem timeCut_one (m : ℕ) (t : ℝ) (h1 : 2 / ((m:ℝ) + 1) ≤ t) (h2 : t ≤ (m:ℝ) + 1) :
    timeCut m t = 1 := by
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have h3 : 2 ≤ t * ((m:ℝ) + 1) := (div_le_iff₀ hm).1 h1
  have h4 : t / ((m:ℝ) + 1) ≤ 1 := (div_le_one hm).2 h2
  rw [timeCut, min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right zero_le_one,
    one_mul]

/-- Lengths at which the cutoff can differ from one. -/
def cutLengths (m : ℕ) (P : ℝ) (n : ℕ) : Prop :=
  (n : ℝ) < 2 / ((m:ℝ) + 1) * F05.peelingTime P ∨ ((m:ℝ) + 1) * F05.peelingTime P < (n : ℝ)

/-- The cutoff error is at most the sum of the probabilities of extreme lengths. -/
theorem cutoffError_le (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (m : ℕ) (P : ℝ)
    (hP : 1 < P) (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    ENNReal.ofReal (cutoffError c m P r) ≤ ∑ i : FreeSweep c,
      completedReferenceLaw c P {k | cutLengths m P (k.2.2.2 i.1).length} := by
  have := completedRecord_probability' hB c P r hr
  have := P562.blockSeedsLaw_probability
  have := completedReference_probability c P
  have hT := peelingTime_pos hP
  let B : Set (ChartRecord c) := {e | durationCut c m e.1 ≠ 1}
  have hψ : Measurable fun e : ChartRecord c => durationCut c m e.1 :=
    (durationCut_continuous c m).measurable.comp measurable_fst
  have hBm : MeasurableSet B := (hψ (measurableSet_singleton 1)).compl
  have h1 : cutoffError c m P r ≤ (completedRecordLaw c P r).real B := by
    rw [← integral_indicator_one hBm]
    refine integral_mono (bdd_integrable _ (measurable_const.sub hψ) 1 fun e => ?_)
      ((integrable_const (1:ℝ)).indicator hBm) fun e => ?_
    · have h := durationCut_mem c m e.1
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    · by_cases he : e ∈ B
      · rw [indicator_of_mem he]
        have h := durationCut_mem c m e.1
        change 1 - durationCut c m e.1 ≤ 1
        linarith [h.1]
      · rw [indicator_of_notMem he]
        have h : durationCut c m e.1 = 1 := not_not.1 he
        change 1 - durationCut c m e.1 ≤ 0
        linarith
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_measureReal, completedRecordLaw,
    Measure.map_apply (P562.recordOf_measurable hB c P r hr) hBm]
  have hsub : recordOf c P r ⁻¹' B ⊆ ⋃ i : FreeSweep c,
      {k : RawChartKey c | cutLengths m P (k.2.2.2 i.1).length} ×ˢ univ := by
    intro z hz
    by_contra hn
    refine hz ?_
    unfold durationCut
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hi
    · rfl
    · have h2 : ¬ cutLengths m P (z.1.2.2.2 i).length := fun h =>
        hn (mem_iUnion.2 ⟨⟨i, hi⟩, h, mem_univ _⟩)
      unfold cutLengths at h2
      rw [not_or, not_lt, not_lt] at h2
      rw [record_duration c P r z i hi]
      exact timeCut_one m _ ((le_div_iff₀ hT).2 h2.1) ((div_le_iff₀ hT).2 h2.2)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.prod_prod, measure_univ, mul_one]

theorem cut_rate : Tendsto (fun m : ℕ => 2 / ((m:ℝ) + 1) + 2 * Real.exp (4 - ((m:ℝ) + 1)))
    atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (m:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => 4 - ((m:ℝ) + 1)) atTop atBot :=
    tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp h)
  simpa using (h.const_div_atTop 2).add ((Real.tendsto_exp_atBot.comp h1).const_mul 2)

/-- **Removal of the duration cutoff.** -/
theorem Gap2_of (hB : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P1332.Gap2 := by
  intro Ω _ p F L hex c hc ε hε
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  have ht := rows_tight hB c p.scale (fun j => F j c) (fun j b => hex.2.1.1 j c b) (L.reference c)
    (fun b => (hex.2.2.1 c b).1) fun b => (hex.2.2.1 c b).2
  let N : ℝ := Fintype.card (FreeSweep c)
  let ε' := ε / (8 * (N + 1))
  have hN : 0 ≤ N := by positivity
  have hε' : 0 < ε' := by positivity
  choose η hη hs using fun i : FreeSweep c => length_small c hc p.scale hP ht i.1 i.2 ε' hε'
  obtain ⟨m, hm⟩ := (eventually_all.2 fun i : FreeSweep c =>
    cut_rate.eventually (gt_mem_nhds (hη i))).exists
  refine ⟨m, ?_⟩
  filter_upwards [eventually_all.2 hs, hP.eventually_gt_atTop 1] with j h1 h2
  have hT := peelingTime_pos h2
  have h3 : ENNReal.ofReal (cutoffError c m (p.scale j) (F j c)) ≤ ENNReal.ofReal (N * (4 * ε')) := by
    refine (cutoffError_le hB c m _ h2 _ (hex.2.1.1 j c)).trans ?_
    refine (Finset.sum_le_sum fun i _ => h1 i (cutLengths m (p.scale j)) ?_).trans (le_of_eq ?_)
    · exact (few_outside _ h2 (2 / ((m:ℝ) + 1)) ((m:ℝ) + 1) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hm i).le hT.le))
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h5 : N * (4 * ε') = N / (N + 1) * (ε / 2) := by simp only [ε']; field_simp; ring
  have h6 : N / (N + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [h5] at h4
  nlinarith

end CriticalFK.P1509
