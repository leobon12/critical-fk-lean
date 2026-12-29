import CriticalFK.P1298Rows
import CriticalFK.P1298Fibre

/-! At every reference weak limit the block parameters are read from the scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

/-- Laws whose mass of an open set tends to zero give it no mass in the limit. -/
theorem limit_null {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] (μ : ℕ → Measure X) (ν : Measure X)
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : IsProbabilityMeasure ν)
    (h : S03.WeakLimit μ ν) (G : Set X) (hG : IsOpen G)
    (h0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, μ j G ≤ ε) : ν G = 0 :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]; exact open_le μ ν hμ hν h G hG ε (h0 ε hε)) zero_le

/-- Sum of the nuisance discrepancies in the record. -/
def nuisanceRead (c : FiniteChartCode) (e : ChartRecord c) : ℝ :=
  ∑ j : Fin c.key.schema.chunks, |e.1.2 j.val|

theorem nuisanceRead_continuous (c : FiniteChartCode) : Continuous (nuisanceRead c) :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j.val).comp continuous_fst.snd).abs

theorem nuisanceSize_read (c : FiniteChartCode) (P : ℝ) (hP : 0 < P)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) :
    nuisanceSize c P z.1.2 = nuisanceRead c (recordOf c P r z) / Real.sqrt P := by
  unfold nuisanceSize nuisanceRead
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (recordOf c P r z).1.2 j.val = (z.1.2.1 j : ℝ) / Real.sqrt P := by
    simp only [recordOf, keyNuisance, j.isLt, dite_true, Fin.eta]
  rw [h, abs_div, abs_of_nonneg (Real.sqrt_nonneg P), div_div, Real.mul_self_sqrt hP.le]

/-- Tightness of one real reading along a weakly convergent sequence. -/
theorem read_tight {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] (μ : ℕ → Measure X) (ν : Measure X)
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : IsProbabilityMeasure ν)
    (h : S03.WeakLimit μ ν) (g : X → ℝ) (hg : Continuous g) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ j in atTop, μ j {x | (K : ℝ) ≤ g x} < ε := by
  have ht : Tendsto (fun K : ℕ => ν {x | (K : ℝ) ≤ g x}) atTop
      (𝓝 (ν (⋂ K : ℕ, {x | (K : ℝ) ≤ g x}))) :=
    tendsto_measure_iInter_atTop
      (fun K => (isClosed_le continuous_const hg).measurableSet.nullMeasurableSet)
      (fun a b hab x hx => show (a : ℝ) ≤ g x from (Nat.cast_le.2 hab).trans hx) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ K : ℕ, {x | (K : ℝ) ≤ g x}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (g x)
    exact absurd (mem_iInter.1 hx K) (not_le.2 hK)
  rw [he, measure_empty] at ht
  obtain ⟨K, hK⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨K, closed_eventually μ ν hμ hν h _ (isClosed_le continuous_const hg) ε hK⟩

theorem ref_fst (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (S : Set (BlockAtoms c)) :
    ((completedReferenceLaw c P).prod (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw))
      {z | z.1.1 ∈ S} = (Measure.pi fun b => referenceBlockLaw c b P) S := by
  have := P562.blockSeedsLaw_probability
  have := (P562.CompletedReferenceProbability_of c hc P hP).1
  have h : {z : RawChartKey c × (Fin c.blocks → BlockSeeds) | z.1.1 ∈ S} =
      (Prod.fst ⁻¹' S) ×ˢ univ := by ext z; simp
  rw [h, Measure.prod_prod, measure_univ, mul_one,
    ← (P562.CompletedReferenceProbability_of c hc P hP).2,
    Measure.map_apply measurable_fst (Set.to_countable _).measurableSet]

/-- **Parameter support.** -/
theorem parameter_support (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (hc : c.Separable)
    (hdisc : DiscrepancyVanishes c) (hsupp : BlocksSupported c)
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (ρ : ℕ → (b : Fin c.blocks) → LocalReading c b) (hρ : ∀ j b, Measurable (ρ j b))
    (R : Measure (ChartRecord c)) (hRp : IsProbabilityMeasure R)
    (hR : S03.WeakLimit (fun j => completedRecordLaw c (P j) (ρ j)) R) :
    ∀ᵐ e ∂ R, ∀ b, (e.2 b).1 = scaleParameter c b e.1.1 := by
  have hprob := fun j => completedRecord_probability' hB c (P j) (ρ j) (hρ j)
  have hseeds := P562.blockSeedsLaw_probability
  let μ : ℕ → Measure (RawChartKey c × (Fin c.blocks → BlockSeeds)) := fun j =>
    (completedReferenceLaw c (P j)).prod (Measure.pi fun _ => blockSeedsLaw)
  have hrec := fun j => P562.recordOf_measurable hB c (P j) (ρ j) (hρ j)
  have hgood : ∀ j, 1 < P j → ∀ᵐ z ∂μ j, z.1.1 ∈ supported c ∧
      z.1.2.2.1 ∈ completionFiber c z.1.1 z.1.2.1 := fun j hj => by
    have := (P562.CompletedReferenceProbability_of c hc (P j) hj).1
    exact Measure.quasiMeasurePreserving_fst.ae (key_ae c hc hsupp (P j) hj)
  have hs := scaleParameter_continuous c
  rw [ae_all_iff]
  intro b
  have hpc : Continuous fun e : ChartRecord c => (e.2 b).1 :=
    ((continuous_apply b).comp continuous_snd).fst
  have hqc : Continuous fun e : ChartRecord c => scaleParameter c b e.1.1 :=
    (hs b).comp continuous_fst.fst
  have hpath : ∀ᵐ e ∂ R, (e.2 b).1.2 = (scaleParameter c b e.1.1).2 := by
    rw [ae_iff]
    have hop : IsOpen {e : ChartRecord c | ¬ (e.2 b).1.2 = (scaleParameter c b e.1.1).2} :=
      isOpen_ne_fun hpc.snd hqc.snd
    refine limit_null _ R hprob hRp hR _ hop fun ε _ => ?_
    refine .of_forall fun j => ?_
    rw [completedRecordLaw, Measure.map_apply (hrec j) hop.measurableSet]
    have he : recordOf c (P j) (ρ j) ⁻¹' {e : ChartRecord c |
        ¬ (e.2 b).1.2 = (scaleParameter c b e.1.1).2} = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hz (parameter_path c hc (P j) z.1 b)
    rw [he, measure_empty]; exact zero_le
  have hnum : ∀ i, ∀ᵐ e ∂ R, (e.2 b).1.1 i = (scaleParameter c b e.1.1).1 i := by
    intro i
    let φ : ChartRecord c → ℝ := fun e => |(e.2 b).1.1 i - (scaleParameter c b e.1.1).1 i|
    have hφ : Continuous φ :=
      (((continuous_apply i).comp hpc.fst).sub ((continuous_apply i).comp hqc.fst)).abs
    have key : ∀ n : ℕ, R {e | 1 / ((n : ℝ) + 1) < φ e} = 0 := by
      intro n
      set δ : ℝ := 1 / ((n : ℝ) + 1) with hδdef
      have hδ : 0 < δ := by positivity
      have hop : IsOpen {e | δ < φ e} := isOpen_lt continuous_const hφ
      refine limit_null _ R hprob hRp hR _ hop fun ε hε => ?_
      set C : ℝ := rowConst c + 1
      have hC : 0 < C := by have := rowConst_nonneg c; positivity
      have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
      obtain ⟨K, hK⟩ := read_tight _ R hprob hRp hR (nuisanceRead c)
        (nuisanceRead_continuous c) (ε/2) hε2
      have hd := (ENNReal.tendsto_nhds_zero.1 ((hdisc (δ/(3*C)) (by positivity)).comp hP))
        (ε/2) hε2
      have hsq : ∀ᶠ j in atTop, (K : ℝ) * (3*C) / δ ≤ Real.sqrt (P j) :=
        (Real.tendsto_sqrt_atTop.comp hP).eventually_ge_atTop _
      filter_upwards [hK, hd, hsq, hP.eventually_gt_atTop 1,
        hP.eventually_gt_atTop (3*C/δ)] with j h1 h2 h3 h4 h5
      have hPj : 0 < P j := by linarith
      rw [completedRecordLaw, Measure.map_apply (hrec j)
        (isClosed_le continuous_const (nuisanceRead_continuous c)).measurableSet] at h1
      rw [completedRecordLaw, Measure.map_apply (hrec j) hop.measurableSet]
      have hsub : ∀ᵐ z ∂μ j, z ∈ recordOf c (P j) (ρ j) ⁻¹' {e | δ < φ e} →
          z ∈ (recordOf c (P j) (ρ j) ⁻¹' {e | (K : ℝ) ≤ nuisanceRead c e}) ∪
            {z | z.1.1 ∈ {a | δ/(3*C) ≤ discrepancySize c (P j) a}} := by
        filter_upwards [hgood j h4] with z hz hz1
        by_contra hn
        simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_le] at hn hz1
        obtain ⟨n1, n2⟩ := hn
        have hcl := parameter_close c hc (P j) hPj z.1 hz.1 hz.2 b i
        have q1 : nuisanceSize c (P j) z.1.2 < δ/(3*C) := by
          rw [nuisanceSize_read c (P j) hPj (ρ j) z, div_lt_iff₀ (Real.sqrt_pos.2 hPj)]
          refine n1.trans_le ?_
          rw [div_le_iff₀ hδ] at h3
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        have q2 : 1 / P j < δ/(3*C) := by
          rw [div_lt_div_iff₀ hPj (by positivity), one_mul]
          rw [div_lt_iff₀ hδ] at h5; linarith
        have q0 : 0 ≤ nuisanceSize c (P j) z.1.2 := by unfold nuisanceSize; positivity
        have q3 := discrepancySize_nonneg c (P j) z.1.1
        have q4 : 0 < 1 / P j := by positivity
        have : φ (recordOf c (P j) (ρ j) z) ≤ C * (nuisanceSize c (P j) z.1.2 +
            discrepancySize c (P j) z.1.1 + 1 / P j) :=
          hcl.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (by positivity))
        have q5 : C * (nuisanceSize c (P j) z.1.2 +
            discrepancySize c (P j) z.1.1 + 1 / P j) < C * (3 * (δ/(3*C))) :=
          mul_lt_mul_of_pos_left (by linarith) hC
        have q6 : C * (3 * (δ/(3*C))) = δ := by field_simp
        linarith
      calc _ ≤ _ := measure_mono_ae hsub
        _ ≤ ε/2 + ε/2 := (measure_union_le _ _).trans (add_le_add h1.le (by
            have := ref_fst c hc (P j) h4 {a | δ/(3*C) ≤ discrepancySize c (P j) a}
            exact this.le.trans h2))
        _ = ε := ENNReal.add_halves ε
    have hall : ∀ᵐ e ∂ R, ∀ n : ℕ, ¬ 1 / ((n : ℝ) + 1) < φ e := by
      rw [ae_all_iff]; intro n; rw [ae_iff]; simpa using key n
    filter_upwards [hall] with e he
    have h0 : φ e ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      fun n => not_lt.1 (he n)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  filter_upwards [hpath, ae_all_iff.2 hnum] with e h1 h2
  exact Prod.ext (funext h2) h1

end CriticalFK.P1298
