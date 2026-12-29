import CriticalFK.P1704Chart

/-! P1704: the law of the finite map stays `pairLaw` when its marks are drawn again. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01

/-- The mean of g over new area marks. -/
def meanMarks (g : PalmSample → ℝ≥0∞) (z : PalmSample) : ℝ≥0∞ := ∫⁻ m, g (remark z m) ∂ST1.markMeasure (mapOf z).val

theorem mean_at {g : PalmSample → ℝ≥0∞} (hg : Measurable g) (k : ℕ) (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k)) :
    Measurable fun u : Seeds => ∫⁻ m, g ⟨k,((⟨c,m⟩,u),d)⟩ ∂ST1.markMeasure (ST1.representative c).1.val := by
  have hs : Measurable fun v : Seeds × ST1.MarkTriple (ST1.representative c).1.val => (v.2,v.1) := measurable_swap
  have hj : Measurable fun v : Seeds × ST1.MarkTriple (ST1.representative c).1.val => g ⟨k,((⟨c,v.2⟩,v.1),d)⟩ :=
    (hg.comp (embed_measurable k c d)).comp hs
  exact Measurable.lintegral_prod_right' (ν := ST1.markMeasure (ST1.representative c).1.val) hj

/-- The mean read from the map, the flag and the seeds. -/
def meanAt (g : PalmSample → ℝ≥0∞) (k : ℕ) (q : ST1.F (ST4.size k) × (ST1.Flag (ST4.size k) × Seeds)) : ℝ≥0∞ :=
  ∫⁻ m, g ⟨k,((⟨q.1,m⟩,q.2.2),q.2.1)⟩ ∂ST1.markMeasure (ST1.representative q.1).1.val

theorem meanAt_measurable {g : PalmSample → ℝ≥0∞} (hg : Measurable g) (k : ℕ) : Measurable (meanAt g k) := by
  refine measurable_from_prod_countable_right fun c => ?_
  have h : Measurable fun v : ST1.Flag (ST4.size k) × Seeds => meanAt g k (c,v) :=
    measurable_from_prod_countable_right fun d => mean_at hg k c d
  exact h

theorem meanMarks_eq (g : PalmSample → ℝ≥0∞) (k : ℕ) (x : FiniteSample k × ST1.Flag (ST4.size k)) :
    meanMarks g ⟨k,x⟩ = meanAt g k (x.1.1.1,(x.2,x.1.2)) := rfl

theorem reading_measurable (k : ℕ) :
    Measurable fun x : FiniteSample k × ST1.Flag (ST4.size k) => (x.1.1.1,(x.2,x.1.2)) := by
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  exact (hc.comp measurable_fst.fst).prodMk (measurable_snd.prodMk measurable_fst.snd)

theorem meanMarks_measurable {g : PalmSample → ℝ≥0∞} (hg : Measurable g) : Measurable (meanMarks g) := by
  refine P191.measurable_sigma_out _ fun k => ?_
  simp only [meanMarks_eq]
  exact (meanAt_measurable hg k).comp (reading_measurable k)

theorem lintegral_source {g : PalmSample → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z, g z ∂palmSource =
    ∑' k, ∑ c : ST1.F (ST4.size k), ((ST1.FiniteModel.classWeight c : ℝ≥0∞) / ST1.FiniteModel.partitionFunction (ST4.size k)) *
      ∫⁻ q : Seeds × ST1.Flag (ST4.size k), ∫⁻ m, g ⟨k,((⟨c,m⟩,q.1),q.2)⟩ ∂ST1.markMeasure (ST1.representative c).1.val
        ∂(seedsLaw.prod Measure.count) := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  rw [palmSource, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  have hk : Measurable fun x : FiniteSample k × ST1.Flag (ST4.size k) => g ⟨k,x⟩ := hg.comp (P191.measurable_sigma_in k)
  rw [lintegral_map hg (P191.measurable_sigma_in k)]
  let F : ST1.Sample (ST4.size k) × (Seeds × ST1.Flag (ST4.size k)) → ℝ≥0∞ := fun x => g ⟨k,((x.1,x.2.1),x.2.2)⟩
  have hF : Measurable F := hk.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have hs : SFinite (ST1.sampleMeasure (ST4.size k)) := by
    have : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size k)) := P266.sampleMeasure_probability _
    infer_instance
  have h1 : ∫⁻ x, g ⟨k,x⟩ ∂((finiteLaw k).prod Measure.count) = ∫⁻ x, F x ∂((ST1.sampleMeasure (ST4.size k)).prod
      (seedsLaw.prod Measure.count)) :=
    ((measurePreserving_prodAssoc (ST1.sampleMeasure (ST4.size k)) seedsLaw Measure.count).lintegral_comp hF)
  rw [h1, lintegral_prod _ hF.aemeasurable, ST1.sampleMeasure, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : Measurable (Sigma.mk c : _ → ST1.Sample (ST4.size k)) := P191.measurable_sigma_in c
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF.lintegral_prod_right' hc]
  refine congrArg _ (lintegral_lintegral_swap ?_)
  exact (hF.comp ((hc.comp measurable_fst).prodMk measurable_snd)).aemeasurable

theorem source_redraw {g : PalmSample → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z, meanMarks g z ∂palmSource = ∫⁻ z, g z ∂palmSource := by
  rw [lintegral_source hg, lintegral_source (meanMarks_measurable hg)]
  refine tsum_congr fun k => Finset.sum_congr rfl fun c _ => congrArg _ (lintegral_congr fun q => ?_)
  have h : ∀ m : ST1.MarkTriple (ST1.representative c).1.val, meanMarks g ⟨k,((⟨c,m⟩,q.1),q.2)⟩ =
      ∫⁻ m, g ⟨k,((⟨c,m⟩,q.1),q.2)⟩ ∂ST1.markMeasure (ST1.representative c).1.val := fun _ => rfl
  simp only [h]
  rw [lintegral_const, measure_univ, mul_one]

/-- **The marks of a finite map of law `pairLaw` may be drawn again.** -/
theorem pair_redraw (P : ℝ) {g : PalmSample → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, meanMarks g z ∂pairLaw P = ∫⁻ z, g z ∂pairLaw P := by
  have hw := P505.palmWeight_measurable P
  have h : (palmWeight P) * meanMarks g = meanMarks (palmWeight P * g) := by
    funext z
    have h1 : Measurable fun m : Marks z => g (remark z m) :=
      hg.comp ((embed_measurable z.1 z.2.1.1.1 z.2.2).comp (measurable_id.prodMk measurable_const))
    exact (lintegral_const_mul (palmWeight P z) h1).symm
  unfold pairLaw S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw hg,
    lintegral_withDensity_eq_lintegral_mul _ hw (meanMarks_measurable hg), h, source_redraw (hw.mul hg)]

end CriticalFK.P1704
#print axioms CriticalFK.P1704.pair_redraw
