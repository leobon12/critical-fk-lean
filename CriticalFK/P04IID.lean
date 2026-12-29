import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace CriticalFK.P04

/-- Every fixed positive-mass measurable set is hit by iid samples. -/
lemma iid_ae_hits {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Y)
    (Z : ℕ → Ω → Y) (hZ : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hlaw : ∀ n, P.map (Z n) = ν) {s : Set Y} (hs : MeasurableSet s)
    (hpos : ν s ≠ 0) : ∀ᵐ ω ∂P, ∃ n, Z n ω ∈ s := by
  let E : ℕ → Set Ω := fun n => Z n ⁻¹' s
  have hE : ∀ n, MeasurableSet (E n) := fun n => hZ n hs
  have hEmass (n : ℕ) : P (E n) = ν s := by
    rw [← hlaw n, Measure.map_apply (hZ n) hs]
  have hEi : iIndepSet E P := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro t
    exact hind.measure_inter_preimage_eq_mul t (sets := fun _ => s) (fun _ _ => hs)
  have hsum : ∑' n, P (E n) = ∞ := by
    simp_rw [hEmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hlim : ∀ᵐ ω ∂P, ω ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hE)).2
      (measure_limsup_eq_one hE hEi hsum)
  filter_upwards [hlim] with ω hω
  exact (mem_limsup_iff_frequently_mem.1 hω).exists

/-- In a second-countable space the sample range is almost surely dense in the support. -/
lemma iid_ae_support_subset_closure_range {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [TopologicalSpace Y]
    [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Y)
    (Z : ℕ → Ω → Y) (hZ : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hlaw : ∀ n, P.map (Z n) = ν) :
    ∀ᵐ ω ∂P, ν.support ⊆ closure (range (fun n => Z n ω)) := by
  have hhit : ∀ U : countableBasis Y,
      ∀ᵐ ω ∂P, ν U.val ≠ 0 → ∃ n, Z n ω ∈ U.val := by
    intro U
    by_cases hpos : ν U.val = 0
    · exact Eventually.of_forall fun _ h => (h hpos).elim
    · filter_upwards [iid_ae_hits P ν Z hZ hind hlaw
        ((isBasis_countableBasis Y).isOpen U.property).measurableSet hpos] with ω hω
      exact fun _ => hω
  filter_upwards [ae_all_iff.2 hhit] with ω hω
  intro x hx
  rw [(isBasis_countableBasis Y).mem_closure_iff]
  intro U hU hxU
  have hpos : ν U ≠ 0 := ne_of_gt <|
    (Measure.mem_support_iff_forall x).1 hx U
      (((isBasis_countableBasis Y).isOpen hU).mem_nhds hxU)
  obtain ⟨n, hn⟩ := hω ⟨U, hU⟩ hpos
  exact ⟨Z n ω, hn, mem_range_self n⟩

/-- The pointwise almost-sure dichotomy, stronger than the probability-one criterion. -/
lemma iid_range_dichotomy {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Y) [IsProbabilityMeasure ν] (Z : ℕ → Ω → Y)
    (hZ : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hlaw : ∀ n, P.map (Z n) = ν) :
    ∀ᵐ ω ∂P, (range (fun n => Z n ω)).Finite ↔
      ∃ s : Set Y, s.Finite ∧ ν s = 1 := by
  let := upgradeStandardBorel Y
  have hforward : ∀ᵐ ω ∂P, (range (fun n => Z n ω)).Finite →
      ∃ s : Set Y, s.Finite ∧ ν s = 1 := by
    filter_upwards [iid_ae_support_subset_closure_range P ν Z hZ hind hlaw] with ω hω hf
    have hs : ν.support ⊆ range (fun n => Z n ω) := by
      simpa only [hf.isClosed.closure_eq] using hω
    refine ⟨range (fun n => Z n ω), hf, ?_⟩
    exact (mem_ae_iff_prob_eq_one hf.measurableSet).1
      (Filter.mem_of_superset ν.support_mem_ae hs)
  have hbackward : ∀ᵐ ω ∂P, (∃ s : Set Y, s.Finite ∧ ν s = 1) →
      (range (fun n => Z n ω)).Finite := by
    by_cases h : ∃ s : Set Y, s.Finite ∧ ν s = 1
    · obtain ⟨s, hs, hmass⟩ := h
      have heach (n : ℕ) : ∀ᵐ ω ∂P, Z n ω ∈ s := by
        apply (mem_ae_iff_prob_eq_one (hZ n hs.measurableSet)).2
        rw [← Measure.map_apply (hZ n) hs.measurableSet, hlaw n]
        exact hmass
      filter_upwards [ae_all_iff.2 heach] with ω hω _
      exact hs.subset (range_subset_iff.2 hω)
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hforward, hbackward] with ω hf hb using ⟨hf, hb⟩

/-- T7.24a (p. 135), with no deterministic bound on the size of the sample range. -/
theorem iid_finite_range_iff {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Y) [IsProbabilityMeasure ν] (Z : ℕ → Ω → Y)
    (hZ : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hlaw : ∀ n, P.map (Z n) = ν) :
    (∀ᵐ ω ∂P, (range (fun n => Z n ω)).Finite) ↔
      ∃ s : Set Y, s.Finite ∧ ν s = 1 := by
  have hd := iid_range_dichotomy P ν Z hZ hind hlaw
  constructor
  · intro hf
    obtain ⟨ω, hω, hωf⟩ := (hd.and hf).exists
    exact hω.1 hωf
  · intro hs
    exact hd.mono fun _ h => h.2 hs

/-- A common law without finite support gives infinitely many distinct samples almost surely. -/
theorem iid_infinite_range {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Y) [IsProbabilityMeasure ν] (Z : ℕ → Ω → Y)
    (hZ : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hlaw : ∀ n, P.map (Z n) = ν)
    (hν : ¬ ∃ s : Set Y, s.Finite ∧ ν s = 1) :
    ∀ᵐ ω ∂P, (range (fun n => Z n ω)).Infinite := by
  filter_upwards [iid_range_dichotomy P ν Z hZ hind hlaw] with ω hω
  exact fun hf => hν (hω.1 hf)

/-- Apply the iid criterion in almost every conditional fiber. -/
theorem conditional_iid_finite_support {L Y : Type*}
    [MeasurableSpace L] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure L) [IsProbabilityMeasure μ]
    (R : Kernel L (ℕ → Y)) [IsMarkovKernel R]
    (ν : Kernel L Y) [IsMarkovKernel ν]
    (hind : ∀ᵐ l ∂μ, iIndepFun (fun n (z : ℕ → Y) => z n) (R l))
    (hlaw : ∀ᵐ l ∂μ, ∀ n, (R l).map (fun z => z n) = ν l)
    (hfinite : ∀ᵐ p ∂(μ ⊗ₘ R), (range p.2).Finite) :
    ∀ᵐ l ∂μ, ∃ s : Set Y, s.Finite ∧ ν l s = 1 := by
  filter_upwards [hind, hlaw, Measure.ae_ae_of_ae_compProd hfinite] with l hi hl hf
  exact (iid_finite_range_iff (R l) (ν l) (fun n z => z n)
    measurable_pi_apply hi hl).1 hf

end CriticalFK.P04

#print axioms CriticalFK.P04.iid_finite_range_iff
#print axioms CriticalFK.P04.iid_infinite_range
#print axioms CriticalFK.P04.conditional_iid_finite_support
