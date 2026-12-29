import CriticalFK.S11StatementsPools
import CriticalFK.P04IID
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11

variable {E : Type} [MeasurableSpace E]

theorem lengthSampling_probability (ν : Measure E)
    (h0 : 0 < ν univ) (hfin : ν univ < ⊤) :
    IsProbabilityMeasure (lengthSampling ν) := by
  constructor
  simp [lengthSampling, ENNReal.inv_mul_cancel h0.ne' hfin.ne]

instance seedLaw_probability (e₀ : E) (ν : Measure E) :
    IsProbabilityMeasure (seedLaw e₀ ν) := by
  unfold seedLaw
  split_ifs with h
  · exact lengthSampling_probability ν h.1 h.2
  · infer_instance

theorem measurable_sourceAt : Measurable (@sourceAt E) := by
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun c => ?_
  have h : Measurable fun p : SourceSeeds E × ℕ =>
      match p.2 with | k + 1 => p.1.1 k | 0 => p.1.2.2 s c := by
    refine measurable_from_prod_countable_left fun n => ?_
    cases n <;> fun_prop
  exact h.comp (show Measurable (fun ω : SourceSeeds E => (ω, ω.2.1 s c)) from by
    fun_prop)

theorem mixtureLaw_eq (L : SourceLayout E) (hL : L.Valid) (s c : ℕ) :
    mixtureLaw L s c = lengthSampling (L.boundary s c) := by
  have hsum : ∑ k ∈ L.slots s c, L.common k =
      (L.boundary s c).restrict (L.covered s c) := by
    have hr (F : Finset ℕ) (hF : F ⊆ L.slots s c) :
        (L.boundary s c).restrict (⋃ k ∈ F, L.category k) =
          ∑ k ∈ F, L.common k := by
      induction F using Finset.induction_on with
      | empty => simp
      | @insert k F hk ih =>
        rw [Finset.set_biUnion_insert, Measure.restrict_union, Finset.sum_insert hk,
          ← hL.2.2.1 s c k (hF (Finset.mem_insert_self _ _)),
          ih (fun i hi => hF (Finset.mem_insert_of_mem hi))]
        · rw [Set.disjoint_iUnion_right]
          intro i
          rw [Set.disjoint_iUnion_right]
          intro hi
          exact hL.2.2.2.1 s c k (hF (Finset.mem_insert_self _ _)) i
            (hF (Finset.mem_insert_of_mem hi)) (by rintro rfl; exact hk hi)
        · exact MeasurableSet.biUnion F.countable_toSet fun i _ => hL.2.1 i
    exact (hr _ (Subset.refl _)).symm
  have hc : MeasurableSet (L.covered s c) :=
    MeasurableSet.biUnion (L.slots s c).countable_toSet fun k _ => hL.2.1 k
  rw [mixtureLaw, hsum, SourceLayout.privateMeasure, Measure.restrict_add_restrict_compl hc]
  rfl

theorem categoryLaw_probability (L : SourceLayout E) (hL : L.Valid) (s c : ℕ) :
    IsProbabilityMeasure (categoryLaw L s c) := by
  have hm := congrArg (fun μ : Measure E => μ univ) (mixtureLaw_eq L hL s c)
  haveI := lengthSampling_probability (L.boundary s c) (hL.1 s c).1 (hL.1 s c).2
  constructor
  simpa [categoryLaw, mixtureLaw, div_eq_mul_inv, mul_add, Finset.mul_sum,
    mul_comm, Measure.finset_sum_apply] using hm

theorem sourceSeedLaw_probability (e₀ : E) (L : SourceLayout E) (hL : L.Valid) :
    IsProbabilityMeasure (sourceSeedLaw e₀ L) := by
  letI : ∀ s c, IsProbabilityMeasure (categoryLaw L s c) := categoryLaw_probability L hL
  unfold sourceSeedLaw
  infer_instance

theorem sourcesAndPools_marginals (e₀ : E) (L : SourceLayout E) (hL : L.Valid)
    (arcs : ℕ → Measure E) :
    (sourcesAndPoolsLaw e₀ L arcs).map Prod.fst = sourceSeedLaw e₀ L ∧
    (sourcesAndPoolsLaw e₀ L arcs).map Prod.snd =
      Measure.infinitePi (densePoolLaw e₀ ∘ arcs) := by
  letI := sourceSeedLaw_probability e₀ L hL
  haveI : ∀ k, IsProbabilityMeasure ((densePoolLaw e₀ ∘ arcs) k) := fun k => by
    dsimp [densePoolLaw]
    infer_instance
  simp [sourcesAndPoolsLaw, Measure.map_fst_prod, Measure.map_snd_prod]

theorem shared_source (s c t d k : ℕ) (ω : SourceSeeds E)
    (h : ω.2.1 s c = k + 1) (h' : ω.2.1 t d = k + 1) :
    sourceAt ω s c = sourceAt ω t d := by simp [sourceAt, h, h']

end CriticalFK.P223
