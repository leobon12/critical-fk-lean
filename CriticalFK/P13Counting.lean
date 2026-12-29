import CriticalFK.ST3Topology
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.P13
open ST3

local instance : PolishSpace Loop := loop_polish

lemma diameter_continuous : Continuous Loop.diameter := by
  apply (show LipschitzWith 2 Loop.diameter from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change |a.diameter - b.diameter| ≤ 2 * dLoop a b
  exact diameter_lipschitz a b

def largeLoops (n : ℕ) : Set Loop := {a | 1 / ((n : ℝ) + 1) < a.diameter}

lemma largeLoops_measurable (n : ℕ) : MeasurableSet (largeLoops n) :=
  (isOpen_lt continuous_const diameter_continuous).measurableSet

lemma exists_largeLoops (a : NonconstantLoop) : ∃ n, a.val ∈ largeLoops n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt a.property
  refine ⟨n, ?_⟩
  exact (by simpa [largeLoops] using hn)

def counting (Γ : LoopCollection) : Measure Loop :=
  Measure.sum fun i : Occurrence Γ => Measure.dirac (occurrenceLoop i)

lemma counting_integral (Γ : LoopCollection) (f : Loop → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a, f a ∂counting Γ = loopSum Γ f := by
  simp [counting, lintegral_sum_measure, lintegral_dirac', hf, loopSum]

lemma counting_apply (Γ : LoopCollection) {A : Set Loop} (hA : MeasurableSet A) :
    counting Γ A = loopSum Γ (A.indicator 1) := by
  rw [← counting_integral Γ _ (measurable_one.indicator hA), lintegral_indicator_one hA]

lemma counting_measurable : Measurable counting := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [counting_apply _ hA]
  exact loopSum_measurable _ (measurable_one.indicator hA)

lemma counting_singleton (Γ : LoopCollection) (a : NonconstantLoop) :
    counting Γ {a.val} = Γ.multiplicity a := by
  let e : Occurrence Γ ≃ Σ b : NonconstantLoop, Fin (Γ.multiplicity b) :=
    { toFun := fun i => ⟨i.val.1, ⟨i.val.2, i.property⟩⟩
      invFun := fun i => ⟨(i.1, i.2.val), i.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (i : Σ b : NonconstantLoop, Fin (Γ.multiplicity b)) :
      occurrenceLoop (e.symm i) = i.1.val := rfl
  rw [counting, Measure.sum_apply _ (measurableSet_singleton _), ← e.symm.tsum_eq]
  simp only [he, ENNReal.tsum_sigma']
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Subtype.val_inj]

lemma counting_large_finite (Γ : LoopCollection) (n : ℕ) :
    counting Γ (largeLoops n) < ⊤ := by
  let I := (finite_large_occurrences Γ (1 / ((n : ℝ) + 1)) (by positivity)).toFinset
  rw [counting, Measure.sum_apply _ (largeLoops_measurable n)]
  rw [tsum_eq_sum (s := I)]
  · exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _
  · intro i hi
    have hn : occurrenceLoop i ∉ largeLoops n := by
      simpa [I, largeLoops] using hi
    simp [Measure.dirac_apply' _ (largeLoops_measurable n), hn]

/-- A countable pi-system, including the whole space. -/
def generating (F : Finset ℕ) : Set Loop :=
  ⋂ n ∈ F, MeasurableSpace.natGeneratingSequence Loop n

lemma generating_measurable (F : Finset ℕ) : MeasurableSet (generating F) :=
  MeasurableSet.biInter F.countable_toSet fun n _ =>
    MeasurableSpace.measurableSet_natGeneratingSequence (α := Loop) n

lemma generating_pi : IsPiSystem (range generating) := by
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
  refine ⟨F ∪ G, ?_⟩
  ext x
  simp [generating, or_imp, forall_and]

lemma generating_sigma :
    (inferInstance : MeasurableSpace Loop) = MeasurableSpace.generateFrom (range generating) := by
  apply le_antisymm
  · rw [← MeasurableSpace.generateFrom_natGeneratingSequence (α := Loop)]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨n, rfl⟩
    exact ⟨{n}, by simp [generating]⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨F, rfl⟩
    exact generating_measurable F

def countCode (M : Measure Loop) : ℕ × Finset ℕ → ℝ≥0∞ :=
  fun p => M (generating p.2 ∩ largeLoops p.1)

lemma countCode_measurable : Measurable countCode := by
  exact Measurable.of_eval fun p =>
    Measure.measurable_coe ((generating_measurable p.2).inter (largeLoops_measurable p.1))

lemma collectionCode_injective : Function.Injective (countCode ∘ counting) := by
  intro Γ Δ h
  have heq (n : ℕ) : (counting Γ).restrict (largeLoops n) =
      (counting Δ).restrict (largeLoops n) := by
    have : IsFiniteMeasure ((counting Γ).restrict (largeLoops n)) :=
      ⟨by simpa using counting_large_finite Γ n⟩
    have : IsFiniteMeasure ((counting Δ).restrict (largeLoops n)) :=
      ⟨by simpa using counting_large_finite Δ n⟩
    apply ext_of_generate_finite (range generating) generating_sigma generating_pi
    · rintro _ ⟨F, rfl⟩
      simpa only [Measure.restrict_apply (generating_measurable F), countCode, Function.comp_apply] using congrFun h (n, F)
    · simpa [countCode, generating] using congrFun h (n, ∅)
  cases Γ with
  | mk g hg =>
    cases Δ with
    | mk d hd =>
      congr 1
      funext a
      obtain ⟨n, hn⟩ := exists_largeLoops a
      have ht := congrArg (fun M : Measure Loop => M {a.val}) (heq n)
      simpa only [Measure.restrict_apply (measurableSet_singleton _),
        singleton_inter_of_mem hn, counting_singleton, Nat.cast_inj] using ht

lemma collectionCode_embedding : MeasurableEmbedding (countCode ∘ counting) := by
  have := collection_polish
  exact (countCode_measurable.comp counting_measurable).measurableEmbedding collectionCode_injective

lemma loopSum_eq (Γ : LoopCollection) (f : Loop → ℝ≥0∞) :
    loopSum Γ f = ∑' a : NonconstantLoop, (Γ.multiplicity a : ℝ≥0∞) * f a.val := by
  let e : Occurrence Γ ≃ Σ b : NonconstantLoop, Fin (Γ.multiplicity b) :=
    { toFun := fun i => ⟨i.val.1, ⟨i.val.2, i.property⟩⟩
      invFun := fun i => ⟨(i.1, i.2.val), i.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (i : Σ b : NonconstantLoop, Fin (Γ.multiplicity b)) :
      occurrenceLoop (e.symm i) = i.1.val := rfl
  rw [loopSum, ← e.symm.tsum_eq]
  simp [he, ENNReal.tsum_sigma', tsum_fintype]

lemma countingLaw_injective : Function.Injective (Measure.map counting) := by
  intro μ ν h
  apply collectionCode_embedding.map_injective
  rw [← Measure.map_map countCode_measurable counting_measurable,
    ← Measure.map_map countCode_measurable counting_measurable, h]

/-- The Borel inverse is totalized outside the set of codes of collections. -/
def recoverCollection (M : Measure Loop) : LoopCollection :=
  collectionCode_embedding.invFun (countCode M)

lemma recoverCollection_measurable : Measurable recoverCollection :=
  collectionCode_embedding.measurable_invFun.comp countCode_measurable

lemma recoverCollection_counting (Γ : LoopCollection) :
    recoverCollection (counting Γ) = Γ :=
  collectionCode_embedding.leftInverse_invFun Γ

end CriticalFK.P13
