import CriticalFK.P38ReadoutMeas
import CriticalFK.P38JordanEvents

/-! Completed measurability of simple disjoint loop collections. A countable
code records the active indices and genuine injective parametrizations. Its
Borel good-code set maps onto the geometric event, so that event is analytic.
No measurability of a choice of parametrizations is asserted. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

local instance : MeasurableSpace ParametrizedLoop := borel _
local instance : BorelSpace ParametrizedLoop := ⟨rfl⟩
local instance : SecondCountableTopology LoopCollection := collection_secondCountable
local instance : StandardBorelSpace (Set ℕ) :=
  inferInstanceAs (StandardBorelSpace (ℕ → Prop))

theorem measurableSet_disjoint_parametrized_traces :
    MeasurableSet {p : ParametrizedLoop × ParametrizedLoop |
      Disjoint (range p.1) (range p.2)} := by
  let E : Set ((ParametrizedLoop × ParametrizedLoop) × (LoopCircle × LoopCircle)) :=
    {p | p.1.1 p.2.1 = p.1.2 p.2.2}
  have hE : IsClosed E := isClosed_eq
    (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst))
    (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.snd))
  have he : {p : ParametrizedLoop × ParametrizedLoop |
      Disjoint (range p.1) (range p.2)} = (Prod.fst '' E)ᶜ := by
    ext p
    constructor
    · intro hp
      rintro ⟨⟨q, s, t⟩, hq, hqp⟩
      change q.1 s = q.2 t at hq
      change q = p at hqp
      subst q
      exact (disjoint_left.1 hp) (mem_range_self s) ⟨t, hq.symm⟩
    · intro hp
      apply disjoint_left.2
      rintro z ⟨s, rfl⟩ ⟨t, ht⟩
      exact hp ⟨(p, s, t), ht.symm, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hE).measurableSet.compl

abbrev CollectionCode := Set ℕ × (ℕ → ParametrizedLoop)

def GoodCollectionCode (p : CollectionCode) : Prop :=
  (∀ i ∈ p.1, Function.Injective (p.2 i)) ∧
  (∀ i ∈ p.1, ∀ j ∈ p.1, i ≠ j → Disjoint (range (p.2 i)) (range (p.2 j))) ∧
  ∀ n : ℕ, {i | i ∈ p.1 ∧ 1 / ((n : ℝ) + 1) < (loopOf (p.2 i)).diameter}.Finite

def readCollectionCode (p : CollectionCode) : LoopCollection :=
  selectedLoopCollection (fun i => i ∈ p.1) (fun i => loopOf (p.2 i))

theorem measurable_readCollectionCode : Measurable readCollectionCode :=
  measurable_selectedLoopCollection
    (fun i => measurable_fst (measurableSet_mem i))
    (fun i => loopOf_continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd))

theorem measurableSet_goodCollectionCode : MeasurableSet {p | GoodCollectionCode p} := by
  have ha (i : ℕ) : MeasurableSet {p : CollectionCode | i ∈ p.1} :=
    measurable_fst (measurableSet_mem i)
  have hl (i : ℕ) : Measurable (fun p : CollectionCode => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hs (i : ℕ) := (hl i) measurableSet_injective_parametrization
  have hd (i j : ℕ) := ((hl i).prodMk (hl j)) measurableSet_disjoint_parametrized_traces
  have hf (n : ℕ) : MeasurableSet {p : CollectionCode |
      {i | i ∈ p.1 ∧ 1 / ((n : ℝ) + 1) < (loopOf (p.2 i)).diameter}.Finite} := by
    apply MeasurableSet.preimage MeasurableSet.setOfPred_finite
    apply measurable_set_iff.2
    intro i
    apply measurableSet_setOfPred.1
    exact (ha i).inter (measurableSet_lt measurable_const
      (P13.diameter_continuous.measurable.comp (loopOf_continuous.measurable.comp (hl i))))
  convert (MeasurableSet.iInter fun i => (ha i).compl.union (hs i)).inter
    ((MeasurableSet.iInter fun i => (ha i).compl.union
      (MeasurableSet.iInter fun j => (ha j).compl.union
        ((MeasurableSet.const (i = j)).union (hd i j)))).inter
      (MeasurableSet.iInter hf)) using 1
  ext p
  simp only [GoodCollectionCode, mem_inter_iff, mem_iInter, mem_union,
    mem_compl_iff, mem_preimage, mem_ofPred_eq, imp_iff_not_or, not_not]

theorem GoodCollectionCode.locallyFinite {p : CollectionCode} (hp : GoodCollectionCode p) :
    LocallyFiniteLoops (fun i : p.1 =>
      ⟨loopOf (p.2 i), simple_loop_positive_diameter ⟨p.2 i, rfl, hp.1 i i.property⟩⟩) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  apply ((hp.2.2 n).preimage Subtype.val_injective.injOn).subset
  intro i hi
  exact ⟨i.property, hn.trans hi⟩

theorem GoodCollectionCode.read_simpleDisjoint {p : CollectionCode}
    (hp : GoodCollectionCode p) : (readCollectionCode p).IsSimpleDisjoint := by
  unfold readCollectionCode
  rw [selectedLoopCollection_eq _ _
    (fun i hi => simple_loop_positive_diameter ⟨p.2 i, rfl, hp.1 i hi⟩)
    hp.locallyFinite]
  apply indexedCollection_simple_disjoint
  · exact fun i => ⟨p.2 i, rfl, hp.1 i i.property⟩
  · intro i j hij
    simpa only [trace_loopOf] using hp.2.1 i i.property j j.property
      (fun he => hij (Subtype.ext he))

theorem exists_goodCollectionCode {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint) :
    ∃ p : CollectionCode, GoodCollectionCode p ∧ readCollectionCode p = Γ := by
  let : Countable (Occurrence Γ) := occurrence_countable Γ
  let := Encodable.ofCountable (Occurrence Γ)
  let e : Occurrence Γ → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  choose η hη hs using hΓ.1
  let A := range e
  let l (n : ℕ) : ParametrizedLoop := if hn : n ∈ A then η hn.choose
    else ContinuousMap.const LoopCircle (OnePoint.infty : Sphere)
  have hl (i : Occurrence Γ) : l (e i) = η i := by
    dsimp [l]
    rw [dite_eq_left (mem_range_self i)]
    exact congrArg η (he (Exists.choose_spec (mem_range_self i)))
  have hp : GoodCollectionCode (A, l) := by
    change (∀ i ∈ A, Function.Injective (l i)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (range (l i)) (range (l j))) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rintro n ⟨i, rfl⟩
      rw [hl]
      exact hs i
    · rintro n ⟨i, rfl⟩ m ⟨j, rfl⟩ hij
      rw [hl, hl, ← trace_loopOf, ← trace_loopOf, hη, hη]
      exact hΓ.2 i j (fun hh => hij (congrArg e hh))
    · intro n
      apply ((finite_large_occurrences Γ (1 / ((n : ℝ) + 1)) (by positivity)).image e).subset
      rintro m ⟨⟨i, rfl⟩, hi⟩
      refine ⟨i, ?_, rfl⟩
      change 1 / ((n : ℝ) + 1) < (occurrenceLoop i).diameter
      simpa only [hl, hη] using hi
  refine ⟨(A, l), hp, ?_⟩
  let L (i : A) : NonconstantLoop :=
    ⟨loopOf (l i), simple_loop_positive_diameter ⟨l i, rfl, hp.1 i i.property⟩⟩
  have hr : readCollectionCode (A, l) = indexedCollection L hp.locallyFinite := by
    exact selectedLoopCollection_eq (fun i => i ∈ A) (fun i => loopOf (l i))
      (fun i hi => simple_loop_positive_diameter ⟨l i, rfl, hp.1 i hi⟩) hp.locallyFinite
  rw [hr]
  symm
  apply indexedCollection_unique L hp.locallyFinite (Equiv.ofInjective e he).symm
  intro i
  obtain ⟨j, rfl⟩ := (Equiv.ofInjective e he).surjective i
  rw [Equiv.symm_apply_apply]
  change occurrenceLoop j = loopOf (l (e j))
  rw [hl, hη]

theorem analyticSet_simpleDisjoint :
    AnalyticSet {Γ : LoopCollection | Γ.IsSimpleDisjoint} := by
  have he : readCollectionCode '' {p | GoodCollectionCode p} =
      {Γ : LoopCollection | Γ.IsSimpleDisjoint} := by
    ext Γ
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.read_simpleDisjoint
    · intro hΓ
      obtain ⟨p, hp, he⟩ := exists_goodCollectionCode hΓ
      exact ⟨p, hp, he⟩
  rw [← he]
  exact measurableSet_goodCollectionCode.analyticSet_image measurable_readCollectionCode

theorem null_simpleDisjoint :
    FiniteUniversallyMeasurable {Γ : LoopCollection | Γ.IsSimpleDisjoint} := by
  intro μ hμ
  exact Lib.N36_3.nullMeasurableSet_of_analytic μ analyticSet_simpleDisjoint

#print axioms null_simpleDisjoint

end CriticalFK.P38
