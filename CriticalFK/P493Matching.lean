import CriticalFK.P140Loops
import CriticalFK.S48DefsNear

/-! Countable codes for the partial matching of loop occurrences. -/
noncomputable section
open Set MeasureTheory Topology
open scoped Classical
namespace CriticalFK.P493
open ST3

theorem measurable_option_elim {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (d : Y) {f : X → Y} (hf : Measurable f) : Measurable fun o : Option X => o.elim d f := by
  intro B hB
  have he : (fun o : Option X => o.elim d f) ⁻¹' B =
      some '' (f ⁻¹' B) ∪ ({none} ∩ {o : Option X | d ∈ B}) := by
    ext o
    cases o <;> simp
  rw [he]
  exact (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩)).union
    ((MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).inter (MeasurableSet.const _))

def enumLoop (Γ : LoopCollection) (n : ℕ) : Loop :=
  (S07.loopEnumerator Γ n).elim (loopOf (ContinuousMap.const LoopCircle OnePoint.infty)) (fun p => p.1.val)

theorem measurable_enum (n : ℕ) : Measurable fun Γ => S07.loopEnumerator Γ n :=
  (measurable_pi_apply n).comp P140.LoopEnumeration_exists_of.1

theorem measurable_enumLoop (n : ℕ) : Measurable fun Γ => enumLoop Γ n :=
  (measurable_option_elim _ (measurable_subtype_coe.comp measurable_fst)).comp (measurable_enum n)

theorem measurableSet_enum_present (n : ℕ) :
    MeasurableSet {Γ | S07.loopEnumerator Γ n ≠ none} :=
  ((measurable_enum n) (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))).compl

def occurrenceIndex {Γ : LoopCollection} (i : Occurrence Γ) : ℕ :=
  Nat.find ((P140.LoopEnumeration_exists_of.2 Γ).1 i.val |>.mp i.property)

theorem occurrenceIndex_spec {Γ : LoopCollection} (i : Occurrence Γ) :
    S07.loopEnumerator Γ (occurrenceIndex i) = some i.val := by
  unfold occurrenceIndex
  exact Nat.find_spec ((P140.LoopEnumeration_exists_of.2 Γ).1 i.val |>.mp i.property)

theorem occurrenceIndex_injective (Γ : LoopCollection) :
    Function.Injective (occurrenceIndex (Γ := Γ)) := by
  intro i j h
  apply Subtype.ext
  exact Option.some.inj ((occurrenceIndex_spec i).symm.trans (h ▸ occurrenceIndex_spec j))

def slotOccurrence (Γ : LoopCollection) (n : ℕ) (h : S07.loopEnumerator Γ n ≠ none) : Occurrence Γ :=
  ⟨(S07.loopEnumerator Γ n).get (Option.isSome_iff_ne_none.mpr h),
    ((P140.LoopEnumeration_exists_of.2 Γ).1 _).mpr
      ⟨n, (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm⟩⟩

theorem slotOccurrence_spec (Γ : LoopCollection) (n : ℕ) (h : S07.loopEnumerator Γ n ≠ none) :
    S07.loopEnumerator Γ n = some (slotOccurrence Γ n h).val :=
  (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm

theorem index_slotOccurrence (Γ : LoopCollection) (n : ℕ) (h : S07.loopEnumerator Γ n ≠ none) :
    occurrenceIndex (slotOccurrence Γ n h) = n :=
  (P140.LoopEnumeration_exists_of.2 Γ).2 _ _ _ (occurrenceIndex_spec _) (slotOccurrence_spec Γ n h)

theorem enumLoop_occurrenceIndex {Γ : LoopCollection} (i : Occurrence Γ) :
    enumLoop Γ (occurrenceIndex i) = occurrenceLoop i := by
  simp only [enumLoop, occurrenceIndex_spec, Option.elim_some, occurrenceLoop]

theorem enumLoop_slotOccurrence (Γ : LoopCollection) (n : ℕ) (h : S07.loopEnumerator Γ n ≠ none) :
    enumLoop Γ n = occurrenceLoop (slotOccurrence Γ n h) := by
  simpa only [index_slotOccurrence Γ n h] using enumLoop_occurrenceIndex (slotOccurrence Γ n h)

/-- The target set of a matching can be replaced by an injection into the fixed
enumeration. Both tests below read loop values, but the injection keeps copies distinct. -/
theorem matching_iff {I : Type} (Γ : LoopCollection) (A : Set I)
    (P : I → Loop → Prop) (Q : Loop → Prop) :
    (∃ (B : Set (Occurrence Γ)) (e : A ≃ B),
      (∀ i : A, P i.val (occurrenceLoop (e i).val)) ∧
      ∀ j, j ∉ B → Q (occurrenceLoop j)) ↔
    ∃ f : A ↪ ℕ,
      (∀ i : A, S07.loopEnumerator Γ (f i) ≠ none ∧ P i.val (enumLoop Γ (f i))) ∧
      ∀ n, (∀ i : A, f i ≠ n) → S07.loopEnumerator Γ n ≠ none → Q (enumLoop Γ n) := by
  constructor
  · rintro ⟨B, e, hP, hQ⟩
    let f : A ↪ ℕ := ⟨fun i => occurrenceIndex (e i).val,
      (occurrenceIndex_injective Γ).comp (Subtype.val_injective.comp e.injective)⟩
    refine ⟨f, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [show f i = occurrenceIndex (e i).val from rfl, occurrenceIndex_spec]
      exact Option.some_ne_none _
    · simpa only [f, Function.Embedding.coeFn_mk, enumLoop_occurrenceIndex] using hP i
    · intro n hn hp
      rw [enumLoop_slotOccurrence Γ n hp]
      apply hQ
      intro hj
      obtain ⟨i, hi⟩ := e.surjective ⟨slotOccurrence Γ n hp, hj⟩
      apply hn i
      change occurrenceIndex (e i).val = n
      rw [hi]
      exact index_slotOccurrence Γ n hp
  · rintro ⟨f, hP, hQ⟩
    let g : A → Occurrence Γ := fun i => slotOccurrence Γ (f i) (hP i).1
    have hg : Function.Injective g := by
      intro i j he
      apply f.injective
      have hi := congrArg occurrenceIndex he
      simpa only [g, index_slotOccurrence] using hi
    let e : A ≃ range g := Equiv.ofInjective g hg
    refine ⟨range g, e, ?_, ?_⟩
    · intro i
      change P i.val (occurrenceLoop (g i))
      rw [← enumLoop_slotOccurrence]
      exact (hP i).2
    · intro j hj
      rw [← enumLoop_occurrenceIndex j]
      apply hQ
      · intro i hi
        apply hj
        refine ⟨i, ?_⟩
        apply occurrenceIndex_injective Γ
        exact (index_slotOccurrence Γ (f i) (hP i).1).trans hi
      · rw [occurrenceIndex_spec]
        exact Option.some_ne_none _

#print axioms matching_iff
#print axioms measurable_enumLoop

theorem measurable_all {X J : Type*} [MeasurableSpace X] [Countable J]
    {P : X → J → Prop} (h : ∀ j, MeasurableSet {x | P x j}) :
    MeasurableSet {x | ∀ j, P x j} := by
  simpa only [ofPred_forall] using MeasurableSet.iInter h

theorem measurable_ex {X J : Type*} [MeasurableSpace X] [Countable J]
    {P : X → J → Prop} (h : ∀ j, MeasurableSet {x | P x j}) :
    MeasurableSet {x | ∃ j, P x j} := by
  simpa only [ofPred_exists] using MeasurableSet.iUnion h

theorem measurable_const_imp {X : Type*} [MeasurableSpace X] (P : Prop)
    {Q : X → Prop} (h : MeasurableSet {x | Q x}) : MeasurableSet {x | P → Q x} := by
  by_cases hp : P
  · simpa only [hp, true_implies] using h
  · simp only [hp, false_implies, ofPred_true]
    exact MeasurableSet.univ

theorem measurableSet_partialMatching {X I : Type} [MeasurableSpace X] [Finite I]
    (Γ : X → LoopCollection) (hΓ : Measurable Γ) (b : I)
    (P : X → I → Loop → Prop) (Q : X → Loop → Prop) (R : X → I → Prop)
    (hP : ∀ i, MeasurableSet {p : X × Loop | P p.1 i p.2})
    (hQ : MeasurableSet {p : X × Loop | Q p.1 p.2})
    (hR : ∀ i, MeasurableSet {x | R x i}) :
    MeasurableSet {x | ∃ (A : Set I) (B : Set (Occurrence (Γ x))) (e : A ≃ B),
      b ∉ A ∧ (∀ i : A, P x i.val (occurrenceLoop (e i).val)) ∧
      (∀ i, i ∉ A → i ≠ b → R x i) ∧ ∀ j, j ∉ B → Q x (occurrenceLoop j)} := by
  have he (x : X) :
      (∃ (A : Set I) (B : Set (Occurrence (Γ x))) (e : A ≃ B),
        b ∉ A ∧ (∀ i : A, P x i.val (occurrenceLoop (e i).val)) ∧
        (∀ i, i ∉ A → i ≠ b → R x i) ∧ ∀ j, j ∉ B → Q x (occurrenceLoop j)) ↔
      ∃ A : Set I, b ∉ A ∧ (∀ i, i ∉ A → i ≠ b → R x i) ∧
        ∃ f : A ↪ ℕ, (∀ i : A, S07.loopEnumerator (Γ x) (f i) ≠ none ∧
          P x i.val (enumLoop (Γ x) (f i))) ∧
          ∀ n, (∀ i : A, f i ≠ n) → S07.loopEnumerator (Γ x) n ≠ none → Q x (enumLoop (Γ x) n) := by
    constructor
    · rintro ⟨A, B, e, hb, hp, hr, hq⟩
      exact ⟨A, hb, hr, (matching_iff (Γ x) A (P x) (Q x)).mp ⟨B, e, hp, hq⟩⟩
    · rintro ⟨A, hb, hr, hf⟩
      obtain ⟨B, e, hp, hq⟩ := (matching_iff (Γ x) A (P x) (Q x)).mpr hf
      exact ⟨A, B, e, hb, hp, hr, hq⟩
  simp_rw [he]
  apply measurable_ex
  intro A
  refine (MeasurableSet.const _).inter ((measurable_all fun i =>
    measurable_const_imp _ (measurable_const_imp _ (hR i))).inter ?_)
  letI : Countable (A ↪ ℕ) :=
    (show Function.Injective (fun f : A ↪ ℕ => (f : A → ℕ)) from
      fun f g h => Function.Embedding.ext (congrFun h)).countable
  apply measurable_ex
  intro f
  have hl (n : ℕ) : Measurable fun x => enumLoop (Γ x) n := (measurable_enumLoop n).comp hΓ
  have hp (n : ℕ) : MeasurableSet {x | S07.loopEnumerator (Γ x) n ≠ none} :=
    (measurableSet_enum_present n).preimage hΓ
  refine (measurable_all fun i => (hp (f i)).inter
    ((measurable_id.prodMk (hl (f i))) (hP i.val))).inter ?_
  apply measurable_all
  intro n
  apply measurable_const_imp
  convert (hp n).compl.union ((measurable_id.prodMk (hl n)) hQ) using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  exact imp_iff_not_or

#print axioms measurableSet_partialMatching
end CriticalFK.P493
