import CriticalFK.P495CountingSelection
import CriticalFK.P495LoopTransport

/-! P495: a finite matching described by loop values, with a measurable existence event. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open ST3 S09

def FiniteLoopMatching {I : Type*} (Γ : LoopCollection)
    (P : I → Prop) (T : Loop → Prop) (R : I → Loop → Prop)
    (U : I → Prop) (V : Loop → Prop) : Prop :=
  ∃ A : Set I, ∃ f : A → Occurrence Γ,
    (∀ i : A, P i.val ∧ T (occurrenceLoop (f i)) ∧ R i.val (occurrenceLoop (f i))) ∧
    Function.Injective (fun i => occurrenceLoop (f i)) ∧
    (∀ i, P i → i ∉ A → U i) ∧
    ∀ j : Occurrence Γ, T (occurrenceLoop j) →
      (∀ i : A, occurrenceLoop (f i) ≠ occurrenceLoop j) → V (occurrenceLoop j)

theorem measurableSet_all {A I : Type*} [MeasurableSpace A] [Countable I]
    {p : I → A → Prop} (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∀ i, p i a} := by
  simpa only [ofPred_forall] using MeasurableSet.iInter h

theorem measurableSet_some {A I : Type*} [MeasurableSpace A] [Countable I]
    {p : I → A → Prop} (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∃ i, p i a} := by
  simpa only [ofPred_exists] using MeasurableSet.iUnion h

theorem measurableSet_finiteLoopMatching {I Ω : Type*} [Finite I] [MeasurableSpace Ω]
    {Γ : Ω → LoopCollection} (hΓ : Measurable Γ)
    {P U : Ω → I → Prop} {T V : Ω → Loop → Prop} {R : Ω → I → Loop → Prop}
    (hP : ∀ i, MeasurableSet {ω | P ω i}) (hU : ∀ i, MeasurableSet {ω | U ω i})
    (hT : MeasurableSet {p : Ω × Loop | T p.1 p.2})
    (hV : MeasurableSet {p : Ω × Loop | V p.1 p.2})
    (hR : ∀ i, MeasurableSet {p : Ω × Loop | R p.1 i p.2}) :
    MeasurableSet {ω | FiniteLoopMatching (Γ ω) (P ω) (T ω) (R ω) (U ω) (V ω)} := by
  haveI : PolishSpace Loop := loop_polish
  apply measurableSet_some
  intro A
  let C : Set (Ω × (A → Loop)) := {p |
    (∀ i : A, P p.1 i.val ∧ T p.1 (p.2 i) ∧ R p.1 i.val (p.2 i)) ∧
    Function.Injective p.2 ∧
    (∀ i, P p.1 i → i ∉ A → U p.1 i) ∧
    ∀ j : Occurrence (Γ p.1), T p.1 (occurrenceLoop j) →
      (∀ i : A, p.2 i ≠ occurrenceLoop j) → V p.1 (occurrenceLoop j)}
  have hc₀ : MeasurableSet {p : Ω × (A → Loop) |
      ∀ i : A, P p.1 i.val ∧ T p.1 (p.2 i) ∧ R p.1 i.val (p.2 i)} := by
    apply measurableSet_all
    intro i
    exact ((hP i.val).preimage measurable_fst).inter
      ((hT.preimage (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).inter
        ((hR i.val).preimage (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
  have hc₁ : MeasurableSet {p : Ω × (A → Loop) | Function.Injective p.2} := by
    apply measurableSet_all
    intro i
    apply measurableSet_all
    intro j
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_snd)).imp (MeasurableSet.const _)
  have hc₂ : MeasurableSet {p : Ω × (A → Loop) | ∀ i, P p.1 i → i ∉ A → U p.1 i} := by
    apply measurableSet_all
    intro i
    exact ((hP i).preimage measurable_fst).imp
      ((MeasurableSet.const _).imp ((hU i).preimage measurable_fst))
  have hc₃ : MeasurableSet {p : Ω × (A → Loop) |
      ∀ j : Occurrence (Γ p.1), T p.1 (occurrenceLoop j) →
        (∀ i : A, p.2 i ≠ occurrenceLoop j) → V p.1 (occurrenceLoop j)} := by
    apply measurableSet_forall_occurrence (hΓ.comp measurable_fst)
      (R := {q : (Ω × (A → Loop)) × Loop | T q.1.1 q.2 →
        (∀ i : A, q.1.2 i ≠ q.2) → V q.1.1 q.2})
    have hm : Measurable (fun p : (Ω × (A → Loop)) × Loop => (p.1.1, p.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    apply (hT.preimage hm).imp
    apply MeasurableSet.imp _ (hV.preimage hm)
    apply measurableSet_all
    intro i
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst.snd)
      measurable_snd).compl
  exact measurableSet_exists_occurrences_finite hΓ (hc₀.inter (hc₁.inter (hc₂.inter hc₃)))

theorem simpleDisjoint_occurrence_injective {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint) :
    Function.Injective (occurrenceLoop (Γ := Γ)) := by
  intro i j he
  by_contra hn
  obtain ⟨z, hz⟩ := P170.trace_nonempty (occurrenceLoop i)
  exact disjoint_left.1 (hΓ.2 i j hn) hz (he ▸ hz)

theorem finiteLoopMatching_iff {I : Type*} {Γ : LoopCollection}
    (hΓ : Function.Injective (occurrenceLoop (Γ := Γ)))
    (P : I → Prop) (T : Loop → Prop) (R : I → Loop → Prop)
    (U : I → Prop) (V : Loop → Prop) :
    FiniteLoopMatching Γ P T R U V ↔
      ∃ (A : Set I) (B : Set (Occurrence Γ)),
        (∀ i ∈ A, P i) ∧ (∀ j ∈ B, T (occurrenceLoop j)) ∧
        (∃ e : A ≃ B, ∀ i : A, R i.val (occurrenceLoop (e i).val)) ∧
        (∀ i, P i → i ∉ A → U i) ∧
        ∀ j, T (occurrenceLoop j) → j ∉ B → V (occurrenceLoop j) := by
  constructor
  · rintro ⟨A, f, hf, hi, hu, hv⟩
    have hfi : Function.Injective f := fun i j he => hi (congrArg occurrenceLoop he)
    let e := Equiv.ofInjective f hfi
    refine ⟨A, range f, fun i hi => (hf ⟨i, hi⟩).1, ?_,
      ⟨e, fun i => (hf i).2.2⟩, hu, ?_⟩
    · rintro j ⟨i, rfl⟩
      exact (hf i).2.1
    · intro j ht hj
      exact hv j ht (fun i he => hj ⟨i, hΓ he⟩)
  · rintro ⟨A, B, hA, hB, ⟨e, he⟩, hu, hv⟩
    let f : A → Occurrence Γ := fun i => (e i).val
    refine ⟨A, f, fun i => ⟨hA i.val i.property, hB _ (e i).property, he i⟩,
      fun i j hij => e.injective (Subtype.ext (hΓ hij)), hu, ?_⟩
    intro j ht hj
    apply hv j ht
    intro hjB
    exact hj (e.symm ⟨j, hjB⟩) (congrArg (fun k : B => occurrenceLoop k.val)
      (e.apply_symm_apply ⟨j, hjB⟩))

theorem sideLoopsNear_finiteMatching {ε : ℝ} {x : FiniteMarked} {Γ : LoopCollection}
    (hΓ : Γ.IsSimpleDisjoint) (L : Loop) (len : Loop → ℝ) (S : Set Sphere)
    (H : Source x.1 ≃ₜ Sphere) (η : SourceLoop x.1 → ParametrizedLoop) :
    SideLoopsNear ε x Γ L len S H η ↔
      FiniteLoopMatching Γ
        (fun i => i ≠ x.2.1 ∧ H '' P191.sourceTrace x.1 i ⊆ S)
        (fun l => l ≠ L ∧ l.trace ⊆ S)
        (fun i l => dLoop (loopOf (η i)) l < ε ∧
          |(S03.bluePerimeter (ST1.representative x.1.2.1) i : ℝ) / S03.B x.1.1 - len l| < ε ∧
          |(S03.redPerimeter (ST1.representative x.1.2.1) i : ℝ) / S03.B x.1.1 - len l| < ε)
        (fun i => (loopOf (η i)).diameter ≤ ε) (fun l => l.diameter ≤ ε) := by
  rw [finiteLoopMatching_iff (simpleDisjoint_occurrence_injective hΓ)]
  unfold SideLoopsNear
  simp only [and_imp]

#print axioms sideLoopsNear_finiteMatching
#print axioms measurableSet_finiteLoopMatching
#print axioms simpleDisjoint_occurrence_injective
end CriticalFK.P495
