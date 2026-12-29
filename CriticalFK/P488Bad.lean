import CriticalFK.P488BadSet

/-! P488: almost surely only finitely many pieces of each jump are drawn badly. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

lemma measurable_look (m i : ℕ) : Measurable fun w : Seeds Ω × I => (w.1.1 (.inl m), w.1.2 i) := by fun_prop

lemma measurableSet_badAt {s : ℕ → State → ℕ} (hs : ∀ m, Measurable (s m)) {B : ℕ → Set (Ω × I)}
    (hB : ∀ p, MeasurableSet (B p)) (m : ℕ) : MeasurableSet (badAt s B m) := by
  have e : badAt s B m = ⋃ i, ⋃ p, ({y : State | (S07.jumpEnumeration y.2 m).isSome} ∩ ({y | s m y = i} ∩
      {y | childAt y.1 (s m y) = p})) ×ˢ {w : Seeds Ω × I | (w.1.1 (.inl m), w.1.2 i) ∈ B p} := by
    ext ⟨y, w⟩
    simp only [badAt, mem_ofPred_eq, mem_iUnion, mem_prod, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨h1, rfl, rfl⟩, h2⟩
    · rintro ⟨i, p, ⟨h1, rfl, rfl⟩, h2⟩; exact ⟨h1, h2⟩
  rw [e]
  refine .iUnion fun i => .iUnion fun p => MeasurableSet.prod ?_ (measurable_look m i (hB p))
  exact (measurable_snd (measurable_code_get m).2).inter (((hs m) (measurableSet_singleton i)).inter
    ((measurable_childAt measurable_fst (hs m)) (measurableSet_singleton p)))

lemma bad_measure (hT : IsDiskTree T) {Q : Measure ((ℕ → Word) × S07.CornerPath)} [IsProbabilityMeasure Q]
    {sg : ℕ → ℕ → State → ℕ} (hsg : ∀ n m, Measurable (sg n m)) {B : ℕ → Set (Ω × I)} (hB : ∀ p, MeasurableSet (B p)) (n m : ℕ) :
    ((stateLaw Q n).prod ((seedsLaw T).prod volume)) (badAt (sg n) B m) =
      ∫⁻ z, errAt (fun p => (T.law.prod volume) (B p)) sg n m z ∂Q := by
  have := hT.1
  have : IsProbabilityMeasure (seedsLaw T) := by unfold seedsLaw; infer_instance
  have hS := measurableSet_badAt (hsg n) hB m
  rw [Measure.prod_apply hS, stateLaw, lintegral_map (measurable_measure_prodMk_left hS) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  by_cases h : (S07.jumpEnumeration z.2 m).isSome
  · set i := sg n m (z.1 n, z.2) with hi
    have h1 : MeasurePreserving (fun w : Seeds Ω × I => (w.1.1 (.inl m), w.1.2 i)) ((seedsLaw T).prod volume) (T.law.prod volume) :=
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ⊕ ℕ => T.law) (.inl m)).prod
        (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) i)).comp measurePreserving_fst
    have e : Prod.mk (z.1 n, z.2) ⁻¹' badAt (sg n) B m =
        (fun w : Seeds Ω × I => (w.1.1 (.inl m), w.1.2 i)) ⁻¹' B (childAt (z.1 n) i) := by
      ext w; simp [badAt, h, hi]
    rw [e, h1.measure_preimage (hB _).nullMeasurableSet, errAt, ite_eq_left h]
  · have e : Prod.mk (z.1 n, z.2) ⁻¹' badAt (sg n) B m = ∅ := by ext w; simp [badAt, h]
    rw [e, measure_empty, errAt, ite_eq_right h]

theorem bad_finite (hT : IsDiskTree T) {W : S07.CornerPath → I → ℕ → Word} {Q : Measure ((ℕ → Word) × S07.CornerPath)}
    [IsProbabilityMeasure Q] (hw : MeasurePreserving (wordsOf T W) (T.law.prod volume) Q)
    {sg : ℕ → ℕ → State → ℕ} (hsg : ∀ n m, Measurable (sg n m)) {B : ℕ → Set (Ω × I)} (hB : ∀ p, MeasurableSet (B p))
    (hsum : ∀ m, ∑' n, ∫⁻ z, errAt (fun p => (T.law.prod volume) (B p)) sg n m z ∂Q ≠ ⊤) :
    ∀ᵐ o ∂outLaw T, ∀ m, ∀ᶠ n in atTop, level T W n o ∉ badAt (sg n) B m := by
  refine ae_all_iff.2 fun m => ?_
  refine (ae_eventually_notMem (s := fun n => level T W n ⁻¹' badAt (sg n) B m) ?_).mono fun o ho => ho
  refine ne_of_eq_of_ne (tsum_congr fun n => ?_) (hsum m)
  rw [(level_law hT hw n).measure_preimage (measurableSet_badAt (hsg n) hB m).nullMeasurableSet, bad_measure hT hsg hB]

end CriticalFK.P488
#print axioms CriticalFK.P488.bad_finite
