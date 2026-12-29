import CriticalFK.P165Walk
import Mathlib.Probability.ProductMeasure

/-! Measurability of the redirected word, and the discrete two-target law as an image of
the reference word and an independent family of fresh words, one for each child length. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P165
open S08 F14

lemma countable_side : Countable Side := by
  refine Function.Injective.countable (f := fun a : Side => decide (a = .left)) ?_
  intro a b h; cases a <;> cases b <;> simp_all

lemma countable_step : Countable Step := by
  have := countable_side
  refine Function.Injective.countable
    (f := fun s : Step => match s with
      | .bridge a j => ((a, Sum.inl j) : Side × (ℕ ⊕ List ℕ))
      | .face a r => (a, Sum.inr r)) ?_
  intro a b h; cases a <;> cases b <;> simp_all

lemma countable_lengths : Countable SideLengths := by
  refine Function.Injective.countable (f := fun b : SideLengths => (b.left, b.right)) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ h; simp_all

/-- A function of finitely many letters is measurable. -/
lemma measurable_finite {β : Type*} [MeasurableSpace β] (n : ℕ) (g : PeelingSequence → β)
    (h : ∀ w w', (∀ j < n, w j = w' j) → g w = g w') : Measurable g := by
  have := countable_step
  have hg : g = (fun x : Fin n → Option Step => g fun j => if h : j < n then x ⟨j, h⟩ else none) ∘
      fun w (j : Fin n) => w j := by
    funext w
    exact h _ _ fun j hj => by simp [hj]
  rw [hg]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun j => measurable_pi_apply _)

lemma before_congr (b : SideLengths) {w w' : PeelingSequence} :
    ∀ n, (∀ j < n, w j = w' j) → beforeLengths b w n = beforeLengths b w' n := by
  intro n h
  unfold beforeLengths
  congr 2
  funext j; exact h j j.2

def Crosses (b : SideLengths) (a : Side) (h i : ℕ) (w : PeelingSequence) : Prop :=
  ∃ before after step, beforeLengths b w i = some before ∧
      w i = some step ∧ lengthStep before step = some after ∧ after.get a ≤ h

lemma measurableSet_crosses (b : SideLengths) (a : Side) (h i : ℕ) :
    MeasurableSet {w | Crosses b a h i w} := by
  refine measurableSet_setOfPred.2 (measurable_finite (i + 1) _ fun w w' hw => ?_)
  unfold Crosses
  rw [before_congr b i fun j hj => hw j (by omega), hw i (by omega)]

instance : MeasurableSpace (Option ℕ) := ⊤
instance : DiscreteMeasurableSpace (Option ℕ) := ⟨fun _ => trivial⟩
abbrev Fork := Option (ℕ × SideLengths × Step)
instance : MeasurableSpace Fork := ⊤
instance : DiscreteMeasurableSpace Fork := ⟨fun _ => trivial⟩

lemma measurable_crossing (b : SideLengths) (a : Side) (h : ℕ) :
    Measurable fun w => crossingIndex b w a h := by
  refine measurable_to_countable' fun o => ?_
  cases o with
  | none =>
    have : (fun w => crossingIndex b w a h) ⁻¹' {none} = ⋂ i, {w | Crosses b a h i w}ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, crossingIndex, mem_iInter, mem_compl_iff,
        mem_ofPred_eq]
      split_ifs with H
      · simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact H
      · simp only [true_iff]; exact fun i hi => H ⟨i, hi⟩
    rw [this]
    exact .iInter fun i => (measurableSet_crosses b a h i).compl
  | some k =>
    have : (fun w => crossingIndex b w a h) ⁻¹' {some k} =
        {w | Crosses b a h k w} ∩ ⋂ i, ⋂ (_ : i < k), {w | Crosses b a h i w}ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, crossingIndex, mem_iInter, mem_compl_iff,
        mem_inter_iff, mem_ofPred_eq]
      split_ifs with H
      · rw [Option.some.injEq, Nat.find_eq_iff]; rfl
      · simp only [reduceCtorEq, false_iff, not_and]
        exact fun hk => absurd ⟨k, hk⟩ H
    rw [this]
    exact (measurableSet_crosses b a h k).inter
      (.iInter fun i => .iInter fun _ => (measurableSet_crosses b a h i).compl)

def forkAt (b : SideLengths) (a : Side) (h : ℕ) (o : Option ℕ) (w : PeelingSequence) : Fork := do
  let i ← o
  let before ← beforeLengths b w i
  let step ← w i
  match step with
  | .bridge side j =>
    if side = a then do
      let child ← forkLengths before a j h
      some (i, child, .bridge a.other (before.perimeter - j - 2))
    else none
  | .face _ _ => none

lemma measurable_fork (b : SideLengths) (a : Side) (h : ℕ) :
    Measurable fun w => (forkData b w a h : Fork) := by
  have h1 : Measurable fun p : Option ℕ × PeelingSequence => forkAt b a h p.1 p.2 := by
    refine measurable_from_prod_countable_right fun o => ?_
    cases o with
    | none => exact measurable_const
    | some i =>
      refine measurable_finite (i + 1) _ fun w w' hw => ?_
      have e1 := before_congr b i fun j hj => hw j (by omega)
      have e2 := hw i (by omega)
      simp only [forkAt, Option.bind_eq_bind, Option.bind_some, e1, e2]
  exact h1.comp ((measurable_crossing b a h).prodMk measurable_id)

lemma measurable_redirect (b : SideLengths) (a : Side) (h : ℕ) :
    Measurable fun p : PeelingSequence × PeelingSequence => redirectSequence b p.1 p.2 a h := by
  have := countable_step
  have := countable_lengths
  refine Measurable.of_eval fun j => ?_
  have h1 : Measurable fun p : (Option ℕ × Fork) × (PeelingSequence × PeelingSequence) =>
      (match p.1.1 with
      | none => p.2.1 j
      | some i => if j < i then p.2.1 j else
        match p.1.2 with
        | none => none
        | some f => if j = i then some f.2.2 else p.2.2 (j - i - 1) : Option Step) := by
    refine measurable_from_prod_countable_right fun o => ?_
    obtain ⟨o, f⟩ := o
    cases o with
    | none => exact (measurable_pi_apply j).comp measurable_fst
    | some i =>
      by_cases hj : j < i
      · simp only [hj, ite_true]; exact (measurable_pi_apply j).comp measurable_fst
      · cases f with
        | none => simp [hj]
        | some f =>
          by_cases hi : j = i
          · simp [hi]
          · simp only [hj, hi, ite_false]; exact (measurable_pi_apply (j - i - 1)).comp measurable_snd
  exact h1.comp ((((measurable_crossing b a h).comp measurable_fst).prodMk
    ((measurable_fork b a h).comp measurable_fst)).prodMk measurable_id)

/-- The child start; irrelevant value if there is no fork. -/
def childStart (b : SideLengths) (a : Side) (h : ℕ) (w : PeelingSequence) : SideLengths :=
  match forkData b w a h with | none => ⟨0, 0⟩ | some f => f.2.1

lemma measurable_childStart (b : SideLengths) (a : Side) (h : ℕ) :
    Measurable (childStart b a h) := by
  have h1 : Measurable fun f : Fork =>
    (match f with | none => ⟨0, 0⟩ | some f => f.2.1 : SideLengths) := .of_discrete
  exact h1.comp (measurable_fork b a h)

def pairMap (b : SideLengths) (a : Side) (h : ℕ)
    (p : PeelingSequence × (SideLengths → PeelingSequence)) : PeelingSequence × PeelingSequence :=
  (p.1, redirectSequence b p.1 (p.2 (childStart b a h p.1)) a h)

lemma measurable_pairMap (b : SideLengths) (a : Side) (h : ℕ) : Measurable (pairMap b a h) := by
  have := countable_lengths
  have h1 : Measurable fun p : SideLengths × (SideLengths → PeelingSequence) => p.2 p.1 :=
    measurable_from_prod_countable_right fun c => measurable_pi_apply c
  exact measurable_fst.prodMk ((measurable_redirect b a h).comp (measurable_fst.prodMk
    (h1.comp (((measurable_childStart b a h).comp measurable_fst).prodMk measurable_snd))))

theorem two_target_law {π : Measure (SideLengths → PeelingSequence)} [IsProbabilityMeasure π]
    (hπ : ∀ c, π.map (fun U => U c) = peelingSequenceLaw c) (b : SideLengths) (a : Side) (h : ℕ) :
    ((peelingSequenceLaw b).prod π).map (pairMap b a h) = discreteTwoTargetLaw b a h := by
  have hm := measurable_pairMap b a h
  have hK : Measurable fun w => (π.map (Prod.mk w)).map (pairMap b a h) :=
    (Measure.measurable_map _ hm).comp Measurable.map_prodMk_left
  have he : discreteTwoTargetLaw b a h =
      (peelingSequenceLaw b).bind fun w => (π.map (Prod.mk w)).map (pairMap b a h) := by
    unfold discreteTwoTargetLaw
    congr 1
    funext w
    have hr : Measurable fun child => (w, redirectSequence b w child a h) :=
      measurable_const.prodMk ((measurable_redirect b a h).comp (measurable_const.prodMk measurable_id))
    rw [Measure.map_map hm measurable_prodMk_left]
    cases hf : forkData b w a h with
    | none =>
      have hc : (pairMap b a h) ∘ (Prod.mk w) =
          fun _ => (w, redirectSequence b w (fun _ => none) a h) := by
        funext U
        simp only [Function.comp, pairMap, Prod.mk.injEq, true_and]
        funext j
        simp only [redirectSequence, hf]
      simp only
      rw [Measure.map_dirac' hr, hc, Measure.map_const, measure_univ, one_smul]
    | some f =>
      simp only
      rw [← hπ f.2.1, Measure.map_map hr (measurable_pi_apply _)]
      congr 1
      funext U
      simp only [Function.comp, pairMap, childStart, hf]
  rw [he]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.bind_apply hs hK.aemeasurable]
  refine lintegral_congr fun w => ?_
  rw [Measure.map_map hm measurable_prodMk_left,
    Measure.map_apply (hm.comp measurable_prodMk_left) hs]
  rfl

end CriticalFK.P165
