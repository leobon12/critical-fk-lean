import LQGMetric.Meas.UM
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P1122: the condition on all infinite branches of an addressed tree is
coanalytic in the countable array of activities and diameters, hence
universally measurable. Finiteness of a countable random set is Borel. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open LQGMetric
namespace CriticalFK.P1122

/-- All infinite branches shrink. -/
def Shrinks (act : List ℕ → Prop) (d : List ℕ → ℝ) : Prop :=
  ∀ a : ℕ → List ℕ, (∀ n, act (a n)) → (∀ n, ∃ i, a (n + 1) = i :: a n) →
    Tendsto (fun n => d (a n)) atTop (𝓝 0)

abbrev Arr := (List ℕ → Bool) × (List ℕ → ℝ)

/-- Reading an array at a measurable countable index. -/
theorem measurable_read {β Y : Type*} [MeasurableSpace β] [MeasurableSpace Y]
    (e : ℕ → List ℕ) {f : β → List ℕ → Y} (hf : ∀ s, Measurable fun x => f x s)
    {k : β → ℕ} (hk : Measurable k) : Measurable fun x => f x (e (k x)) := by
  have h : Measurable fun p : ℕ × β => f p.2 (e p.1) :=
    measurable_from_prod_countable_right fun n => hf (e n)
  exact h.comp (hk.prodMk measurable_id)

theorem umeas_shrinks_arr : UMeasurableSet {y : Arr | Shrinks (fun s => y.1 s = true) y.2} := by
  obtain ⟨e, he⟩ := exists_surjective_nat (List ℕ)
  have hb (n : ℕ) : Measurable fun q : Arr × (ℕ → ℕ) => q.2 n :=
    (measurable_pi_apply n).comp measurable_snd
  have h1 (n : ℕ) : MeasurableSet {q : Arr × (ℕ → ℕ) | q.1.1 (e (q.2 n)) = true} :=
    measurable_read e (f := fun (q : Arr × (ℕ → ℕ)) s => q.1.1 s)
      (fun s => (measurable_pi_apply s).comp measurable_fst.fst) (hb n)
      (measurableSet_singleton true)
  have h2 (n : ℕ) : MeasurableSet {q : Arr × (ℕ → ℕ) | ∃ i, e (q.2 (n + 1)) = i :: e (q.2 n)} :=
    ((hb (n + 1)).prodMk (hb n)) (MeasurableSet.of_discrete
      (s := {p : ℕ × ℕ | ∃ i, e p.1 = i :: e p.2}))
  have h3 : MeasurableSet {q : Arr × (ℕ → ℕ) |
      Tendsto (fun n => q.1.2 (e (q.2 n))) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) fun n =>
      measurable_read e (f := fun (q : Arr × (ℕ → ℕ)) s => q.1.2 s)
        (fun s => (measurable_pi_apply s).comp measurable_fst.snd) (hb n)
  have hS := ((MeasurableSet.iInter h1).compl.union
    ((MeasurableSet.iInter h2).compl.union h3))
  convert UMeasurableSet.setOf_forall hS using 1
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter]
  constructor
  · intro h b
    by_cases p1 : ∀ n, y.1 (e (b n)) = true
    · by_cases p2 : ∀ n, ∃ i, e (b (n + 1)) = i :: e (b n)
      · exact Or.inr (Or.inr (h (fun n => e (b n)) p1 p2))
      · exact Or.inr (Or.inl p2)
    · exact Or.inl p1
  · intro h a h1 h2
    choose b hb using fun n => he (a n)
    have := h b
    simp only [hb] at this
    exact (this.resolve_left (not_not.2 h1)).resolve_left (not_not.2 h2)

open scoped Classical in
theorem umeas_shrinks {α : Type*} [MeasurableSpace α] {act : α → List ℕ → Prop}
    {d : α → List ℕ → ℝ} (ha : ∀ s, MeasurableSet {x | act x s})
    (hd : ∀ s, Measurable fun x => d x s) :
    UMeasurableSet {x | Shrinks (act x) (d x)} := by
  have hm : Measurable fun x => ((fun s => decide (act x s), d x) : Arr) :=
    (Measurable.of_eval fun s => measurable_to_bool (by
      simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using ha s)).prodMk
      (Measurable.of_eval hd)
  convert umeas_shrinks_arr.preimage hm using 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, decide_eq_true_eq]

theorem measurableSet_finite {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : α → ι → Prop} (hP : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | {i | P x i}.Finite} := by
  have he : {x | {i | P x i}.Finite} =
      ⋃ t : Finset ι, ⋂ i, ({x | P x i}ᶜ ∪ {_x | i ∈ t}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h
      refine ⟨h.toFinset, fun i => ?_⟩
      by_cases hi : P x i
      · exact Or.inr (h.mem_toFinset.2 hi)
      · exact Or.inl hi
    · rintro ⟨t, ht⟩
      exact t.finite_toSet.subset fun i hi => (ht i).resolve_left (not_not.2 hi)
  rw [he]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iInter fun i =>
    (hP i).compl.union (MeasurableSet.const _)

#print axioms umeas_shrinks
#print axioms measurableSet_finite
end CriticalFK.P1122
