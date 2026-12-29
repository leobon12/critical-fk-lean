import CriticalFK.P227PoolKernel
import CriticalFK.P598Slice
import Mathlib.Probability.ConditionalProbability

/-! P1990, part 2: **the list of the targets in a window.** X is a list of points, V a set. `loc V X k` is number k among the points of X in V (`P598.localTarget`).
For independent points with law p the list in V is a list of independent points with the law of p conditioned to V (`loc_law`), so it is the same for two laws which are proportional
on V (`loc_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990

section Lists
variable {E E' : Type}

def visits (V : Set E) (X : ℕ → E) (i : ℕ) : ℕ := ((List.range i).filter fun l => decide (X l ∈ V)).length

def loc (V : Set E) (X : ℕ → E) (k : ℕ) : Option E :=
  if h : ∃ i, X i ∈ V ∧ ((List.range i).filter fun l => decide (X l ∈ V)).length = k then some (X h.choose) else none

theorem visits_count (V : Set E) (X : ℕ → E) (i : ℕ) : visits V X i = Nat.count (fun l => X l ∈ V) i := by
  unfold visits
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Nat.count_succ]
    congr 1
    by_cases h : X i ∈ V <;> simp [h]

theorem loc_spec {V : Set E} {X : ℕ → E} {k : ℕ} {v : E} : loc V X k = some v ↔ ∃ i, X i = v ∧ X i ∈ V ∧ Nat.count (fun l => X l ∈ V) i = k := by
  have hc : ∀ i, ((List.range i).filter fun l => decide (X l ∈ V)).length = Nat.count (fun l => X l ∈ V) i := visits_count V X
  unfold loc
  by_cases h : ∃ i, X i ∈ V ∧ ((List.range i).filter fun l => decide (X l ∈ V)).length = k
  · rw [dite_eq_left h]
    have s := h.choose_spec
    constructor
    · intro e; exact ⟨_,Option.some.inj e,s.1,(hc _).symm.trans s.2⟩
    · rintro ⟨i,rfl,h1,h2⟩
      have : h.choose = i := Nat.count_injective (p := fun l => X l ∈ V) s.1 h1 (((hc _).symm.trans s.2).trans h2.symm)
      rw [this]
  · rw [dite_eq_right h]
    refine ⟨fun e => (nomatch e),?_⟩
    rintro ⟨i,-,h1,h2⟩
    exact absurd ⟨i,h1,(hc i).trans h2⟩ h

theorem loc_append_aux {V : Set E} {X Y : ℕ → E} {m : ℕ} (h : ∀ i < m, X i = Y i) (h' : (loc V fun i => X (m + i)) = loc V fun i => Y (m + i)) {k : ℕ} {v : E}
    (hv : loc V X k = some v) : loc V Y k = some v := by
  obtain ⟨i,e,h1,h2⟩ := loc_spec.1 hv
  have hm : ∀ i ≤ m, Nat.count (fun l => X l ∈ V) i = Nat.count (fun l => Y l ∈ V) i := fun i hi => by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine congrArg _ (Finset.filter_congr fun l hl => ?_)
    rw [h l ((Finset.mem_range.1 hl).trans_le hi)]
  refine loc_spec.2 ?_
  by_cases hi : i < m
  · exact ⟨i,(h i hi) ▸ e,(h i hi) ▸ h1,(hm i hi.le) ▸ h2⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
    have h3 : (loc V fun i => X (m + i)) (Nat.count (fun l => X (m + l) ∈ V) j) = some v := loc_spec.2 ⟨j,e,h1,rfl⟩
    rw [h'] at h3
    obtain ⟨j',e',h1',h2'⟩ := loc_spec.1 h3
    refine ⟨m + j',e',h1',?_⟩
    rw [Nat.count_add, h2', ← hm m le_rfl, ← Nat.count_add]; exact h2

/-- The list in V is fixed by the first m points and the list of the others in V. -/
theorem loc_append {V : Set E} {X Y : ℕ → E} {m : ℕ} (h : ∀ i < m, X i = Y i) (h' : (loc V fun i => X (m + i)) = loc V fun i => Y (m + i)) : loc V X = loc V Y :=
  funext fun k => Option.ext fun v => ⟨loc_append_aux h h',loc_append_aux (fun i hi => (h i hi).symm) h'.symm⟩

theorem loc_map {V : Set E} {V' : Set E'} {A : E → E'} (h : ∀ w, A w ∈ V' ↔ w ∈ V) (X : ℕ → E) (k : ℕ) : loc V' (fun i => A (X i)) k = (loc V X k).map A := by
  refine Option.ext fun v => ?_
  rw [loc_spec, Option.map_eq_some_iff]
  simp only [h, loc_spec]
  constructor
  · rintro ⟨i,e,h1,h2⟩; exact ⟨X i,⟨i,rfl,h1,h2⟩,e⟩
  · rintro ⟨w,⟨i,rfl,h1,h2⟩,e⟩; exact ⟨i,e,h1,h2⟩

theorem loc_none {V : Set E} {X : ℕ → E} (h : ∀ i, X i ∉ V) (k : ℕ) : loc V X k = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
  obtain ⟨i,-,h1,-⟩ := loc_spec.1 hv
  exact h i h1

/-- The points in V stand at the places τ k. -/
theorem loc_nth {V : Set E} {X : ℕ → E} {B : ℕ → Bool} (h : ∀ i, X i ∈ V ↔ B i = true) (hB : (Set.ofPred fun i => B i = true).Infinite) (k : ℕ) :
    loc V X k = some (X (Nat.nth (fun i => B i = true) k)) := by
  refine loc_spec.2 ⟨_,rfl,(h _).2 (Nat.nth_mem_of_infinite hB k),?_⟩
  simp only [h]
  exact Nat.count_nth_of_infinite hB k

end Lists

section Codes
variable {E : Type} [MeasurableSpace E]

/-- An option as a point of a standard Borel space. -/
def enc (e₀ : E) : Option E → Bool × E
  | none => (false,e₀)
  | some x => (true,x)

omit [MeasurableSpace E] in
theorem enc_injective (e₀ : E) : Function.Injective (enc e₀) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · simp [enc] at h
  · simp [enc] at h
  · simp only [enc, Prod.mk.injEq, true_and] at h; rw [h]

theorem loc_measurable {V : Set E} (hV : MeasurableSet V) (e₀ : E) : Measurable fun (X : ℕ → E) (k : ℕ) => enc e₀ (loc V X k) := by
  refine measurable_pi_iff.2 fun k => ?_
  have hc : ∀ i : ℕ, Measurable fun X : ℕ → E => Nat.count (fun l => X l ∈ V) i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [Nat.count_succ]
      exact ih.add (Measurable.ite ((measurable_pi_apply i) hV) measurable_const measurable_const)
  let Q : ℕ → Set (ℕ → E) := fun i => {X | X i ∈ V ∧ Nat.count (fun l => X l ∈ V) i = k}
  have mQ : ∀ i, MeasurableSet (Q i) := fun i => ((measurable_pi_apply i) hV).inter ((hc i) (measurableSet_singleton k))
  intro S hS
  have e : (fun X : ℕ → E => enc e₀ (loc V X k)) ⁻¹' S = (⋃ i, Q i ∩ (fun X => ((true,X i) : Bool × E)) ⁻¹' S) ∪ ((⋂ i, (Q i)ᶜ) ∩ {_X | ((false,e₀) : Bool × E) ∈ S}) := by
    ext X
    by_cases h : ∃ i, X ∈ Q i
    · obtain ⟨i,hi⟩ := h
      have h1 : loc V X k = some (X i) := loc_spec.2 ⟨i,rfl,hi.1,hi.2⟩
      constructor
      · intro hx
        refine Or.inl (mem_iUnion.2 ⟨i,hi,?_⟩)
        change enc e₀ (loc V X k) ∈ S at hx
        rw [h1] at hx; exact hx
      · rintro (hx | hx)
        · obtain ⟨j,hj,hx⟩ := mem_iUnion.1 hx
          change enc e₀ (loc V X k) ∈ S
          rw [loc_spec.2 ⟨j,rfl,hj.1,hj.2⟩]; exact hx
        · exact absurd hi (mem_iInter.1 hx.1 i)
    · have h1 : loc V X k = none := Option.eq_none_iff_forall_ne_some.2 fun v hv => by
        obtain ⟨i,-,h1,h2⟩ := loc_spec.1 hv; exact h ⟨i,h1,h2⟩
      constructor
      · intro hx
        change enc e₀ (loc V X k) ∈ S at hx
        rw [h1] at hx
        exact Or.inr ⟨mem_iInter.2 fun i hi => h ⟨i,hi⟩,hx⟩
      · rintro (hx | hx)
        · obtain ⟨j,hj,-⟩ := mem_iUnion.1 hx; exact absurd ⟨j,hj⟩ h
        · change enc e₀ (loc V X k) ∈ S
          rw [h1]; exact hx.2
  rw [e]
  exact (MeasurableSet.iUnion fun i => (mQ i).inter ((measurable_const.prodMk (measurable_pi_apply i)) hS)).union
    ((MeasurableSet.iInter fun i => (mQ i).compl).inter (MeasurableSet.const _))

end Codes

end CriticalFK.P1990
