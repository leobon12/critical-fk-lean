import CriticalFK.P221PatternAssembly
import Mathlib.Data.Set.Finite.List

/-! Finite exact depth lists, including unused-chart entries. Bounds are
required only when an actual local rim or layer operation uses the chart. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem finite_lists_with_alphabet {A : Type*} (values : Set A)
    (hf : values.Finite) (n : ℕ) :
    {l : List A | l.length = n ∧ ∀ x ∈ l, x ∈ values}.Finite := by
  induction n with
  | zero =>
    apply (finite_singleton ([] : List A)).subset
    intro l hl
    exact mem_singleton_iff.mpr (List.length_eq_zero_iff.mp hl.1)
  | succ n ih =>
    apply ((hf.prod ih).image (fun p : A × List A => p.1 :: p.2)).subset
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a l =>
      refine ⟨(a, l), ⟨hl.2 a (by simp), ?_⟩, rfl⟩
      exact ⟨by simpa using hl.1, fun x hx => hl.2 x (by simp [hx])⟩

theorem finite_relativeDepths {T : Type*} (C : T → UnroutedCaller)
    (V : Window) (origins : T → DepthOrigins) (charts : List Window)
    (hcharts : ∀ t, (origins t).map Prod.fst = charts)
    (lower upper : ℤ)
    (hbound : ∀ t e, e ∈ origins t →
      ((frontier (points (C t).node.domain) ∪ stageTrace (C t) 0 ∪
        stageTrace (C t) 1) ∩ points e.1).Nonempty →
      (points (C t).node.domain ∩ points e.1).Nonempty →
      lower ≤ ((C t).depth : ℤ) - e.2 ∧ ((C t).depth : ℤ) - e.2 ≤ upper) :
    (range (fun t => (restrictCaller (C t) V (origins t)).relativeDepth)).Finite := by
  let alphabet : Set (Option ℤ) := insert none (some '' Icc lower upper)
  have hf : alphabet.Finite := ((finite_Icc lower upper).image some).insert none
  apply (finite_lists_with_alphabet alphabet hf charts.length).subset
  rintro l ⟨t, rfl⟩
  constructor
  · simpa only [restrictCaller, List.length_map] using congrArg List.length (hcharts t)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    split_ifs with huse
    · exact Or.inr ⟨_, hbound t e he huse.1 huse.2, rfl⟩
    · exact Or.inl rfl

/-- Separate finite chart bounds can be replaced by their joint extrema.
The chart at a used list entry is read from the common chart list. -/
theorem finite_relativeDepths_of_chart_bounds {T : Type*} (C : T → UnroutedCaller)
    (V : Window) (origins : T → DepthOrigins) (charts : List Window)
    (hcharts : ∀ t, (origins t).map Prod.fst = charts)
    (lower upper : Window → ℤ)
    (hbound : ∀ t e, e ∈ origins t →
      ((frontier (points (C t).node.domain) ∪ stageTrace (C t) 0 ∪
        stageTrace (C t) 1) ∩ points e.1).Nonempty →
      (points (C t).node.domain ∩ points e.1).Nonempty →
      lower e.1 ≤ ((C t).depth : ℤ) - e.2 ∧
        ((C t).depth : ℤ) - e.2 ≤ upper e.1) :
    (range (fun t => (restrictCaller (C t) V (origins t)).relativeDepth)).Finite := by
  obtain ⟨lo, hlo⟩ := (charts.finite_toSet.image lower).bddBelow
  obtain ⟨hi, hhi⟩ := (charts.finite_toSet.image upper).bddAbove
  apply finite_relativeDepths C V origins charts hcharts lo hi
  intro t e he htrace hdom
  have hm : e.1 ∈ charts := by
    rw [← hcharts t]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hb := hbound t e he htrace hdom
  exact ⟨(hlo ⟨e.1, hm, rfl⟩).trans hb.1, hb.2.trans (hhi ⟨e.1, hm, rfl⟩)⟩

end CriticalFK.P221
