import CriticalFK.P04IID
import Mathlib.Probability.Independence.InfinitePi
import IGBlueprint.Lib.N42_1FinMList

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CriticalFK.P223

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]

def prefixRange (a : ℕ → Y) : ℕ → List Y
  | 0 => []
  | n + 1 => if a n ∈ prefixRange a n then prefixRange a n else a n :: prefixRange a n

theorem mem_prefixRange (a : ℕ → Y) (n : ℕ) (y : Y) :
    y ∈ prefixRange a n ↔ ∃ k < n, a k = y := by
  induction n generalizing y with
  | zero => simp [prefixRange]
  | succ n ih =>
    simp only [prefixRange]
    split_ifs with h
    · rw [ih]
      constructor
      · rintro ⟨k, hk, he⟩; exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
      · rintro ⟨k, hk, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact ⟨k, hk, he⟩
        · exact ((ih _).mp h).imp fun i hi => ⟨hi.1, hi.2.trans he⟩
    · rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, hk, he⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
      · rintro ⟨k, hk, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact Or.inr ⟨k, hk, he⟩
        · exact Or.inl he.symm

theorem nodup_prefixRange (a : ℕ → Y) (n : ℕ) : (prefixRange a n).Nodup := by
  induction n with
  | zero => simp [prefixRange]
  | succ n ih =>
    simp only [prefixRange]
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.2 ⟨h, ih⟩

theorem measurable_prefixRange (n : ℕ) : Measurable (fun a : ℕ → Y => prefixRange a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : MeasurableSet {a : ℕ → Y | a n ∈ prefixRange a n} := by
      simp only [mem_prefixRange, setOf_exists]
      exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
        (measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply n))
    exact Measurable.ite hm ih
      (IGBlueprint.Lib.N42_1Fin.measurable_cons (measurable_pi_apply n) ih)

def CoversRange (a : ℕ → Y) (n : ℕ) : Prop := ∀ m, ∃ k < n, a k = a m

theorem measurableSet_coversRange (n : ℕ) :
    MeasurableSet {a : ℕ → Y | CoversRange a n} := by
  unfold CoversRange
  simp only [setOf_forall, setOf_exists]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (measurableSet_eq_fun
      (measurable_pi_apply k) (measurable_pi_apply m))

theorem finite_range_iff_covers (a : ℕ → Y) :
    (range a).Finite ↔ ∃ n, CoversRange a n := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := (h.image (Function.invFun a)).bddAbove
    refine ⟨N + 1, fun m => ⟨Function.invFun a (a m), ?_, ?_⟩⟩
    · exact Nat.lt_succ_of_le (hN (mem_image_of_mem _ (mem_range_self m)))
    · exact Function.apply_invFun_apply
  · rintro ⟨n, hn⟩
    apply (Finset.finite_toSet (Finset.range n)).image a |>.subset
    rintro y ⟨m, rfl⟩
    obtain ⟨k, hk, he⟩ := hn m
    exact ⟨k, Finset.mem_range.2 hk, he⟩

theorem measurableSet_finite_range : MeasurableSet {a : ℕ → Y | (range a).Finite} := by
  simp only [finite_range_iff_covers, setOf_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_coversRange (Y := Y) n

private theorem rangeCount_exists (a : ℕ → Y) :
    ∃ n, CoversRange a n ∨ ¬ (range a).Finite := by
  by_cases h : (range a).Finite
  · obtain ⟨n, hn⟩ := (finite_range_iff_covers a).1 h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr h⟩

def rangeCount (a : ℕ → Y) : ℕ := Nat.find (rangeCount_exists a)

theorem measurable_rangeCount : Measurable (rangeCount : (ℕ → Y) → ℕ) := by
  apply measurable_find
  intro n
  exact (measurableSet_coversRange n).union measurableSet_finite_range.compl

def finiteRangeList (a : ℕ → Y) : List Y := prefixRange a (rangeCount a)

theorem measurable_finiteRangeList : Measurable (finiteRangeList : (ℕ → Y) → List Y) :=
  IGBlueprint.Lib.N42_1Fin.measurable_cases measurable_rangeCount measurable_prefixRange

theorem finiteRangeList_spec (a : ℕ → Y) (ha : (range a).Finite) :
    (finiteRangeList a).Nodup ∧ ∀ y, y ∈ finiteRangeList a ↔ y ∈ range a := by
  refine ⟨nodup_prefixRange a _, fun y => ?_⟩
  have hc : CoversRange a (rangeCount a) :=
    (Nat.find_spec (rangeCount_exists a)).resolve_right (not_not_intro ha)
  rw [finiteRangeList, mem_prefixRange]
  constructor
  · rintro ⟨k, _, he⟩; exact ⟨k, he⟩
  · rintro ⟨m, rfl⟩; exact hc m

end CriticalFK.P223
