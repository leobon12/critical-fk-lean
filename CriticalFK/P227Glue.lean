import CriticalFK.S11DefsTargetReadout

/-! P227: one target system for a class of slots. At a test point the reading of a slot with that test is taken, elsewhere the
reading of a representative. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace CriticalFK.P227
open S11

variable {E ι : Type*} [MeasurableSpace E]

abbrev Three (a b : TargetSystem E) (y : E) : Prop := a.portions y = b.portions y ∧ a.chartOrder y = b.chartOrder y ∧ a.branchGrouping y = b.branchGrouping y

/-- Slots I with readings F and tests q agree wherever two of them have to agree. -/
structure Agreeing (I : Set ι) (F : ι → TargetSystem E) (q : ι → ℕ → E) (ν : ι → Measure E) : Prop where
  test : ∀ x ∈ I, ∀ x' ∈ I, ∀ y, (∃ k, q x k = y) → (∃ k, q x' k = y) → Three (F x) (F x') y
  test2 : ∀ x ∈ I, ∀ x' ∈ I, ∀ y z, (∃ k, q x k = y) → (∃ k, q x k = z) → (∃ k, q x' k = y) → (∃ k, q x' k = z) → (F x).commonPrefix y z = (F x').commonPrefix y z
  most : ∀ x ∈ I, ∀ᵐ y ∂ν x, ∀ x' ∈ I, Three (F x) (F x') y
  most2 : ∀ x ∈ I, ∀ᵐ y ∂ν x, ∀ᵐ z ∂ν x, ∀ x' ∈ I, (F x).commonPrefix y z = (F x').commonPrefix y z
  ext : ∀ x ∈ I, ∀ x' ∈ I, (F x).exteriorPortions = (F x').exteriorPortions
  pre : ∀ x ∈ I, ∀ x' ∈ I, (F x).anchorPrefix = (F x').anchorPrefix

def pick (I : Set ι) (q : ι → ℕ → E) (r : ι) (y : E) : ι := if h : ∃ x ∈ I, ∃ k, q x k = y then h.choose else r
def pick2 (I : Set ι) (q : ι → ℕ → E) (r : ι) (y z : E) : ι := if h : ∃ x ∈ I, (∃ k, q x k = y) ∧ ∃ k, q x k = z then h.choose else r

theorem pick_mem {I : Set ι} {q : ι → ℕ → E} {r : ι} (hr : r ∈ I) (y : E) : pick I q r y ∈ I := by
  unfold pick; split_ifs with h
  · exact h.choose_spec.1
  · exact hr
theorem pick2_mem {I : Set ι} {q : ι → ℕ → E} {r : ι} (hr : r ∈ I) (y z : E) : pick2 I q r y z ∈ I := by
  unfold pick2; split_ifs with h
  · exact h.choose_spec.1
  · exact hr
theorem pick_test {I : Set ι} {q : ι → ℕ → E} {r x : ι} (hx : x ∈ I) (k : ℕ) : ∃ l, q (pick I q r (q x k)) l = q x k := by
  have h : ∃ x' ∈ I, ∃ l, q x' l = q x k := ⟨x, hx, k, rfl⟩
  unfold pick; rw [dite_eq_left h]; exact h.choose_spec.2
theorem pick2_test {I : Set ι} {q : ι → ℕ → E} {r x : ι} (hx : x ∈ I) (k l : ℕ) :
    (∃ i, q (pick2 I q r (q x k) (q x l)) i = q x k) ∧ ∃ i, q (pick2 I q r (q x k) (q x l)) i = q x l := by
  have h : ∃ x' ∈ I, (∃ i, q x' i = q x k) ∧ ∃ i, q x' i = q x l := ⟨x, hx, ⟨k, rfl⟩, l, rfl⟩
  unfold pick2; rw [dite_eq_left h]; exact h.choose_spec.2

def glue (I : Set ι) (F : ι → TargetSystem E) (q : ι → ℕ → E) (r : ι) : TargetSystem E where
  portions y := (F (pick I q r y)).portions y
  commonPrefix y z := (F (pick2 I q r y z)).commonPrefix y z
  anchorIntervals := (F r).anchorIntervals
  chartOrder y := (F (pick I q r y)).chartOrder y
  branchGrouping y := (F (pick I q r y)).branchGrouping y
  exteriorPortions := (F r).exteriorPortions
  anchorPrefix := (F r).anchorPrefix

theorem glue_same {I : Set ι} {F : ι → TargetSystem E} {q : ι → ℕ → E} {ν : ι → Measure E} (H : Agreeing I F q ν) {r x : ι} (hr : r ∈ I) (hx : x ∈ I) :
    SameTargetSystem (ν x) (q x) (F x) (glue I F q r) := by
  refine ⟨fun k => H.test x hx _ (pick_mem hr _) _ ⟨k, rfl⟩ (pick_test hx k),
    fun k l => H.test2 x hx _ (pick2_mem hr _ _) _ _ ⟨k, rfl⟩ ⟨l, rfl⟩ (pick2_test hx k l).1 (pick2_test hx k l).2, ?_, ?_, H.ext x hx r hr, H.pre x hx r hr⟩
  · filter_upwards [H.most x hx] with y hy using hy _ (pick_mem hr _)
  · filter_upwards [H.most2 x hx] with y hy
    filter_upwards [hy] with z hz using hz _ (pick2_mem hr _ _)

end CriticalFK.P227
#print axioms CriticalFK.P227.glue_same
