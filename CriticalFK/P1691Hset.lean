import CriticalFK.P1691Way
import CriticalFK.P912Code

/-! P1691: the walk events of a random fan are measurable. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1691
open I01 S48 P910

/-- The walk to `a` exists in the fan from the window `w`, and ends at a disk with perimeter in `A`. -/
def Walks (w : Option (ℕ × ℕ)) (A : Set ℕ) (a : List ℕ) : Set FanInput :=
  {x | ∃ J, joinedDisk x.1.2 = some J ∧ Way (seeded J x.2) A a (startCaller J x.2 w)}

theorem way_measurable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (A : Set ℕ) : ∀ (a : List ℕ) (c : P912.JCl J),
    MeasurableSet {u : Seeds | Way (seeded J u) A a c} := by
  intro a
  induction a with
  | nil => intro c; exact MeasurableSet.const (c.disk.filling.1 ∈ A)
  | cons i a ih =>
    intro c
    have e : {u : Seeds | Way (seeded J u) A (i :: a) c} = ⋃ d : P912.JCl J, ⋃ r : P912.Rec J 0,
        {u | descendCaller (seeded J u) c [i] = some d} ∩ ({u | P912.record J 0 u c = r} ∩
          ({_u | rest r.2.2.1 r.2.2.2.1 < d.disk.filling.1} ∩ {u | Way (seeded J u) A a d})) := by
      ext u
      have h1 : ∀ d, descendCaller (seeded J u) c [i] = some d ↔ (callerChildren (seeded J u) c)[i]? = some d := fun d => by
        simp only [descendCaller]; cases (callerChildren (seeded J u) c)[i]? <;> rfl
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, h1, Way]
      constructor
      · rintro ⟨d, h2, h3, h4⟩; exact ⟨d, _, h2, rfl, h3, h4⟩
      · rintro ⟨d, r, h2, rfl, h3, h4⟩; exact ⟨d, h2, h3, h4⟩
    rw [e]
    exact .iUnion fun d => .iUnion fun r => (P912.descendCaller_measurable J.sample [i] c (MeasurableSet.of_discrete (s := {some d}))).inter
      ((P912.measurableSet_record J 0 c r).inter ((MeasurableSet.const _).inter (ih d)))

theorem walks_measurable (w : Option (ℕ × ℕ)) (A : Set ℕ) (a : List ℕ) : MeasurableSet (Walks w A a) := by
  refine P480.countable_fst_measurable fun D => ?_
  cases hJ : joinedDisk D.2 with
  | none =>
    have : {u : Seeds | (D, u) ∈ Walks w A a} = ∅ := eq_empty_of_forall_notMem fun u ⟨J, h, _⟩ => by rw [hJ] at h; cases h
    rw [this]; exact .empty
  | some J =>
    have h1 : Measurable fun u : Seeds => startCaller J u w := by
      cases w with
      | none => exact P912.freshCaller_measurable J.sample J.interior true
      | some w => exact measurable_const
    have e : {u : Seeds | (D, u) ∈ Walks w A a} = ⋃ c : P912.JCl J, {u | startCaller J u w = c} ∩ {u | Way (seeded J u) A a c} := by
      ext u
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
      constructor
      · rintro ⟨J', h, h'⟩; obtain rfl := Option.some.inj (hJ.symm.trans h); exact h'
      · intro h; exact ⟨J, hJ, h⟩
    rw [e]
    exact .iUnion fun c => (h1 (MeasurableSet.of_discrete (s := {c}))).inter (way_measurable J A a c)

end CriticalFK.P1691
