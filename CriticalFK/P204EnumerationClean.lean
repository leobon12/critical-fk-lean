import CriticalFK.P204Kernels
import CriticalFK.P204IntervalReadout

/-! Remove repetitions from a Borel list of candidate arcs. Empty slots
are retained, so the construction also handles the empty list. -/
noncomputable section
open MeasureTheory Set
open IGBlueprint
open scoped Classical
namespace CriticalFK.P204

def arcSlotValue (S : ℕ → Option Curve) (n : ℕ) : Curve :=
  (S n).getD (Curve.const (pt 0))

def FirstArcSlot (S : ℕ → Option Curve) (n : ℕ) : Prop :=
  ∀ m, m < n → (S m).isSome → arcSlotValue S m ≠ arcSlotValue S n

def cleanArcSlots (S : ℕ → Option Curve) : ℕ → Option Curve :=
  fun n => if FirstArcSlot S n then S n else none

theorem cleanArcSlots_eq_some {S : ℕ → Option Curve} {n : ℕ} {a : Curve} :
    cleanArcSlots S n = some a ↔ S n = some a ∧ FirstArcSlot S n := by
  by_cases hn : FirstArcSlot S n <;> simp [cleanArcSlots, hn]

theorem cleanArcSlots_unique (S : ℕ → Option Curve) :
    ∀ n m a, cleanArcSlots S n = some a → cleanArcSlots S m = some a → n = m := by
  intro n m a hn hm
  obtain ⟨hn, hnf⟩ := cleanArcSlots_eq_some.mp hn
  obtain ⟨hm, hmf⟩ := cleanArcSlots_eq_some.mp hm
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim ((hmf n h (by simp [hn])) (by simp [arcSlotValue, hn, hm]))
  · exact h
  · exact False.elim ((hnf m h (by simp [hm])) (by simp [arcSlotValue, hn, hm]))

theorem cleanArcSlots_occurs (S : ℕ → Option Curve) (a : Curve) :
    (∃ n, cleanArcSlots S n = some a) ↔ ∃ n, S n = some a := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (cleanArcSlots_eq_some.mp hn).1⟩
  · intro h
    refine ⟨Nat.find h, cleanArcSlots_eq_some.mpr ⟨Nat.find_spec h, ?_⟩⟩
    intro m hm hs he
    cases hv : S m with
    | none => simp [hv] at hs
    | some b =>
      have hba : b = a := by simpa [arcSlotValue, hv, Nat.find_spec h] using he
      exact Nat.find_min h hm (hv.trans (congrArg some hba))

theorem measurable_arcSlotValue (n : ℕ) :
    Measurable (fun S => arcSlotValue S n) :=
  (measurable_option_getD _).comp (measurable_pi_apply n)

theorem measurableSet_firstArcSlot (n : ℕ) :
    MeasurableSet {S | FirstArcSlot S n} := by
  simp only [FirstArcSlot, ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro _
  convert (measurableSet_isSome.preimage (measurable_pi_apply m)).compl.union
    (measurableSet_eq_fun (measurable_arcSlotValue m) (measurable_arcSlotValue n)).compl using 1
  ext S
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
  tauto

theorem measurable_cleanArcSlots : Measurable cleanArcSlots := by
  apply Measurable.of_eval
  intro n
  exact Measurable.ite (measurableSet_firstArcSlot n) (measurable_pi_apply n) measurable_const

end CriticalFK.P204
