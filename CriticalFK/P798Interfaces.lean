import CriticalFK.P798Measurable
import CriticalFK.P480Core

/-! P798: fixed routes and the numerical first-hit sampler. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P798
open I01 S48

abbrev Numbers := ℝ × (ℕ → ℝ)
def numbersLaw : Measure Numbers := seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw)

/-- Total slot readout; the law only uses positive perimeters. -/
def slot (k : ℕ) (r : ℝ) : ℕ := ⌊r * k⌋₊ % k

def Eligible (k : ℕ) (w : Option (ℕ × ℕ)) (t : ℕ) : Prop :=
  0 < t ∧ (w.getD (0,k)).1 ≤ t ∧ t < (w.getD (0,k)).2

/-- Relative target slot at a fresh birth, absolute target slot for a window. -/
def firstSlot (k : ℕ) (w : Option (ℕ × ℕ)) (z : Numbers) : ℕ :=
  if h : ∃ j, Eligible k w (slot k (z.2 j)) then slot k (z.2 (Nat.find h)) else 0

def sourceSlot (k : ℕ) (w : Option (ℕ × ℕ)) (z : Numbers) : ℕ :=
  match w with | none => slot k z.1 | some _ => 0

def relativeSplit (k t : ℕ) : S08.SideLengths := ⟨t-1,k-1-t⟩

theorem relativeSplit_perimeter {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    (relativeSplit k t).perimeter = k := by
  simp only [relativeSplit,S08.SideLengths.perimeter]
  omega

def numberSplit (k : ℕ) (w : Option (ℕ × ℕ)) (z : Numbers) : S08.SideLengths :=
  relativeSplit k (firstSlot k w z)

def GoodNumbers (k : ℕ) (w : Option (ℕ × ℕ)) (z : Numbers) : Prop :=
  sourceSlot k w z < k ∧ 0 < firstSlot k w z ∧ firstSlot k w z < k

/-- Fix the source and the positive relative target; read only physical signs. -/
def fixedWord (i t : ℕ) (x : FanInput) : List F14.Step :=
  match joinedDisk x.1.2 with
  | none => []
  | some J => (routeTrace (seeded J x.2) J.interior i ((i+t) % x.1.1)).map (·.step)

theorem fixedWord_measurable (i t : ℕ) : Measurable (fixedWord i t) := by
  apply measurable_from_prod_countable_right
  intro D
  cases hJ : joinedDisk D.2 with
  | none => simpa only [fixedWord,hJ] using
      (measurable_const : Measurable (fun _ : Seeds => ([] : List F14.Step)))
  | some J =>
    simp only [fixedWord,hJ]
    apply measurable_fibres _
      (measurable_pi_iff.2 (physicalDirection_measurable J.sample))
    intro u v h
    exact congrArg (List.map (·.step))
      (peelTrace_congr J.sample u v (congrFun h) _ _)

theorem slot_measurable (k : ℕ) : Measurable (slot k) :=
  (measurable_of_countable (fun n : ℕ => n % k)).comp
    ((measurable_id.mul_const (k : ℝ)).nat_floor)

theorem firstSlot_measurable (k : ℕ) (w) : Measurable (firstSlot k w) := by
  let p := fun z : Numbers => fun j => Eligible k w (slot k (z.2 j))
  have hp (j) : MeasurableSet {z | p z j} :=
    ((slot_measurable k).comp ((measurable_pi_apply j).comp measurable_snd))
      (t := {t | Eligible k w t}) .of_discrete
  have hm := measurable_varying (f := fun z (o : Option ℕ) =>
      o.elim 0 (fun j => slot k (z.2 j)))
    (fun o => by cases o with
      | none => exact measurable_const
      | some j => exact (slot_measurable k).comp ((measurable_pi_apply j).comp measurable_snd))
    (firstNat_measurable p hp)
  convert hm using 1
  funext z
  unfold firstSlot
  change (if h : ∃ j, p z j then slot k (z.2 (Nat.find h)) else 0) = _
  split <;> simp_all only [Option.elim_some,Option.elim_none]

theorem numberSplit_measurable (k : ℕ) (w) : Measurable (numberSplit k w) :=
  (measurable_of_countable (relativeSplit k)).comp (firstSlot_measurable k w)

theorem sourceSlot_measurable (k : ℕ) (w) : Measurable (sourceSlot k w) := by
  cases w with
  | none => exact (slot_measurable k).comp measurable_fst
  | some p => exact measurable_const

/-- The set of full numerical records with a specified split. -/
def numberCell (k : ℕ) (w : Option (ℕ × ℕ)) (A : Set Numbers) (b : S08.SideLengths) : Set Numbers :=
  A ∩ numberSplit k w ⁻¹' {b}

theorem numberCell_measurable (k : ℕ) (w) {A : Set Numbers} (hA : MeasurableSet A) (b) :
    MeasurableSet (numberCell k w A b) :=
  hA.inter ((numberSplit_measurable k w) (measurableSet_singleton b))

end CriticalFK.P798

#print axioms CriticalFK.P798.fixedWord_measurable
#print axioms CriticalFK.P798.numberSplit_measurable
