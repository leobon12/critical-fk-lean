import CriticalFK.P1102Outline
import CriticalFK.P203MixedValidity

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1102
open S10

def filterWalls (A : Set S10.Wall) (S : WallSystem) : WallSystem :=
  fun n => if selectedWall S n ∈ A then S n else none

theorem filterWalls_slot (A : Set S10.Wall) (S : WallSystem) (n : ℕ) (W : S10.Wall) :
    filterWalls A S n = some W ↔ S n = some W ∧ W ∈ A := by
  by_cases h : selectedWall S n ∈ A
  · simp only [filterWalls, if_pos h]
    constructor
    · intro he
      exact ⟨he, by simpa [selectedWall, he] using h⟩
    · exact And.left
  · simp only [filterWalls, if_neg h, reduceCtorEq, false_iff, not_and]
    intro he
    simpa [selectedWall, he] using h

theorem measurable_filterWalls {A : Set S10.Wall} (hA : MeasurableSet A) :
    Measurable (filterWalls A) := by
  apply measurable_pi_iff.2
  intro n
  exact (measurable_pi_apply n).ite ((P203.measurable_selectedWall n) hA)
    measurable_const

theorem occurs_filterWalls {A : Set S10.Wall} {S : WallSystem} {W : S10.Wall} :
    Occurs (filterWalls A S) W ↔ Occurs S W ∧ W ∈ A := by
  simp only [Occurs, filterWalls_slot, exists_and_right]

theorem valid_filterWalls {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (A : Set S10.Wall) : ValidSystem p (filterWalls A S) := by
  refine ⟨fun W hW => hS.1 W (occurs_filterWalls.1 hW).1, ?_, ?_, ?_⟩
  · intro n m W V hn hm he
    exact hS.2.1 n m W V (filterWalls_slot _ _ _ _ |>.1 hn).1
      (filterWalls_slot _ _ _ _ |>.1 hm).1 he
  · intro ε hε
    apply (hS.2.2.1 ε hε).subset
    rintro n ⟨W, hn, hd⟩
    exact ⟨W, (filterWalls_slot _ _ _ _ |>.1 hn).1, hd⟩
  · intro W V hW hV he
    exact hS.2.2.2 W V (occurs_filterWalls.1 hW).1
      (occurs_filterWalls.1 hV).1 he

theorem counting_filterWalls (A : Set S10.Wall) (hA : MeasurableSet A) (S : WallSystem) :
    P203.wallCounting (filterWalls A S) = (P203.wallCounting S).restrict A := by
  ext E hE
  rw [Measure.restrict_apply hE]
  simp only [P203.wallCounting, Measure.sum_apply _ hE,
    Measure.sum_apply _ (hE.inter hA)]
  apply tsum_congr
  intro n
  cases he : S n with
  | none => simp [filterWalls, selectedWall, he]
  | some W =>
    by_cases hw : W ∈ A
    · simp [filterWalls, selectedWall, he, hw, Measure.dirac_apply', hE, hA,
        Set.indicator]
    · simp [filterWalls, selectedWall, he, hw, Measure.dirac_apply', hE, hA,
        Set.indicator]

def diskListReadout (R n : ℕ) (x : Fld (P203.fieldBall R) × WallSystem) :
    LocalState n :=
  (reduceField commonPeriod (restrictField (P203.fieldBall n) x.1),
    filterWalls {W | W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)} x.2)

theorem measurable_diskListReadout {R n : ℕ} (hn : n ≤ R) :
    Measurable (diskListReadout R n) :=
  ((Lib.N21_2Fin.measurable_reduce _).comp
    ((Lib.N25_2.measurable_restrictField (P203.fieldBall_mono hn)).comp
      measurable_fst)).prodMk
    ((measurable_filterWalls (P203.measurableSet_wallTrace_subset_open
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball))).comp measurable_snd)

theorem observation_diskListReadout (R n : ℕ) :
    stateObservation n ∘ diskListReadout R n = P203.diskLocalReadout R n := by
  funext x
  apply Prod.ext
  · rfl
  · exact counting_filterWalls _ (P203.measurableSet_wallTrace_subset_open
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)) x.2

theorem diskListReadout_good {p : Bool} {R n : ℕ}
    {x : Fld (P203.fieldBall R) × WallSystem} (hx : ValidSystem p x.2) :
    StateGood p n (diskListReadout R n x) :=
  ⟨valid_filterWalls hx _, fun _ h => (occurs_filterWalls.1 h).2⟩

end CriticalFK.P1102
