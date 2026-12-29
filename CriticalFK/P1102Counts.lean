import CriticalFK.P1102Outline
import MoT.S04J1

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1102
open S10

instance wall_standardBorel : StandardBorelSpace S10.Wall := P206.wall_standardBorel

theorem counting_finite_window (S : WallSystem) {A : Set S10.Wall}
    (hA : MeasurableSet A) (hfin : {n | ∃ W, S n = some W ∧ W ∈ A}.Finite) :
    P203.wallCounting S A < ∞ := by
  rw [P203.wallCounting, Measure.sum_apply _ hA]
  rw [tsum_eq_sum (s := hfin.toFinset) (fun n hn => ?_)]
  · apply ENNReal.sum_lt_top.2
    intro n hn
    split_ifs <;> simp [Set.indicator] <;> split_ifs <;> simp
  · have hn' : ¬ ∃ W, S n = some W ∧ W ∈ A := by simpa using hn
    cases he : S n with
    | none => simp [he]
    | some W =>
      have hw : W ∉ A := fun hw => hn' ⟨W, he, hw⟩
      simp [he, selectedWall, Measure.dirac_apply', hA, hw]

/-- The exceptional zero-diameter window is essential to cover all walls,
including junk walls. Valid lists give it mass zero. -/
def countWindow : ℕ → Set S10.Wall
  | 0 => {W | W.loop.diameter ≤ 0}
  | k + 1 => {W | 1 / ((k : ℝ) + 1) ≤ W.loop.diameter}

theorem measurable_countWindow (k : ℕ) : MeasurableSet (countWindow k) := by
  have hd := P38.measurable_loopDiameter.comp P206.measurable_wallCode.fst
  cases k with
  | zero => exact measurableSet_le hd measurable_const
  | succ k => exact measurableSet_le measurable_const hd

theorem countWindow_cover : ⋃ k, countWindow k = univ := by
  apply eq_univ_of_forall
  intro W
  by_cases h : W.loop.diameter ≤ 0
  · exact mem_iUnion.2 ⟨0, h⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_not_ge h)
    exact mem_iUnion.2 ⟨k + 1, hk.le⟩

theorem valid_countWindow {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (k : ℕ) : P203.wallCounting S (countWindow k) < ∞ := by
  apply counting_finite_window S (measurable_countWindow k)
  cases k with
  | zero =>
    have he : {n | ∃ W, S n = some W ∧ W ∈ countWindow 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro n ⟨W, hn, hd⟩
      exact (P38.simple_loop_positive_diameter (hS.1 W ⟨n, hn⟩).1.1).not_ge hd
    rw [he]
    exact finite_empty
  | succ k => exact hS.2.2.1 _ (by positivity)

abbrev CountCode := ℕ × MoT.S04J1.alg S10.Wall → ℝ≥0∞

def countCode : Measure S10.Wall → CountCode := MoT.S04J1.obs countWindow

theorem measurable_countCode : Measurable countCode :=
  MoT.S04J1.measurable_obs measurable_countWindow

theorem countCode_injective_at_valid {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {μ : Measure S10.Wall}
    (he : countCode (P203.wallCounting S) = countCode μ) :
    P203.wallCounting S = μ :=
  MoT.S04J1.obs_inj countWindow_cover (valid_countWindow hS) he

abbrev CodedState (n : ℕ) := LocalAuxiliaryField (P203.fieldBall n) × CountCode

instance codedState_standardBorel (n : ℕ) : StandardBorelSpace (CodedState n) := by
  letI := P203.local_auxiliary_standardBorel _ (P203.fieldBall_nonempty n)
  exact inferInstanceAs (StandardBorelSpace
    (LocalAuxiliaryField (P203.fieldBall n) × CountCode))

def codeObservation (n : ℕ) (x : P1023.JointLocalSpace n) : CodedState n :=
  (x.1, countCode x.2)

theorem measurable_codeObservation (n : ℕ) : Measurable (codeObservation n) :=
  measurable_fst.prodMk (measurable_countCode.comp measurable_snd)

theorem codeObservation_injective_at_valid {p : Bool} {n : ℕ} {x : LocalState n}
    (hx : ValidSystem p x.2) {y : P1023.JointLocalSpace n}
    (he : codeObservation n (stateObservation n x) = codeObservation n y) :
    stateObservation n x = y := by
  apply Prod.ext
  · exact congrArg (fun z : CodedState n => z.1) he
  · exact countCode_injective_at_valid hx
      (congrArg (fun z : CodedState n => z.2) he)

#print axioms codeObservation_injective_at_valid

end CriticalFK.P1102
