import CriticalFK.S22DefsAddressFamily
import CriticalFK.S22DefsJoint

/-! Small compiled truth checks, deliberately separate from the theorem
ledger. No probabilistic theorem is assumed to manufacture a witness. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal Classical
namespace CriticalFK.S22

def emptyIntegrationPlan : IntegrationPlan 0 0 0 0 0 0 where
  scales := ⟨4096, 64, 0, 2⟩
  equalities := S21.emptyEquality
  chunkLeft := Fin.elim0
  chunkRight := Fin.elim0
  tests := Fin.elim0
  forcedTime := Fin.elim0
  finest := Fin.elim0
  coarsest := Fin.elim0

example : Nonempty (ShellTest 1) := ⟨⟨0, 0, true, {(0,0)}, false⟩⟩
example : Nonempty (IntegrationPlan 0 0 0 0 0 0) := ⟨emptyIntegrationPlan⟩

example : emptyIntegrationPlan.Valid 32 (1/4) := by
  norm_num [IntegrationPlan.Valid, emptyIntegrationPlan, S21.Scales.J, S21.Scales.g]
  refine ⟨?_, fun i => Fin.elim0 i⟩
  intro j hj
  interval_cases j
  · norm_num [S21.Scales.r]
    have h := Real.log_nonneg (show (1:ℝ) ≤ 4096 by norm_num)
    linarith
  · norm_num [S21.Scales.r]
    have hlog : Real.log (4096:ℝ) = 2*Real.log 64 := by
      rw [show (4096:ℝ) = 64^2 by norm_num, Real.log_pow]
      norm_num
    have h := Real.log_nonneg (show (1:ℝ) ≤ 64 by norm_num)
    rw [hlog]
    linarith

example (A a : ℝ) : emptyIntegrationPlan.event A a = Set.univ := by
  ext x
  simp [IntegrationPlan.event]
example (lambda θ : ℝ) : emptyIntegrationPlan.shellProfit lambda θ = 0 := by
  simp [IntegrationPlan.shellProfit]
example : emptyIntegrationPlan.profit = 0 := by
  simp [IntegrationPlan.profit, F09.rankIntegral, F09.thresholdRank, Matrix.rank]

def emptyAddressFamily : AddressFamily where
  d := 0
  R := 64
  scales := fun _ => ⟨4096,64,0,2⟩
  leaves := fun _ => 0
  tags := fun _ => 1
  offsets := fun _ => 1
  depth := fun _ => Fin.elim0
  keep := fun _ => ∅
  assignments := fun _ _ => 0
  rows := fun _ => 0
  chunks := fun _ => 0
  windows := fun _ => 0
  forced := fun _ => 0
  horizon := fun _ => 0
  plan := fun _ _ => Fin.elim0
  auxiliary := fun _ _ => Fin.elim0
  covered := fun _ _ => Fin.elim0

example : Nonempty AddressFamily := ⟨emptyAddressFamily⟩
example (lambda A a Cp Cs : ℝ) (n v : ℕ) :
    emptyAddressFamily.countMass lambda A a Cp Cs n v = 0 := by
  unfold AddressFamily.countMass
  rw [show emptyAddressFamily.keep n = ∅ from rfl]
  simp only [Finset.filter_empty, Finset.sum_empty]

theorem zero_pathSupremum (T : ℝ≥0) : pathSupremum (fun _ => 0) T = 0 := by
  have h : (fun _ : ℝ≥0 => (0 : ℝ)) '' Set.Icc 0 T = {0} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rfl
    · intro hz
      have hz' : z = 0 := hz
      subst z
      exact ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
  rw [pathSupremum, h]
  exact csSup_singleton 0
example (T : ℝ≥0) : pathMaximum (fun _ => 0) T = 0 := by
  simpa only [pathMaximum, abs_zero, pathSupremum] using zero_pathSupremum T
example (F : ℤ → ℝ) (q : ℤ) : positionAverage F {q} = F q := by
  simp [positionAverage]
example : shellIntegral (fun _ : Fin 0 => 0) (fun _ => 1) = 1 := by
  simp [shellIntegral]
example : shellOscillation (fun _ => 0) (fun _ => Fin.elim0) = 0 := by
  simp [shellOscillation, F10.oscillation, F10.partialSum]
example (a : Fin 2) : chunkDisplacement {0} (fun _ _ => 7) a = 7 := by
  simp [chunkDisplacement]
example : setCoefficient {0,1} 2 0 0 1 0 = 1 := by
  norm_num [setCoefficient]
example : setCoefficient {0,1} 2 0 0 1 1 = 0 := by
  norm_num [setCoefficient]
example : calibrationRoot (Measure.dirac 0) (1/2) = 1 := by
  apply calibrationRoot_fallback
  simp [calibrationResponse]

theorem calibrationRoot_spec (μ : Measure ℝ) (t : ℝ)
    (h : ∃! a : ℝ, 0 < a ∧ calibrationResponse μ a = t) :
    0 < calibrationRoot μ t ∧ calibrationResponse μ (calibrationRoot μ t) = t := by
  simp only [calibrationRoot, dif_pos h]
  exact h.exists.choose_spec

end CriticalFK.S22
