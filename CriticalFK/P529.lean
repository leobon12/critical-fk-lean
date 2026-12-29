import CriticalFK.I01StatementsChartCompiler
import CriticalFK.P161PeelWord
import CriticalFK.P73Proofs

/-! Normalization and exact semantics of the actual finite reference sampler. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P529
open F14 S08 I01

/-- A negative raw move has one nonzero marked bridge contribution. The empty
face word has the same increment as a zero-child bridge but has weight zero. -/
lemma marked_bridge_sum (side : Side) (j : ℕ) :
    (∑' s, if forgetStep s = (side, -(j : ℤ) - 2)
      then ENNReal.ofReal (markedWeight s) else 0) =
      ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde
        (side, -(j : ℤ) - 2)) := by
  rw [moveWeight, P161.side_bridge, tsum_eq_single (.bridge side j)]
  · rw [ite_eq_left (by rfl)]
    rfl
  · rintro (⟨side', j'⟩ | ⟨side', runs⟩) hs
    · rw [ite_eq_right]
      intro h
      simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
      apply hs
      rw [h.1]
      congr 1
      omega
    · split_ifs with h
      · simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
        have : runs.length = 0 := by omega
        simp [markedWeight, this]
      · rfl

/-- The ring interleavings at fixed outer length sum to the raw face weight. -/
lemma marked_face_sum (side : Side) (k : ℕ) :
    (∑' s, if forgetStep s = (side, (k : ℤ) - 1)
      then ENNReal.ofReal (markedWeight s) else 0) =
      ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde
        (side, (k : ℤ) - 1)) := by
  rw [moveWeight, P161.side_face_E P73.E3_3_of, P161.tsum_step]
  have hbridge : (∑' p : Side × ℕ,
      if forgetStep (.bridge p.1 p.2) = (side, (k : ℤ) - 1)
      then ENNReal.ofReal (markedWeight (.bridge p.1 p.2)) else 0) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro p
    rw [ite_eq_right]
    intro h
    simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
    omega
  rw [hbridge, zero_add, ENNReal.tsum_prod', tsum_eq_single side]
  swap
  · intro side' hs
    apply ENNReal.tsum_eq_zero.mpr
    intro runs
    rw [ite_eq_right]
    intro h
    exact hs (congrArg Prod.fst h)
  have hface : ∀ runs : List ℕ,
      (if forgetStep (.face side runs) = (side, (k : ℤ) - 1)
        then ENNReal.ofReal (markedWeight (.face side runs)) else 0) =
      if runs.length = k + 1 then
        1 / 8 * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1 + runs.sum) * S03.f runs.sum)
      else 0 := by
    intro runs
    by_cases hl : runs.length = k + 1
    · rw [ite_eq_left (by
        simp only [forgetStep, Step.side, Step.increment, hl]
        push_cast
        congr 1
        ring), ite_eq_left hl, markedWeight, ite_eq_left (by omega), hl,
        P161.cStar_inv_sq, mul_assoc, ENNReal.ofReal_mul (by norm_num),
        P161.eighth_ofReal]
    · rw [ite_eq_right hl, ite_eq_right]
      intro h
      simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
      omega
  rw [tsum_congr hface]
  exact P161.lenSum_mul_left _ _ _

/-- Forgetting all run marks gives precisely the mass used in the denominator. -/
lemma marked_fiber_mass (a : RawMove) :
    (∑' s, if forgetStep s = a then ENNReal.ofReal (markedWeight s) else 0) =
      ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a) := by
  obtain ⟨side, d⟩ := a
  rcases P161.int_cases d with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact marked_bridge_sum side j
  · exact marked_face_sum side k

/-- Every compatible tagged child disk has total mass one, including degree zero. -/
lemma terminal_mass_sum (p : ℕ) :
    (∑' D : S08.Filling, S13.terminalAtomMass (some p) D) = 1 := by
  obtain ⟨hpos, hfin, -⟩ :=
    P75.critical_finite_positive_of_recursion P73.E3_3_of p
  rw [ENNReal.tsum_sigma', tsum_eq_single p]
  · simp only [S13.terminalAtomMass, ↓reduceIte]
    simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← S03.diskPartition]
    exact ENNReal.mul_inv_cancel hpos.ne' hfin
  · intro q hq
    simp [S13.terminalAtomMass, Ne.symm hq]

theorem ReferenceDecorationNormalization_of : I01.ReferenceDecorationNormalization := by
  intro a ha
  rw [ENNReal.tsum_prod']
  calc
    _ = ∑' s : Step, (if forgetStep s = a then ENNReal.ofReal (markedWeight s) else 0) /
        ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a) := by
      apply tsum_congr
      intro s
      by_cases h : forgetStep s = a
      · simp [stepDecorationMass, h, ENNReal.tsum_mul_left, terminal_mass_sum]
      · simp [stepDecorationMass, h]
    _ = 1 := by
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, marked_fiber_mass]
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top

theorem D7_14_actual_of : I01.D7_14_actual :=
  I01.D7_14_actual_of S13.reference_probability

theorem D7_14_actual_fiber_of : I01.D7_14_actual_fiber := by
  intro c b P a
  rfl

theorem E7_1_actual_of : I01.E7_1_actual := compiledProgram_exact

end CriticalFK.P529
