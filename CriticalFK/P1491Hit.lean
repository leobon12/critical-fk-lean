import CriticalFK.P1491Upper

/-! P1491, law of the disk in use, third part: induction on the number of the step. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1491
open CriticalFK.I01 F14 S03 P503 P578 P1498

/-- Supremum over long tapes and all fuels. -/
def most (φ : ℕ → Fil → ℝ≥0∞) (u : ℕ) (T : Fil) (x : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : diskLoops T.2 ≤ m) (n : ℕ), ∫⁻ c, hit φ u T.1 (targetedSteps n T x c).1 ∂tape m

/-- What is left after the first step. -/
def rest (φ : ℕ → Fil → ℝ≥0∞) (x : ℕ) : ℕ → Step × Fil × Fil → ℝ≥0∞
  | 0, z => φ z.2.2.1 z.2.1
  | u+1, z => most φ u z.2.2 (tgt x z.1)

theorem le_most (φ : ℕ → Fil → ℝ≥0∞) (u : ℕ) (T : Fil) (x : ℕ) {m : ℕ} (hm : diskLoops T.2 ≤ m) (n : ℕ) :
    ∫⁻ c, hit φ u T.1 (targetedSteps n T x c).1 ∂tape m ≤ most φ u T x := by
  unfold most
  exact le_iSup₂_of_le m hm (le_iSup (fun n => ∫⁻ c, hit φ u T.1 (targetedSteps n T x c).1 ∂tape m) n)

/-- What the split `z` gives on the coins which are left. -/
def after (φ : ℕ → Fil → ℝ≥0∞) (n x : ℕ) : ℕ → Step × Fil × Fil → List Bool → ℝ≥0∞
  | 0, z, _ => φ z.2.2.1 z.2.1
  | u+1, z, c => hit φ u z.2.2.1 (targetedSteps n z.2.2 (tgt x z.1) c).1

theorem after_le (φ : ℕ → Fil → ℝ≥0∞) (n x u : ℕ) (z : Step × Fil × Fil) {m : ℕ} (hm : diskLoops z.2.2.2 ≤ m) :
    ∫⁻ c, after φ n x u z c ∂tape m ≤ rest φ x u z := by
  cases u with
  | zero => simp only [after, rest, lintegral_const, measure_univ, mul_one]; exact le_rfl
  | succ u => exact le_most φ u z.2.2 (tgt x z.1) hm n

theorem hit_cons (φ : ℕ → Fil → ℝ≥0∞) (n x u : ℕ) (T : Fil) (z : Step × Fil × Fil) (c : List Bool) (e : next T.1 z.1 = z.2.2.1) :
    hit φ u T.1 ((z.1, z.2.1) :: (targetedSteps n z.2.2 (tgt x z.1) c).1) = after φ n x u z c := by
  cases u <;> simp only [hit, after, e]

theorem most_le (φ : ℕ → Fil → ℝ≥0∞) (u : ℕ) (T : Fil) (x : ℕ) :
    most φ u T x ≤ ∑' z, if Comp T x z then (1/2) ^ uses z.1 * rest φ x u z else 0 := by
  refine iSup₂_le fun m hm => iSup_le fun n => ?_
  cases n with
  | zero => cases u <;> simp [targetedSteps, hit]
  | succ n =>
    refine (lintegral_mono fun c => ?_).trans (split_integral (after φ n x u) (rest φ x u) (fun z _ m' hm' => after_le φ n x u z hm') hm)
    rcases steps_cases n T x c with h | ⟨z, hz, hc, h⟩
    · rw [h]; cases u <;> simp [hit]
    · refine le_trans ?_ (ENNReal.le_tsum z)
      rw [ite_eq_left ⟨hz, hc⟩, h, hit_cons φ n x u T z _ (moves_next hz.2.1).1.symm]

/-- **Uniform bound for the contribution of one step.** -/
theorem hit_le (φ : ℕ → Fil → ℝ≥0∞) {K : ℝ≥0∞} (hK : ∀ p x, ∑' m : Move, stepW p x m * φ (next p m.1) m.2 ≤ K) :
    ∀ u p x, ∫⁻ D, most φ u ⟨p,D⟩ x ∂criticalDisk p ≤ K := by
  have start : ∀ u p x, ∫⁻ D, most φ u ⟨p,D⟩ x ∂criticalDisk p ≤
      ∑' m : Move, stepW p x m * ∫⁻ N, rest φ x u (m.1, m.2, ⟨next p m.1, N⟩) ∂criticalDisk (next p m.1) := fun u p x =>
    (lintegral_mono fun D => most_le φ u ⟨p,D⟩ x).trans (split_average p x _)
  intro u
  induction u with
  | zero =>
    intro p x
    refine (start 0 p x).trans (le_trans (ENNReal.tsum_le_tsum fun m => mul_le_mul_right ?_ _) (hK p x))
    have : IsProbabilityMeasure (criticalDisk (next p m.1)) := P397.disk_probability _
    simp only [rest, lintegral_const, measure_univ, mul_one, le_refl]
  | succ u ih =>
    intro p x
    have h1 : ∀ m : Move, ∫⁻ N, rest φ x (u+1) (m.1, m.2, ⟨next p m.1, N⟩) ∂criticalDisk (next p m.1) ≤ K := fun m => ih (next p m.1) (tgt x m.1)
    calc _ ≤ _ := start (u+1) p x
      _ ≤ ∑' m : Move, stepW p x m * K := ENNReal.tsum_le_tsum fun m => mul_le_mul_right (h1 m) _
      _ = (∑' m, stepW p x m) * K := ENNReal.tsum_mul_right
      _ ≤ 1 * K := mul_le_mul_left (step_total p x) _
      _ = K := one_mul K

end CriticalFK.P1491
