import CriticalFK.P77Hilbert
import Mathlib.Analysis.Normed.Group.Tannery

/-! Left continuity of the actual disk sums at the critical fugacity. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalFK.P77
open S03

lemma diskWeight_toReal {p : ℕ} {x : ℝ} (hx : 0 ≤ x) (D : Disk p) :
    (diskWeight x D).toReal = 2^diskLoops D*x^diskVolume D := by
  simp [diskWeight, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx]

lemma diskWeight_ne_top {p : ℕ} (x : ℝ) (D : Disk p) : diskWeight x D ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

lemma F_eq_tsum (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    F p x = ∑' D : Disk p, (2:ℝ)^diskLoops D*x^diskVolume D := by
  unfold F diskPartition
  rw [ENNReal.tsum_toReal_eq (diskWeight_ne_top x)]
  exact tsum_congr (diskWeight_toReal hx)

theorem F_tendsto {p : ℕ} (hfin : diskPartition p X ≠ ⊤) {u : ℕ → ℝ}
    (hu : ∀ n, 0 < u n ∧ u n < X) (hl : Tendsto u atTop (𝓝 X)) :
    Tendsto (fun n => F p (u n)) atTop (𝓝 (F p X)) := by
  have hs : Summable (fun D : Disk p => (2:ℝ)^diskLoops D*X^diskVolume D) := by
    have := ENNReal.summable_toReal hfin
    simpa only [diskWeight_toReal X_pos.le] using this
  rw [F_eq_tsum p X_pos.le]
  simp only [fun n => F_eq_tsum p (hu n).1.le]
  apply tendsto_tsum_of_dominated_convergence hs
  · intro D
    exact (hl.pow _).const_mul _
  · refine Eventually.of_forall fun n D => ?_
    have h0 := (hu n).1.le
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (hu n).2.le

/-- A left limit at `X` may be tested along sequences inside `(0,X)`. -/
lemma left_limit {φ : ℝ → ℝ} {l : ℝ}
    (h : ∀ u : ℕ → ℝ, (∀ n, 0 < u n ∧ u n < X) → Tendsto u atTop (𝓝 X) →
      Tendsto (fun n => φ (u n)) atTop (𝓝 l)) :
    Tendsto φ (𝓝[<] X) (𝓝 l) := by
  apply tendsto_of_seq_tendsto
  intro u hu
  have hmem : ∀ᶠ n in atTop, u n ∈ Ioo 0 X := hu (Ioo_mem_nhdsLT X_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  apply (tendsto_add_atTop_iff_nat N).mp
  exact h (fun n => u (n+N)) (fun n => hN _ (Nat.le_add_left _ _))
    ((tendsto_add_atTop_iff_nat N).mpr (hu.mono_right nhdsWithin_le_nhds))

lemma c_tendsto {u : ℕ → ℝ} (hl : Tendsto u atTop (𝓝 X)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 cStar) := by
  rw [← c_X]
  exact tendsto_const_nhds.div (hl.const_mul 2) (mul_pos two_pos X_pos).ne'

end CriticalFK.P77
