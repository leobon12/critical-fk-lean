import MoT.S03F3

noncomputable section
open MeasureTheory ProbabilityTheory IGBlueprint Set Filter
open scoped Real ENNReal Topology

namespace CriticalFK.P07.Sine
open MoT MoT.S03F1 MoT.S03F3

/-- The odd angular kernel, before restricting to the upper half-plane and
passing to logarithmic coordinates. -/
def kernel (z w : ℂ) : ℝ :=
  lser (Real.exp (-|Real.log ‖z‖ - Real.log ‖w‖|)) (z.arg - w.arg) -
    lser (Real.exp (-|Real.log ‖z‖ - Real.log ‖w‖|)) (z.arg + w.arg)

theorem measurable_kernel : Measurable (fun p : ℂ × ℂ => kernel p.1 p.2) := by
  unfold kernel lser
  fun_prop

/-- Use sine modes on the entire circle, where their mean is zero. Restriction
to the upper half-plane then gives the Dirichlet, rather than Neumann, system. -/
theorem sineSystem : Sys (fun n : ℕ => (n, false)) 2 ⊤ kernel where
  inj := fun _ _ h => (Prod.mk.inj h).1
  pos := by norm_num
  meas := measurable_kernel
  ser z _ w _ hz hw hzw := by
    have hl : Real.log ‖z‖ ≠ Real.log ‖w‖ := fun h =>
      hzw (Real.log_injOn_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw) h)
    simpa only [kernel, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using
      sin_ser hl 2 z.arg w.arg
  arc := by
    obtain ⟨A, κ, hm, hA, hv, hκ, hpt, horth, hmean⟩ := sys_plane.arc
    refine ⟨A, κ, hm, hA, hv, hκ, hpt, ?_, fun i => hmean (i, false)⟩
    intro i j
    by_cases hij : i = j
    · simpa [hij] using horth (i, false) (j, false)
    · simpa [hij] using horth (i, false) (j, false)
  cut := sys_plane.cut

def synthesis : (ℕ → C(ℝ, ℝ)) → PlaneField :=
  Classical.choose sineSystem.exists_syn

theorem measurable_synthesis : Measurable synthesis :=
  (Classical.choose_spec sineSystem.exists_syn).1

theorem synthesis_spec :
    ∀ᵐ a ∂mlaw (fun n : ℕ => (n, false)) 2,
      Fine (fun n : ℕ => n) a ∧ Tame (fun n : ℕ => n) a ∧
        ∀ φ : PlaneTest, HasSum (fun n : ℕ =>
          ∫ z, a n (Real.log ‖z‖) * Real.sin (((n : ℝ) + 1) * z.arg) * φ z)
          (synthesis a φ) := by
  have h := (Classical.choose_spec sineSystem.exists_syn).2
  simpa only [synthesis, cf, ang, Bool.false_eq_true, ite_false, mul_assoc] using h

theorem synthesis_gaussian :
    IsGauss ⊤ kernel (mlaw (fun n : ℕ => (n, false)) 2) synthesis := by
  apply sineSystem.gauss_syn measurable_synthesis
  exact (Classical.choose_spec sineSystem.exists_syn).2.mono fun _ h => h.2.2

/-- Off the equal-radius null set this is the usual half-plane Green kernel. -/
theorem kernel_eq_greenH {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hn : ‖z‖ ≠ ‖w‖) : kernel z w = QuantumZipper.greenH z w := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have ha : (star w).arg = -w.arg := by
    have h := Complex.arg_conj w
    rw [ite_eq_right] at h
    · exact h
    · intro h'
      rw [Complex.arg_eq_pi_iff] at h'
      exact hw.ne' h'.2
  have h1 := latC_lser hz0 hw0 hn
  have h2 := latC_lser hz0 (star_ne_zero.mpr hw0) (by simpa using hn)
  simp only [norm_star, ha, sub_neg_eq_add] at h2
  unfold kernel
  rw [← h1, ← h2]
  unfold latC QuantumZipper.greenH
  rw [norm_star]
  change -Real.log ‖z - w‖ + Real.log (max ‖z‖ ‖w‖) -
    (-Real.log ‖z - star w‖ + Real.log (max ‖z‖ ‖w‖)) =
      Real.log ‖z - star w‖ - Real.log ‖z - w‖
  ring

end CriticalFK.P07.Sine
