import CriticalFK.S04Statements4
import CriticalFK.P90Strip

/-! P98: the maps between the strip, the line and the closed disk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (compactify stripBoundary)

theorem cayley_den {w : ℂ} (h : 0 ≤ w.im) : w + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e
  simp at this
  linarith

theorem measurable_cayley : Measurable S04.cayley := by unfold S04.cayley; fun_prop

theorem measurable_compactify : Measurable compactify := measurable_cayley.comp Complex.measurable_exp

theorem cayley_cont : ContinuousOn S04.cayley {w | 0 ≤ w.im} := by
  unfold S04.cayley
  exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const) fun w hw => cayley_den hw

theorem cayley_inj {v w : ℂ} (hv : 0 ≤ v.im) (hw : 0 ≤ w.im) (h : S04.cayley v = S04.cayley w) : v = w := by
  unfold S04.cayley at h
  rw [div_eq_div_iff (cayley_den hv) (cayley_den hw)] at h
  have h1 : 2 * Complex.I * (v - w) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))

theorem exp_im_pos {z : ℂ} (hz : z ∈ points quantumStrip) : 0 < (Complex.exp z).im := S06O2.conf_exp.maps hz

theorem compactify_cont : ContinuousOn compactify (points quantumStrip) :=
  cayley_cont.comp Complex.continuous_exp.continuousOn fun _ hz => (exp_im_pos hz).le

theorem compactify_inj : InjOn compactify (points quantumStrip) := fun _ hz _ hw h =>
  S06O2.conf_exp.inj hz hw (cayley_inj (exp_im_pos hz).le (exp_im_pos hw).le h)

theorem compactify_circle {z : ℂ} (hz : z ∈ points quantumStrip) : compactify z ∉ S04.boundaryCircle := by
  intro h
  have h1 : ‖S04.cayley (Complex.exp z)‖ = 1 := h
  have h2 := exp_im_pos hz
  unfold S04.cayley at h1
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (cayley_den h2.le))] at h1
  have h3 := congrArg (· ^ 2) h1
  simp only [Complex.sq_norm, Complex.normSq_apply] at h3
  simp only [Complex.sub_re, Complex.I_re, Complex.sub_im, Complex.I_im, Complex.add_re, Complex.add_im] at h3
  nlinarith

theorem boundary_exp {x : ℝ} (hx : x ≠ 0) : Complex.exp (stripBoundary x) = x := by
  have h1 : 0 < |x| := abs_pos.2 hx
  unfold stripBoundary
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h1]
  split_ifs with h
  · rw [Complex.exp_pi_mul_I, abs_of_neg h]; push_cast; ring
  · rw [Complex.exp_zero, mul_one, abs_of_nonneg (not_lt.1 h)]

theorem compactify_boundary {x : ℝ} (hx : x ≠ 0) : compactify (stripBoundary x) = S04.cayley x := by
  rw [compactify, boundary_exp hx]

theorem boundary_cont : ContinuousOn (fun x : ℝ => compactify (stripBoundary x)) {0}ᶜ := by
  have h : ContinuousOn (fun x : ℝ => S04.cayley x) {0}ᶜ :=
    cayley_cont.comp Complex.continuous_ofReal.continuousOn fun x _ => by simp
  exact h.congr fun x hx => compactify_boundary hx

theorem boundary_inj : InjOn (fun x : ℝ => compactify (stripBoundary x)) {0}ᶜ := fun x hx y hy h => by
  simp only [compactify_boundary hx, compactify_boundary hy] at h
  exact_mod_cast cayley_inj (by simp) (by simp) h

theorem boundary_ends {x : ℝ} (hx : x ≠ 0) : compactify (stripBoundary x) ∉ ({-1, 1} : Set ℂ) := by
  rw [compactify_boundary hx]
  have hd := cayley_den (w := (x : ℂ)) (by simp)
  rintro (h | h)
  · unfold S04.cayley at h
    rw [div_eq_iff hd] at h
    have : (2 : ℂ) * x = 0 := by linear_combination h
    exact hx (by exact_mod_cast (mul_eq_zero.1 this).resolve_left two_ne_zero)
  · have h : S04.cayley x = 1 := h
    unfold S04.cayley at h
    rw [div_eq_iff hd] at h
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero this

theorem boundary_re (x : ℝ) : (stripBoundary x).re = Real.log ‖x‖ := by
  unfold stripBoundary
  split_ifs <;> simp [Real.norm_eq_abs]

theorem boundary_im (x : ℝ) : 0 ≤ (stripBoundary x).im ∧ (stripBoundary x).im ≤ Real.pi := by
  unfold stripBoundary
  split_ifs <;> simp [Real.pi_pos.le]

/-- The boundary points outside a slab. -/
theorem boundary_slab (K : ℝ) : stripBoundary ⁻¹' (S04.slab (-K) K)ᶜ = {x : ℝ | K < |Real.log ‖x‖|} := by
  ext x
  have h := boundary_im x
  simp only [mem_preimage, mem_compl_iff, S04.slab, mem_ofPred_eq, boundary_re, h.1, h.2, and_true]
  rw [← abs_le, not_le]

/-- The points of the strip outside a slab. -/
theorem slab_compl (K : ℝ) : (S04.slab (-K) K)ᶜ ∩ points quantumStrip ⊆ {z : ℂ | K < |z.re|} := by
  rintro z ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := S06O2.mem_strip.1 h2
  exact not_le.1 fun h => h1 ⟨(abs_le.1 h).1, (abs_le.1 h).2, h3.le, h4.le⟩

end CriticalFK.P98
