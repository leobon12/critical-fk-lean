import CriticalFK.F03RealInverse

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- The two real endpoint equations determine differentiable endpoint functions. -/
lemma endpoints_differentiableAt {A B : ℝ → ℝ} {s c : ℝ}
    (hc : c ∈ Ioo cStar s)
    (hA : ∀ q ∈ Ioo cStar s, 0 < A q)
    (hAB : ∀ q ∈ Ioo cStar s, A q < B q)
    (hmean : ∀ q ∈ Ioo cStar s, moment (A q) (B q) 1 = q)
    (hnorm : ∀ q ∈ Ioo cStar s,
      q ^ 2 - A q * B q * moment (A q) (B q) (-1) ^ 2 = 8) :
    DifferentiableAt ℝ A c ∧ DifferentiableAt ℝ B c := by
  have hpositive (q : ℝ) (hq : q ∈ Ioo cStar s) : 0 < q :=
    (show 0 < cStar from sqrt_pos.mpr (by norm_num)).trans hq.1
  have hB (q : ℝ) (hq : q ∈ Ioo cStar s) : 0 < B q := (hA q hq).trans (hAB q hq)
  let u := fun q => A q / B q
  have hu (q : ℝ) (hq : q ∈ Ioo cStar s) : u q ∈ Ioo 0 1 :=
    ⟨div_pos (hA q hq) (hB q hq), (div_lt_one (hB q hq)).mpr (hAB q hq)⟩
  have he (q : ℝ) (hq : q ∈ Ioo cStar s) :
      realDelta (u q) = 1 - 8 / q ^ 2 :=
    (elliptic_equations (hA q hq) (hAB q hq) (hpositive q hq) (hmean q hq) (hnorm q hq)).2.symm
  have hd : DifferentiableAt ℝ (fun q : ℝ => 1 - 8 / q ^ 2) c := by
    exact (differentiableAt_const 1).sub
      ((differentiableAt_const 8).div (differentiableAt_id.pow 2) (pow_ne_zero 2 (hpositive c hc).ne'))
  have hud := realDelta_implicit_differentiable (isOpen_Ioo.mem_nhds hc) hu he hd
  have hj := (Jplus_differentiableAt (hu c hc).1).comp c hud
  have hp := (real_elliptic_positivity (hu c hc)).1
  have hv := (differentiableAt_id.div hj hp.ne').pow 2
  have hb : B =ᶠ[𝓝 c] (fun q => (q / Jplus (u q)) ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with q hqc
    have he := (elliptic_equations (hA q hqc) (hAB q hqc) (hpositive q hqc)
      (hmean q hqc) (hnorm q hqc)).1
    rw [← he, sq_sqrt (hB q hqc).le]
  have hbd : DifferentiableAt ℝ B c := hv.congr_of_eventuallyEq hb
  refine ⟨?_, hbd⟩
  apply (hud.mul hbd).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hc] with q hqc
  dsimp [u]
  exact (div_mul_cancel₀ (A q) (hB q hqc).ne').symm

end CriticalFK.F03
