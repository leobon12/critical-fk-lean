import CriticalFK.F03RealElliptic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma Jplus_differentiableAt {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Jplus x := by
  have h := (complexJplus_hasDerivAt (Or.inl hx)).real_of_complex
  apply (h.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [complexJplus_ofReal hy.le, Complex.ofReal_re]

lemma Jminus_differentiableAt {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Jminus x := by
  have h := (complexJminus_hasDerivAt (Or.inl hx)).real_of_complex
  apply (h.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [complexJminus_ofReal hy.le, Complex.ofReal_re]

lemma realDelta_strictMono : StrictMonoOn realDelta (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (realDelta_hasDerivAt hx).continuousAt.continuousWithinAt
  · simpa only [interior_Ioo] using fun x hx => realDelta_deriv_pos hx

lemma realDelta_hasStrictDerivAt {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasStrictDerivAt realDelta (deriv realDelta x) x := by
  have hz : (x : ℂ) ∈ Complex.slitPlane := Or.inl hx.1
  have hp : complexJplus (x : ℂ) ≠ 0 := by
    rw [complexJplus_ofReal hx.1.le]
    exact Complex.ofReal_ne_zero.mpr (real_elliptic_positivity hx).1.ne'
  have ha : AnalyticAt ℂ deltaOfSigma (x : ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz,
      (complexJplus_hasDerivAt hz).continuousAt.eventually_ne hp] with z hz hp
    exact (deltaOfSigma_hasDerivAt hz hp).differentiableAt
  have hd := ha.hasStrictDerivAt.real_of_complex
  have he : realDelta =ᶠ[𝓝 x] (fun y : ℝ => (deltaOfSigma (y : ℂ)).re) := by
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    rw [deltaOfSigma_ofReal hy.le, Complex.ofReal_re]
  have hr := hd.congr_of_eventuallyEq he.symm
  simpa only [hr.hasDerivAt.deriv] using hr

/-- A family selected only by the parameter equation is differentiable, by uniqueness. -/
lemma realDelta_implicit_differentiable {u v : ℝ → ℝ} {c : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 c) (hu : ∀ q ∈ U, u q ∈ Ioo 0 1)
    (he : ∀ q ∈ U, realDelta (u q) = v q) (hv : DifferentiableAt ℝ v c) :
    DifferentiableAt ℝ u c := by
  have hc : c ∈ U := mem_of_mem_nhds hU
  have hx := hu c hc
  let hd := realDelta_hasStrictDerivAt hx
  have hn : deriv realDelta (u c) ≠ 0 := (realDelta_deriv_pos hx).ne'
  let g := hd.localInverse realDelta (deriv realDelta (u c)) (u c) hn
  have hg : HasDerivAt g (deriv realDelta (u c))⁻¹ (v c) := by
    rw [← he c hc]
    exact (hd.to_localInverse hn).hasDerivAt
  have hgx : g (v c) = u c := by
    rw [← he c hc]
    have hh : (fun y => g (realDelta y)) =ᶠ[𝓝 (u c)] (fun y => y) :=
      hd.eventually_left_inverse hn
    exact hh.eq_of_nhds
  have hgc := hg.comp c hv.hasDerivAt
  have hin : ∀ᶠ q in 𝓝 c, g (v q) ∈ Ioo 0 1 := by
    apply hgc.continuousAt.eventually
    change ∀ᶠ y in 𝓝 (g (v c)), y ∈ Ioo 0 1
    rw [hgx]
    exact isOpen_Ioo.mem_nhds hx
  have hright : ∀ᶠ q in 𝓝 c, realDelta (g (v q)) = v q := by
    have hi : ∀ᶠ y in 𝓝 (v c), realDelta (g y) = y := by
      rw [← he c hc]
      exact hd.eventually_right_inverse hn
    exact hv.continuousAt.tendsto.eventually hi
  apply (hgc.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [hU, hin, hright] with q hq hgin hgr
  exact realDelta_strictMono.injOn (hu q hq) hgin ((he q hq).trans hgr.symm)

end CriticalFK.F03
