import CriticalFK.P57BoundaryBrownianBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

lemma phi_tendsto (hJ : S31.B3_JointLimit) {n : ℝ} (hn : 1 ≤ n) (b β : ℝ) :
    Tendsto (fun p : ℝ × ℝ => phi b n p.1 p.2 β) criticalFilter (𝓝 (phiInf b n β)) := by
  have hd : Tendsto (fun p : ℝ × ℝ => p.1) criticalFilter (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have he : Tendsto (fun p : ℝ × ℝ => Real.exp ((criticalExponent - p.1) * β - (criticalExponent - p.1) ^ 2 * n / 2))
      criticalFilter (𝓝 (Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2))) := by
    have hp := (((tendsto_const_nhds (x := criticalExponent)).sub hd).mul_const β).sub
      ((((tendsto_const_nhds (x := criticalExponent)).sub hd).pow 2).mul_const n |>.div_const 2)
    convert Real.continuous_exp.tendsto _ |>.comp hp using 1 <;>
      simp only [sub_zero, Function.comp_def]
  have hq := (hJ n hn).2 (b + criticalExponent * n - β) |>.2.2
  have hf : criticalFilter ≤ S31.criticalFilter :=
    Filter.prod_mono (nhdsWithin_mono _ gapRange_subset) le_rfl
  exact he.mul (hq.mono_left hf)

lemma phiSH_tendsto (hS : S31.B4_SHLimit) {n : ℝ} (hn : 1 ≤ n) (b β : ℝ) :
    Tendsto (fun T => phiSH b n T β) atTop
      (𝓝 (phiInf b n β / Real.sqrt (2 * Real.pi))) := by
  have h := (hS n hn (b + criticalExponent * n - β)).const_mul (Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2))
  convert h using 1
  · funext T
    simp only [phiSH, S32.Kernel.phiSH]
    ring
  · unfold phiInf S32.Kernel.phiInf
    rw [show Real.sqrt (2 / Real.pi) * brownQInf n (b + criticalExponent * n - β) / 2 =
      (Real.sqrt (2 / Real.pi) / 2) * brownQInf n (b + criticalExponent * n - β) by ring, sh_constant]
    congr 1
    ring

lemma critical_eventually (a : ℝ) :
    ∀ᶠ p : ℝ × ℝ in criticalFilter, p.1 ∈ Icc (0 : ℝ) gapMax ∧ a ≤ p.2 :=
  eventually_mem_nhdsWithin.prod_mk (eventually_ge_atTop a)

end CriticalFK.P57.Boundary
