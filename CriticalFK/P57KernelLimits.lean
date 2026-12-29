import CriticalFK.P57BrownianBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma phi_tendsto (hJ : S31.B3_JointLimit) {n : ℝ} (hn : 1 ≤ n) (b β : ℝ) :
    Tendsto (fun p : ℝ × ℝ => phi b n p.1 p.2 β) criticalFilter (𝓝 (phiInf b n β)) := by
  have hd : Tendsto (fun p : ℝ × ℝ => p.1) criticalFilter (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have he : Tendsto (fun p : ℝ × ℝ => Real.exp ((2 - p.1) * β - (2 - p.1) ^ 2 * n / 2))
      criticalFilter (𝓝 (Real.exp (2 * β - 2 * n))) := by
    have hp := (((tendsto_const_nhds (x := (2 : ℝ))).sub hd).mul_const β).sub
      ((((tendsto_const_nhds (x := (2 : ℝ))).sub hd).pow 2).mul_const n |>.div_const 2)
    convert Real.continuous_exp.tendsto _ |>.comp hp using 1 <;> norm_num
    congr 1
    ring
  have hq := (hJ n hn).2 (b + 2 * n - β) |>.2.2
  exact he.mul hq

lemma sh_constant : Real.sqrt (2 / Real.pi) / 2 = 1 / Real.sqrt (2 * Real.pi) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hm : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    have he : 2 / Real.pi * (2 * Real.pi) = (4 : ℝ) := by
      field_simp
      <;> ring
    rw [he]
    norm_num
  apply (div_eq_div_iff (by norm_num) hs.ne').2
  simpa using hm

lemma phiSH_tendsto (hS : S31.B4_SHLimit) {n : ℝ} (hn : 1 ≤ n) (b β : ℝ) :
    Tendsto (fun T => phiSH b n T β) atTop
      (𝓝 (phiInf b n β / Real.sqrt (2 * Real.pi))) := by
  have h := (hS n hn (b + 2 * n - β)).const_mul (Real.exp (2 * β - 2 * n))
  convert h using 1
  · funext T
    simp only [phiSH]
    ring
  · unfold phiInf
    rw [show Real.sqrt (2 / Real.pi) * brownQInf n (b + 2 * n - β) / 2 =
      (Real.sqrt (2 / Real.pi) / 2) * brownQInf n (b + 2 * n - β) by ring, sh_constant]
    congr 1
    ring

lemma critical_eventually (a : ℝ) :
    ∀ᶠ p : ℝ × ℝ in criticalFilter, p.1 ∈ Icc (0 : ℝ) 1 ∧ a ≤ p.2 :=
  eventually_mem_nhdsWithin.prod_mk (eventually_ge_atTop a)

lemma integral_product_tendsto {Ω I J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter I} {m : Filter J}
    [l.IsCountablyGenerated] [m.IsCountablyGenerated]
    {f : I → Ω → ℝ} {g : J → Ω → ℝ} {f₀ g₀ : Ω → ℝ} {A B : ℝ}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) P ∧ ∀ ω, |f i ω| ≤ A)
    (hg : ∀ᶠ j in m, AEStronglyMeasurable (g j) P ∧ ∀ ω, |g j ω| ≤ B)
    (hfl : ∀ ω, Tendsto (fun i => f i ω) l (𝓝 (f₀ ω)))
    (hgl : ∀ ω, Tendsto (fun j => g j ω) m (𝓝 (g₀ ω))) :
    Tendsto (fun p : I × J => ∫ ω, f p.1 ω * g p.2 ω ∂P) (l ×ˢ m)
      (𝓝 (∫ ω, f₀ ω * g₀ ω ∂P)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A * B)
  · filter_upwards [hf.prod_mk hg] with p hp
    exact hp.1.1.mul hp.2.1
  · filter_upwards [hf.prod_mk hg] with p hp
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hp.1.2 ω) (hp.2.2 ω) (abs_nonneg _) ((abs_nonneg _).trans (hp.1.2 ω))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun ω =>
      ((hfl ω).comp tendsto_fst).mul ((hgl ω).comp tendsto_snd)

end CriticalFK.P57
