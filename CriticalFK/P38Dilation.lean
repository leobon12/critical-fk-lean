import CriticalFK.P38NearIdentity
import MoT.Pf.S19_N5c

/-! A dilation approaching one moves every loop collection by a uniformly
vanishing matching distance, hence preserves any weak limit of their laws. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P38
open ST3

def dilationSphere (a : ℝ) (ha : 0 < a) : Sphere ≃ₜ Sphere :=
  affineSphere (a : ℂ) 0 (Complex.ofReal_ne_zero.2 ha.ne')

@[simp] theorem dilationSphere_some (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dilationSphere a ha (OnePoint.some z) = OnePoint.some ((a : ℂ) * z) := by
  simp [dilationSphere]

@[simp] theorem dilationSphere_infty (a : ℝ) (ha : 0 < a) :
    dilationSphere a ha OnePoint.infty = OnePoint.infty := rfl

theorem dilationSphere_dist_le (a : ℝ) (ha : 0 < a) (x : Sphere) :
    dist x (dilationSphere a ha x) ≤ 2 * Real.arcsin |1 - a| := by
  have he : (fun x : Sph => atInfinity (mulChart (Real.exp 0 : ℂ)) x) = id := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => simp [atInfinity, mulChart]
  have he' : (fun x : Sph => atInfinity (mulChart (a : ℂ)) x) =
      dilationSphere a ha := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => simp [atInfinity, mulChart]
  change sdist x (dilationSphere a ha x) ≤ _
  simpa only [he, he', id_eq, sub_zero, Real.exp_log ha] using
    MoT.Pf.S19_N5c.sdist_dil_le 0 (Real.log a) x

theorem dilation_error_nonneg (a : ℝ) : 0 ≤ 2 * Real.arcsin |1 - a| :=
  mul_nonneg (by norm_num) (Real.arcsin_nonneg.2 (abs_nonneg _))

theorem dilation_error_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => 2 * Real.arcsin |1 - a n|) atTop (𝓝 0) := by
  have hc : Continuous (fun r : ℝ => 2 * Real.arcsin |1 - r|) := by fun_prop
  simpa only [Function.comp_def, sub_self, abs_zero, Real.arcsin_zero, mul_zero] using
    hc.continuousAt.tendsto.comp ha

theorem collection_law_tendsto_dilation
    {μ : ℕ → ProbabilityMeasure LoopCollection} {ν : ProbabilityMeasure LoopCollection}
    (hμ : Tendsto μ atTop (𝓝 ν)) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => (μ n).map (mapCollection (dilationSphere (a n) (ha n))))
      atTop (𝓝 ν) :=
  collection_law_tendsto_of_uniform_coordinates hμ _ _
    (fun n => dilation_error_nonneg (a n))
    (fun n => dilationSphere_dist_le (a n) (ha n)) (dilation_error_tendsto ht)

#print axioms dilationSphere_dist_le
#print axioms collection_law_tendsto_dilation

end CriticalFK.P38
