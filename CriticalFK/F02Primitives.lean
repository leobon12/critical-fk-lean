import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.MeanValue

/-! Primitives on a union of two convex open sets with a common point.
The constants of integration are matched before the primitives are glued.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace CriticalFK.F02

theorem exists_primitive_convex_union {U V : Set ℂ} {p : ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (cU : Convex ℝ U) (cV : Convex ℝ V)
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hf : DifferentiableOn ℂ f (U ∪ V)) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U ∪ V, HasDerivAt F (f z) z := by
  classical
  obtain ⟨G, hG⟩ := cU.exists_forall_hasDerivWithinAt (hf.mono subset_union_left)
  obtain ⟨H, hH⟩ := cV.exists_forall_hasDerivWithinAt (hf.mono subset_union_right)
  have dG : ∀ z ∈ U, HasDerivAt G (f z) z :=
    fun z hz => (hG z hz).hasDerivAt (hU.mem_nhds hz)
  let K : ℂ → ℂ := fun z => H z + (G p - H p)
  have dK : ∀ z ∈ V, HasDerivAt K (f z) z := fun z hz =>
    ((hH z hz).hasDerivAt (hV.mem_nhds hz)).add_const _
  have hGK : EqOn G K (U ∩ V) := by
    apply (hU.inter hV).eqOn_of_deriv_eq (cU.inter cV).isPreconnected
      (fun z hz => (dG z hz.1).differentiableAt.differentiableWithinAt)
      (fun z hz => (dK z hz.2).differentiableAt.differentiableWithinAt)
    · intro z hz
      rw [(dG z hz.1).deriv, (dK z hz.2).deriv]
    · exact ⟨hpU, hpV⟩
    · simp [K]
  let F : ℂ → ℂ := fun z => if z ∈ U then G z else K z
  refine ⟨F, fun z hz => ?_⟩
  rcases hz with hz | hz
  · apply (dG z hz).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [F, hw]
  · apply (dK z hz).congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hz] with w hw
    dsimp [F]
    split_ifs with hu
    · exact hGK ⟨hu, hw⟩
    · rfl

end CriticalFK.F02
