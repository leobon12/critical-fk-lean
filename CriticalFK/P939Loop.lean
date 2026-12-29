import CriticalFK.P209Sides
import CriticalFK.P482Outer
import CriticalFK.S49DefsCut

/-! P939, 6: a map close to the identity moves simple loops little; loops near 0 are small. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint
namespace CriticalFK.P939
open ST3 (LoopCollection Loop Occurrence occurrenceLoop dLoop loopOf)

theorem dLoop_near {A B : Loop} {P : ℂ → ℂ} {D : Set ℂ} {ε : ℝ} (hA : A.IsSimple) (hB : B.IsSimple) (hs : A.trace ⊆ pt '' D)
    (hc : ContinuousOn P D) (hi : InjOn P D) (he : B.trace = atInfinity P '' A.trace) (hP : ∀ u ∈ D, ‖P u - u‖ ≤ ε) (h0 : 0 ≤ ε) :
    dLoop A B ≤ 4 * ε := by
  obtain ⟨η, rfl, hη⟩ := hA
  rw [ST3.trace_loopOf] at hs he
  have hv : ∀ t, ∃ u ∈ D, η t = pt u := fun t => by
    obtain ⟨u, hu, h⟩ := hs (mem_range_self t); exact ⟨u, hu, h.symm⟩
  choose u hu hηu using hv
  have huc : Continuous u := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact η.continuous.congr hηu
  have hPu : Continuous fun t => P (u t) := hc.comp_continuous huc hu
  let ζ : ST3.ParametrizedLoop := ⟨fun t => pt (P (u t)), OnePoint.continuous_coe.comp hPu⟩
  have hζ : Function.Injective ζ := fun s t h => by
    have h1 : P (u s) = P (u t) := OnePoint.coe_injective h
    exact hη (by rw [hηu, hηu, hi (hu s) (hu t) h1])
  have hr : (loopOf ζ).trace = B.trace := by
    rw [ST3.trace_loopOf, he, ← range_comp]
    exact congrArg range (funext fun t => by show pt (P (u t)) = atInfinity P (η t); rw [hηu]; rfl)
  rw [← P209.loop_eq_of_trace_eq ⟨ζ, rfl, hζ⟩ hB hr, ST3.dLoop_loopOf]
  refine (P12.frechet_le_dist η ζ).trans ((ContinuousMap.dist_le (by linarith)).2 fun t => ?_)
  rw [hηu t]
  refine (P482.dist_coe_le (u t) (P (u t))).trans ?_
  rw [dist_comm, dist_eq_norm]
  linarith [hP _ (hu t)]

theorem diameter_small {A : Loop} {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ z ∈ A.trace, ∃ u : ℂ, z = pt u ∧ ‖u‖ ≤ δ) : A.diameter ≤ 8 * δ := by
  refine diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
  obtain ⟨u, rfl, hu⟩ := h x hx
  obtain ⟨v, rfl, hv⟩ := h y hy
  refine (P482.dist_coe_le u v).trans ?_
  rw [dist_eq_norm]
  linarith [norm_sub_le u v]

end CriticalFK.P939
