import CriticalFK.P1169Defs
import CriticalFK.P205Mean
import CriticalFK.P206SleeveLocal

/-! P1169: the deterministic step from centered sleeves to a constant trace.
The mean may be wrong near one point of the boundary, on smaller and smaller
neighbourhoods, as long as the bound does not change. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1169
open S10 P205

theorem sleeve_coe {f : SphereMap} {V : Region} (hf : Extended f disc V) (U : Window)
    (hVU : frontier V ⊆ onSphere U) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, ⇑(transportedSleeve U f θ n ψ) = ⇑(transportedSleeve ⊤ f θ n ψ) := by
  filter_upwards [P1085.transportedSleeve_restrict hf U hVU θ hψ] with n hn
  rw [← hn]
  exact (Lib.N2_3.coe_asTest _ fun _ _ => mem_univ _).symm

/-- A trace does not depend on the window in which the field is read. -/
theorem trace_restrict {f : SphereMap} {V : Region} (hf : Extended f disc V) {U U' : Window}
    (hU : U ≤ U') (hVU : frontier V ⊆ onSphere U) {h : Fld U'} {c : ℝ}
    (hc : AngularTrace h f c) : AngularTrace (restrictField U h) f c := by
  intro θ ψ hψ
  refine (hc θ ψ hψ).congr' ?_
  filter_upwards [sleeve_coe hf U hVU θ hψ,
    sleeve_coe hf U' (hVU.trans (image_mono hU)) θ hψ] with n h1 h2
  rw [Lib.N2_3R.restrictField_apply hU]
  congr 1
  ext z
  rw [Lib.N2_3.coe_asTest _ ((transportedSleeve U f θ n ψ).tsupport_subset.trans hU), h1, h2]

theorem circle_frontier {f : SphereMap} {V : Region} (hf : Extended f disc V) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : f (pt ζ) ∈ frontier V := by
  have hcl : pt ζ ∈ closure disc := image_closure_subset_closure_image OnePoint.continuous_coe
    ⟨ζ, by rw [Lib.N74_1Full.closure_D]; exact mem_closedBall_zero_iff.2 hζ.le, rfl⟩
  refine ⟨?_, fun h => disc_out hf hζ (interior_subset h)⟩
  rw [← image_disc hf]
  exact hf.2.image_closure ⟨_, hcl, rfl⟩

/-- The chart in plane coordinates is continuous up to the circle where it is finite. -/
theorem local_tendsto {f : SphereMap} {V : Region} (hf : Extended f disc V) {ζ y : ℂ}
    (hζ : ‖ζ‖ ≤ 1) (hy : f (pt ζ) = pt y) :
    Tendsto (localCoord f) (𝓝[closedBall 0 1] ζ) (𝓝 y) := by
  have h1 := (chart_cont hf) ζ (mem_closedBall_zero_iff.2 hζ)
  have h2 : ContinuousAt value (f (pt ζ)) := by
    rw [hy]
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := value) (x := y)).1 ?_
    exact continuousAt_id (x := y)
  have h3 : value (f (pt ζ)) = y := by rw [hy]; rfl
  have h4 := h2.tendsto.comp h1
  rwa [h3] at h4

end CriticalFK.P1169
