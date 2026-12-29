import CriticalFK.P460Rim
import CriticalFK.S44StatementsMap
import MoT.S25FL11B

/-! P460: `S44.Q13_loops` from `S43.U6_1a`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr S10

/-- The image of a chart of the tree in the disk is a Jordan domain. -/
theorem jordan_image {f : SphereMap} (hf : Gd f) {U : Window} (hU : points U = dsk '' V f) : IsJordanWindow U := by
  have hsub : points U ⊆ points dWin := by
    rw [hU]; rintro _ ⟨z, hz, rfl⟩; exact dsk_mem (hf.V_sub hz)
  have hcoe : ∀ z ∈ H, dS (f (pt z)) = dsk (localCoord f z) := fun z hz => by
    rw [(hf.coe hz).2, dS_pt (hf.coe hz).1]
  have hinj : InjOn (fun z => pt (dS (f z))) (closure half) := fun x hx y hy e =>
    hf.inj hx hy (dS_inj (hf.maps_cl hx) (hf.maps_cl hy) (OnePoint.coe_injective e))
  have hcont : ContinuousOn (fun z => pt (dS (f z))) (closure half) :=
    OnePoint.continuous_coe.comp_continuousOn (dS_cont.comp hf.cont hf.maps_cl)
  have hdH : ContinuousOn dsk H := hdsk.1.continuousOn
  have hreg : IsRegion (points U) := by
    refine ⟨U.isOpen, ?_, ?_⟩
    · rw [hU]
      exact ⟨_, _, ⟨Complex.I, show 0 < Complex.I.im by simp, rfl⟩, rfl⟩
    · rw [hU]; exact (V_conn hf).image _ (hdH.mono hf.V_sub)
  have him : (fun z => pt (dS (f z))) '' half = onSphere U := by
    show _ '' (pt '' H) = pt '' points U
    rw [hU, V, image_image, image_image, image_image]
    exact image_congr fun z hz => congrArg pt (hcoe z hz)
  refine ⟨MoT.S25FL11.jordan_of_chart (f := fun z => pt (dS (f z)))
    ⟨⟨Lib.N9_3.isRegion_half, Lib.N2_3.isRegion_pt_image hreg, ⟨?_, hinj.mono subset_closure, him.ge⟩,
      hcont.mono subset_closure, fun z hz _ => ?_⟩, hcont⟩ hinj, ?_⟩
  · exact him ▸ mapsTo_image _ _
  · have hz' : z ∈ H := by
      obtain ⟨w, hw, e⟩ := hz; exact OnePoint.coe_injective e ▸ hw
    have h1 : DifferentiableAt ℂ (fun z => dsk (localCoord f z)) z :=
      (hdsk.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hf.coe hz').1)).comp z
        (hf.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz'))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with w hw
    exact hcoe w hw
  · refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
    exact mem_ball_zero_iff.2 (P88.mem_disk.1 (hsub hz))

theorem ae_jordan (hT : P201.TV) : ∀ᵐ h ∂zeroLaw, ∀ n, CellIndex dWin (S44.loopLayer h) n →
    IsJordanWindow (cell dWin (S44.loopLayer h) n) :=
  to_field hT (A := fun _ => True) (ae_of_all _ fun _ => trivial) fun ω h hm _ n hn => by
    obtain ⟨ν, -, e, -⟩ := cell_node hm hn
    exact jordan_image (tt_ok.gd ν ω) e

/-- **`S44.Q13_loops`** from the two-valued sets. -/
theorem Q13_loops_of (h : CriticalFK.S43.U6_1a) : CriticalFK.S44.Q13_loops := by
  have hT : P201.TV := ⟨h.1, h.2.1⟩
  refine ⟨layer_meas hT, ?_⟩
  filter_upwards [ae_valid hT, ae_jordan hT, ae_inside h, ae_loops h] with g h1 h2 h3 h4
  exact ⟨h1.1, fun n hn => ⟨h1.2 n hn, h2 n hn, h3 n hn⟩, h4.1, h4.2⟩

end CriticalFK.P460
