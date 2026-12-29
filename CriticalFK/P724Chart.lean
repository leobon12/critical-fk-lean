import CriticalFK.P618Loop
import CriticalFK.P615Chart
import CriticalFK.P626Loops
import CriticalFK.P38RoundDisks
import MoT.S06P3B
import Mathlib.Analysis.Complex.Schwarz

/-! P724, part 9: the normalized chart of a Jordan cell strictly inside the unit disk, extended to the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open SupercriticalConformalCovariance
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3 MoT.S06P3

theorem disk_uW : S43.BoundedDisk uW := P38.roundWindow_boundedDisk one_pos

theorem connected_of_disk {V : Window} (hb : S43.BoundedDisk V) : IsConnected (points V) := by
  obtain ⟨g, hg⟩ := hb.1
  have hg' : IsUniformization g (onSphere uW) (onSphere V) := hg
  have hc := P38.conformal_localCoord hg'
  have h : IsConnected (V : Set ℂ) := by
    rw [← hc.2.image_eq]
    exact (Metric.isConnected_ball one_pos).image _ hc.1.continuousOn
  exact h

theorem cell_chart {V : Window} (hb : S43.BoundedDisk V) (hJ : P38.JordanTrace (P38.windowBoundary V))
    (h0 : (0 : ℂ) ∈ points V) (hc : closure (onSphere V) ⊆ onSphere uW) :
    ∃ (φ : ℂ → ℂ) (f : Sph ≃ₜ Sph) (R : ℝ), 0 < R ∧ R < 1 ∧ IsUniformization f (onSphere uW) (onSphere V) ∧
      f pole = pole ∧ φ 0 = 0 ∧ Conf φ uW uW ∧ (∀ z, f (pt z) = pt (φ z)) ∧ ∀ z ∈ points uW, ‖φ z‖ ≤ R * ‖z‖ := by
  obtain ⟨η, hη, he⟩ := hJ
  set L : Loop := loopOf η with hL
  have hs : L.IsSimple := ⟨η, rfl, hη⟩
  have ht : L.trace = frontier (onSphere V) := (trace_loopOf η).trans he
  have hp : pole ∉ L.trace := P618.infty_notMem hb.2 ht
  have hin := P618.loopInterior_eq hs hb.2 (connected_of_disk hb) ht
  have hJ' := P39.planeTrace_jordan hs hp
  have hV : InteractingSLE.WangWu.jordanIn (P39.planeTrace L) = points V := by
    rw [← P615.flat_interior hs hp, hin]
    exact preimage_image_eq _ OnePoint.coe_injective
  obtain ⟨g, cg, ig, dg, g0, bg, -, -⟩ := P482.normalized_map hJ' (by rw [hV]; exact h0)
  obtain ⟨H, hH⟩ := Lib.N30_1DiskEmbedding.exists_homeo_extending_disk cg ig
    (by rw [bg]; exact InteractingSLE.WangWu.isOpen_jordanIn hJ')
  have hHb : EqOn H g (ball 0 1) := hH.mono ball_subset_closedBall
  have dH : DifferentiableOn ℂ H (ball 0 1) := dg.congr hHb
  have iH : H '' ball 0 1 = points V := by rw [hHb.image_eq, bg, hV]
  have iV : H '' ball 0 1 = (V : Set ℂ) := iH
  have H0 : H 0 = 0 := by rw [hHb (mem_ball_self one_pos), g0]
  have hconf : IsConformalBijection (H : ℂ → ℂ) uW V :=
    ⟨dH, fun z hz => iV.subset (mem_image_of_mem H hz), H.injective.injOn, fun w hw => iV.superset hw⟩
  have hun := P38.sphereUniformization_of_plane (P38.isRegion_roundWindow one_pos) hconf
  have hf : (fun x : Sph => atInfinity (H : ℂ → ℂ) x) = H.onePointCongr := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  have hK : closure (points V) ⊆ ball 0 1 := by
    intro z hz
    have h1 : pt z ∈ closure (onSphere V) :=
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt hz)
    obtain ⟨u, hu, e⟩ := hc h1
    exact OnePoint.coe_injective e ▸ hu
  have hcK : IsCompact (closure (points V)) := hb.2.isCompact_closure
  obtain ⟨w, hw, hm⟩ := hcK.exists_isMaxOn ⟨0, subset_closure h0⟩ continuous_norm.continuousOn
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hK hw)
  refine ⟨H, H.onePointCongr, max ‖w‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hw1 (by norm_num), ?_, rfl, H0,
    ⟨dH, H.injective.injOn, fun z hz => hK (subset_closure (iH ▸ mem_image_of_mem H hz))⟩, fun _ => rfl, fun z hz => ?_⟩
  · rw [← hf]; exact hun
  · have hmaps : MapsTo H (ball 0 1) (closedBall (H 0) (max ‖w‖ (1 / 2))) := fun u hu => by
      rw [H0, mem_closedBall_zero_iff]
      exact (hm (subset_closure (iH ▸ mem_image_of_mem H hu))).trans (le_max_left _ _)
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball dH hmaps hz
    rwa [H0, dist_zero_right, dist_zero_right, div_one] at this

end CriticalFK.P724
