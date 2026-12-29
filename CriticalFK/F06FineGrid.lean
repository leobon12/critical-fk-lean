import CriticalFK.F06GridCellulation
import CriticalFK.F06GridBufferVertices
import CriticalFK.F06GridMetricGeometry
import CriticalFK.F06ChartControl

/-! # Arbitrarily fine buffered cellulations of a metric topological sphere -/

namespace CriticalFK.F06.Grid

open Set Function Metric Topology MoT.Top.Moore

/-- No geometric structure is required of the target metric beyond compatibility
with the sphere topology. Both bounded cells and the exterior cell have small buffers. -/
theorem fine_buffered_cellulation {Y : Type*} [MetricSpace Y]
    (hY : IsTopSphere Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ Nonempty (BufferedCellulation Y (Vertex n) (Edge n) (FaceIndex n) ε) := by
  classical
  have hsY := sphereLike_of_isTopSphere hY
  have := hsY.compact
  have := hsY.nontrivial
  let p : Y := Classical.arbitrary Y
  obtain ⟨ψ,hψ,hrange⟩ := sphere_chart hY p
  obtain ⟨R,hR,houter⟩ := chart_outer_control hψ p hrange (show 0 < ε/3 by positivity)
  let K := closedRect (-R-1) (R+1) (-R-1) (R+1)
  have hK : IsCompact K := isCompact_closedRect _ _ _ _
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hψ.continuous.continuousOn) ε hε
  obtain ⟨n,hn,h,hh,hhη,hscale⟩ := exists_grid_scale (show 0 < R by linarith)
    (show 0 < min 1 (δ/4) by positivity)
  have hh1 : h < 1 := hhη.trans_le (min_le_left _ _)
  have hhδ : 4*h < δ := by
    have := hhη.trans_le (min_le_right _ _)
    linarith
  have hsmall : ∀ f : FaceIndex n, ∀ x ∈ closure (buffer ψ (-R) h (h/4) f),
      ∀ y ∈ closure (buffer ψ (-R) h (h/4) f), dist y x < ε := by
    intro f x hx y hy
    cases f with
    | none =>
      have hout : closure (buffer (n := n) ψ (-R) h (h/4) none) ⊆ ball p (ε/3) := by
        rw [closure_buffer_none hsY hψ hn (-R) hh (by linarith)]
        exact (compl_subset_compl.2 (image_mono
          (innerRect_contains_core hscale (show h/4 < 1 by linarith)))).trans houter
      have hx' := hout hx
      have hy' := hout hy
      have ht := dist_triangle y p x
      rw [dist_comm p x] at ht
      change dist x p < ε/3 at hx'
      change dist y p < ε/3 at hy'
      linarith
    | some c =>
      rw [closure_buffer_some hψ (-R) hh (by positivity)] at hx hy
      obtain ⟨z,hz,rfl⟩ := hx
      obtain ⟨w,hw,rfl⟩ := hy
      apply huniform w (expanded_cell_within hh hscale (by linarith) c hw)
        z (expanded_cell_within hh hscale (by linarith) c hz)
      have := expanded_cell_diameter (-R) h (h/4) c hw hz
      linarith
  obtain ⟨C,hCf,hCp⟩ := exists_grid_cellulation hsY hψ hn (-R) hh
  refine ⟨n,hn,buffer_cellulation hsY C (buffer ψ (-R) h (h/4))
    (buffer ψ (-R) h (h/8)) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact buffer_isFace hsY hψ hn (-R) hh (by positivity) (by linarith)
  · exact fun f => (buffer_isFace hsY hψ hn (-R) hh (show 0 ≤ h/8 by positivity)
      (by linarith) f).1
  · intro f
    rw [hCf]
    exact face_closure_subset_buffer hsY hψ hn (-R) hh (by positivity) (by linarith) f
  · exact closure_buffer_subset hsY hψ hn (-R) hh (by positivity) (by linarith) (by linarith)
  · intro f v hv
    rw [hCp,hCf] at hv
    rw [hCp]
    exact vertex_avoids_buffer hsY hψ hn (-R) hh (by positivity) (by linarith) f v hv
  · intro f x y hx hy
    rw [hCf] at hy
    exact hsmall f x hx y (subset_closure
      (face_closure_subset_buffer hsY hψ hn (-R) hh (by positivity) (by linarith) f hy))

end CriticalFK.F06.Grid
