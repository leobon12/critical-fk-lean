import CriticalFK.F06DiskLifts
import CriticalFK.F06ConvexFaces
import CriticalFK.F06VertexBuffers
import CriticalFK.F06DenseOpen

/-! # Lifting nested round target disks with no extra source-disk assumption -/

namespace CriticalFK.F06

open Set Metric Topology

theorem disk_lifts_between_chart_balls {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (hY : IsTopSphere Y) (hX : ∀ n, IsTopSphere (X n))
    (G : ∀ n, X n → Y) (hG : ∀ n, Continuous (G n))
    (hdense : DenseImages G) (hlift : UniformLifts G)
    {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, (G n ⁻¹' (ψ '' closedBall 0 (r/4))).Nonempty →
      ∃ φ : ℂ → X n, IsOpenEmbedding φ ∧ ∃ s : ℝ, 0 < s ∧
        G n ⁻¹' (ψ '' closedBall 0 (r/4)) ⊆ φ '' ball 0 s ∧
        φ '' closedBall 0 s ⊆ G n ⁻¹' (ψ '' ball 0 r) := by
  have hs := sphereLike_of_isTopSphere hY
  have := hs.compact
  let K := ψ '' closedBall 0 (r/4)
  let L := (ψ '' ball 0 r)ᶜ
  let U := ψ '' ball 0 (r/2)
  let V := (ψ '' closedBall 0 (3*r/4))ᶜ
  have hK : IsCompact K := (isCompact_closedBall _ _).image hψ.continuous
  have hcK : IsConnected K := (isConnected_closedBall (by positivity : 0 ≤ r/4)).image
    ψ hψ.continuous.continuousOn
  have hL : IsCompact L := (hψ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hcL : IsConnected L := isConnected_compl_face hs (isFace_embedded_ball hψ hr)
  have hU : IsOpen U := hψ.isOpenMap _ isOpen_ball
  have hV : IsOpen V := ((isCompact_closedBall _ _).image hψ.continuous).isClosed.isOpen_compl
  have hKU : K ⊆ U := image_mono (closedBall_subset_ball (by linarith))
  have hLV : L ⊆ V := compl_subset_compl.mpr
    (image_mono (closedBall_subset_ball (by linarith)))
  have hUV : Disjoint U V := disjoint_left.2 fun _ hx hy =>
    hy (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx)
  obtain ⟨N, hN⟩ := disk_neighborhood_of_lifts hX G hG hdense hlift hK hcK hL hcL hU hV
    hKU hLV hUV
  have hO : IsOpen (ψ '' closedBall 0 r)ᶜ :=
    ((isCompact_closedBall _ _).image hψ.continuous).isClosed.isOpen_compl
  obtain ⟨M, hM⟩ := dense_hits_open G hdense hO
    (embedded_closedBall_compl_nonempty hψ.injective hr.le)
  refine ⟨max N M, fun n hn hne => ?_⟩
  have hneL : (G n ⁻¹' L).Nonempty := (hM n ((le_max_right _ _).trans hn)).mono
    (preimage_mono (compl_subset_compl.mpr (image_mono ball_subset_closedBall)))
  obtain ⟨φ, hφ, s, hs, hinner, houter⟩ := hN n ((le_max_left _ _).trans hn) hne hneL
  exact ⟨φ,hφ,s,hs,hinner,by simpa only [L, compl_compl] using houter⟩

end CriticalFK.F06
