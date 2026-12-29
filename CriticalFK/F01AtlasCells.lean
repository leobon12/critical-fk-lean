import CriticalFK.F01AtlasFunctions
import CriticalFK.F01ConvexRiemann

/-! Disk coordinates on closed cells already contained in one analytic chart. -/
noncomputable section
open Set Metric Topology Bornology
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

structure CellDiskMap (K O : Set X) (F : X → ℂ) : Prop where
  continuous_closed : ContinuousOn F K
  bij_closed : BijOn F K (closedBall 0 1)
  holomorphic : A.IsHolomorphicOn F O
  bij_open : BijOn F O (ball 0 1)

theorem exists_convexCellMap (S : X ≃ₜ Sph)
    (c : OpenPartialHomeomorph X ℂ) (hc : A.IsHolomorphicChart c)
    {C : Set ℂ} (hC : Convex ℝ C) (hne : (interior C).Nonempty)
    (hB : IsBounded C) (hcl : IsClosed C) {v : ℂ → X}
    (hvc : ContinuousOn v C) (hvi : InjOn v C) (hsub : v '' C ⊆ c.source) :
    ∃ F : X → ℂ, A.CellDiskMap (v '' C) (v '' interior C) F := by
  let w : ℂ → ℂ := c ∘ v
  have hwc : ContinuousOn w C := c.continuousOn.comp hvc (fun z hz => hsub ⟨z, hz, rfl⟩)
  have hwi : InjOn w C := c.injOn.comp hvi (fun z hz => hsub ⟨z, hz, rfl⟩)
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ψ, hψc, hψK, hψd, hψO, _⟩ := exists_inverse_disk_map_for_convex hC
    ⟨z, hz⟩ hB hcl hwc hwi (mem_image_of_mem w hz)
  have hcwK : c '' (v '' C) = w '' C := image_image c v C
  have hcwO : c '' (v '' interior C) = w '' interior C := image_image c v (interior C)
  have hcK : BijOn c (v '' C) (w '' C) := by
    rw [← hcwK]
    exact ⟨mapsTo_image _ _, c.injOn.mono hsub, surjOn_image _ _⟩
  have hsubO : v '' interior C ⊆ c.source := (image_mono interior_subset).trans hsub
  have hcO : BijOn c (v '' interior C) (w '' interior C) := by
    rw [← hcwO]
    exact ⟨mapsTo_image _ _, c.injOn.mono hsubO, surjOn_image _ _⟩
  have hO : IsOpen (w '' interior C) := IGBlueprint.Lib.N11_4Tfr.isOpen_image _root_.isOpen_interior
    (hwc.mono interior_subset) (hwi.mono interior_subset)
  have hch : A.IsHolomorphicOn c (v '' interior C) :=
    IsHolomorphicOn.mono A (hc.isHolomorphicOn A S) hsubO
  exact ⟨ψ ∘ c, ⟨hψc.comp (c.continuousOn.mono hsub) hcK.mapsTo, hψK.comp hcK,
    IsHolomorphicOn.comp A hch hO hψd hcO.mapsTo, hψO.comp hcO⟩⟩

theorem CellDiskMap.boundary_norm {K O : Set X} {F : X → ℂ}
    (h : A.CellDiskMap K O F) (hOK : O ⊆ K) {x : X} (hx : x ∈ K) (hxo : x ∉ O) :
    ‖F x‖ = 1 := by
  have hle : ‖F x‖ ≤ 1 := mem_closedBall_zero_iff.mp (h.bij_closed.mapsTo hx)
  apply le_antisymm hle
  by_contra hn
  obtain ⟨y, hy, he⟩ := h.bij_open.surjOn (mem_ball_zero_iff.mpr (lt_of_not_ge hn))
  exact hxo ((h.bij_closed.injOn (hOK hy) hx he) ▸ hy)

end CriticalFK.F01.ComplexAtlas
