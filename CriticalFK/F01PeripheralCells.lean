import CriticalFK.F01AtlasCells
import CriticalFK.F01DoubledComplement

/-! A closed cell coordinate, restricted to a peripheral portion of a disk,
has exactly the properties needed for doubling. -/
noncomputable section
open Set Metric Topology

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] {A : ComplexAtlas X}
  {v : ℂ → X} {F : X → ℂ} {K W : Set ℂ}

theorem CellDiskMap.pullback_continuous
    (hF : A.CellDiskMap (v '' K) (v '' (ball (0 : ℂ) 1 ∩ W)) F)
    (hK : K ⊆ closedBall (0 : ℂ) 1) (hv : ContinuousOn v (closedBall (0 : ℂ) 1)) :
    ContinuousOn (F ∘ v) K :=
  hF.continuous_closed.comp (hv.mono hK) (mapsTo_image _ _)

theorem CellDiskMap.pullback_bijOn
    (hF : A.CellDiskMap (v '' K) (v '' (ball (0 : ℂ) 1 ∩ W)) F)
    (hK : K ⊆ closedBall (0 : ℂ) 1) (hv : InjOn v (closedBall (0 : ℂ) 1)) :
    BijOn (F ∘ v) K (closedBall (0 : ℂ) 1) :=
  hF.bij_closed.comp ⟨mapsTo_image _ _, hv.mono hK, surjOn_image _ _⟩

theorem CellDiskMap.pullback_inner
    (hF : A.CellDiskMap (v '' K) (v '' (ball (0 : ℂ) 1 ∩ W)) F) :
    MapsTo (F ∘ v) (ball (0 : ℂ) 1 ∩ W) (ball 0 1) :=
  fun z hz => hF.bij_open.mapsTo (mem_image_of_mem v hz)

theorem CellDiskMap.pullback_circle
    (hF : A.CellDiskMap (v '' K) (v '' (ball (0 : ℂ) 1 ∩ W)) F)
    (hWK : closedBall (0 : ℂ) 1 ∩ W ⊆ K) (hv : InjOn v (closedBall (0 : ℂ) 1)) :
    ∀ z ∈ W, ‖z‖ = 1 → ‖(F ∘ v) z‖ = 1 := by
  intro z hz hn
  have hzC : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hn.le
  apply hF.boundary_norm A (image_mono (fun w hw => hWK ⟨ball_subset_closedBall hw.1, hw.2⟩))
    (mem_image_of_mem v (hWK ⟨hzC, hz⟩))
  rintro ⟨w, hw, he⟩
  have hwz := hv (ball_subset_closedBall hw.1) hzC he
  have hlt := mem_ball_zero_iff.mp hw.1
  rw [hwz, hn] at hlt
  exact lt_irrefl _ hlt

theorem CellDiskMap.pullback_cut {J : Set ℂ}
    (hF : A.CellDiskMap (v '' K) (v '' (ball (0 : ℂ) 1 ∩ W)) F)
    (hK : K ⊆ closedBall (0 : ℂ) 1) (hWK : closedBall (0 : ℂ) 1 ∩ W ⊆ K)
    (hv : InjOn v (closedBall (0 : ℂ) 1)) (hJ : J ⊆ K) (hJW : Disjoint J W) :
    (F ∘ v) '' J ⊆ sphere (0 : ℂ) 1 := by
  rintro _ ⟨z, hz, rfl⟩
  apply mem_sphere_zero_iff_norm.mpr
  apply hF.boundary_norm A (image_mono (fun w hw => hWK ⟨ball_subset_closedBall hw.1, hw.2⟩))
    (mem_image_of_mem v (hJ hz))
  rintro ⟨w, hw, he⟩
  have hwz := hv (ball_subset_closedBall hw.1) (hK (hJ hz)) he
  exact disjoint_left.mp hJW hz (hwz ▸ hw.2)

theorem CellDiskMap.pullback_image_gap {J : Set ℂ}
    (hF : A.CellDiskMap (v '' K) (v '' (ball (0 : ℂ) 1 ∩ W)) F)
    (hK : K ⊆ closedBall (0 : ℂ) 1) (hv : InjOn v (closedBall (0 : ℂ) 1))
    (hJ : J ⊆ K) (hgap : K \ J = closedBall (0 : ℂ) 1 ∩ W) :
    (F ∘ v) '' (closedBall (0 : ℂ) 1 ∩ W) = closedBall (0 : ℂ) 1 \ (F ∘ v) '' J := by
  have hb := hF.pullback_bijOn hK hv
  rw [← hgap, hb.injOn.image_sdiff_subset hJ, hb.image_eq]

end CriticalFK.F01.ComplexAtlas
