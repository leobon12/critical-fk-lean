import CriticalFK.F06RadialStars
import CriticalFK.F06ArcComposition

/-! # Simultaneous stars inside disjoint embedded disks -/

namespace CriticalFK.F06

open Set Metric Topology Function MoT.Top.Moore

/-- Given distinct marked boundary points of disjoint embedded disks, radial spokes give
all the stars at once. Their only intersections are the prescribed common centers. -/
theorem vertex_stars {X V I : Type*} [TopologicalSpace X] [T2Space X]
    (ψ : V → ℂ → X) (r : V → ℝ) (hψ : ∀ v, IsOpenEmbedding (ψ v)) (hr : ∀ v, 0 < r v)
    (hd : Pairwise (fun v w => Disjoint (ψ v '' closedBall 0 (r v))
      (ψ w '' closedBall 0 (r w))))
    (v : I → V) (q : I → X) (hq : Injective q)
    (hbd : ∀ i, q i ∈ frontier (ψ (v i) '' closedBall 0 (r (v i)))) :
    ∃ S : I → Set X,
      (∀ i, IsArc (S i) (ψ (v i) 0) (q i) ∧
        S i ⊆ ψ (v i) '' closedBall 0 (r (v i)) ∧
        S i \ {q i} ⊆ interior (ψ (v i) '' closedBall 0 (r (v i)))) ∧
      (∀ i j, i ≠ j → S i ∩ S j ⊆ {ψ (v i) 0} ∩ {ψ (v j) 0}) := by
  have hex : ∀ i, ∃ z : ℂ, z ∈ sphere 0 (r (v i)) ∧ ψ (v i) z = q i := by
    intro i
    have h := hbd i
    rw [frontier_embedded_closedBall (hψ (v i)) (hr (v i))] at h
    exact h
  choose z hz he using hex
  let S : I → Set X := fun i => ψ (v i) '' radialSpoke (z i)
  have hsub : ∀ i, S i ⊆ ψ (v i) '' closedBall 0 (r (v i)) := fun i =>
    image_mono (radialSpoke_closedBall (hz i))
  refine ⟨S, fun i => ⟨?_, hsub i, ?_⟩, ?_⟩
  · have hn : z i ≠ 0 := norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 (hz i)).symm ▸ hr (v i))
    have h := arc_image (radialSpoke_arc hn) (hψ (v i)).continuous (hψ (v i)).injective
    rwa [he i] at h
  · rintro x ⟨⟨w, hw, rfl⟩, hx⟩
    rw [interior_embedded_closedBall (hψ (v i)) (hr (v i))]
    refine ⟨w, radialSpoke_sdiff_endpoint (hr (v i)) (hz i) ⟨hw, ?_⟩, rfl⟩
    intro hwz
    exact hx (by rw [mem_singleton_iff, mem_singleton_iff.1 hwz, he i])
  · intro i j hij x hx
    by_cases hv : v i = v j
    · have hzij : z i ≠ z j := by
        intro h
        apply hij
        apply hq
        rw [← he i, ← he j, hv, h]
      have hzs : z j ∈ sphere 0 (r (v i)) := hv ▸ hz j
      have hinter := embedded_radialSpoke_inter (hψ (v i)) (hr (v i)) (hz i) hzs hzij
      have hx' : x ∈ (ψ (v i) '' radialSpoke (z i)) ∩
          (ψ (v i) '' radialSpoke (z j)) := ⟨hx.1, hv ▸ hx.2⟩
      have heq := mem_singleton_iff.1 (hinter ▸ hx')
      exact ⟨heq, heq.trans (congrArg (fun w => ψ w 0) hv)⟩
    · exact (disjoint_left.1 (hd hv) (hsub i hx.1) (hsub j hx.2)).elim

/-- The centers of pairwise disjoint disks are distinct. -/
theorem disk_centers_injective {X V : Type*}
    (ψ : V → ℂ → X) (r : V → ℝ) (hr : ∀ v, 0 ≤ r v)
    (hd : Pairwise (fun v w => Disjoint (ψ v '' closedBall 0 (r v))
      (ψ w '' closedBall 0 (r w)))) : Injective (fun v => ψ v 0) := by
  intro v w he
  by_contra hvw
  exact disjoint_left.1 (hd hvw)
    (mem_image_of_mem (ψ v) (mem_closedBall_self (hr v)))
    ⟨0, mem_closedBall_self (hr w), he.symm⟩

end CriticalFK.F06
