import IGBlueprint.Lib.N46_1Band

/-! The inverse of the closed-disk chart of a Jordan disk. -/
noncomputable section
open Set Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P222

theorem exists_disk_coord {G : Region} (hG : JordanDisk G) :
    ∃ ψ : Sph → ℂ, ContinuousOn ψ (closure G) ∧ InjOn ψ (closure G) ∧
      MapsTo ψ (closure G) (closedBall 0 1) ∧
      (∀ x ∈ closure G, ψ x ∈ ball (0 : ℂ) 1 ↔ x ∈ G) ∧
      SurjOn ψ (frontier G) (sphere 0 1) := by
  have hGo := (IGBlueprint.Lib.N46_1.disk_rim G hG).1
  obtain ⟨f, ⟨⟨-, -, hbij, -, -⟩, hfc⟩, hfi⟩ := hG
  let φ : ℂ → Sph := fun z => f (pt z)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, pt z ∈ closure disc := fun z hz => by
    rw [IGBlueprint.Lib.N46_1.closure_disc]; exact mem_image_of_mem pt hz
  have hφc : ContinuousOn φ (closedBall 0 1) :=
    hfc.comp OnePoint.continuous_coe.continuousOn hmem
  have hφi : InjOn φ (closedBall 0 1) := fun a ha b hb e =>
    OnePoint.coe_injective (hfi (hmem a ha) (hmem b hb) e)
  have hφb : φ '' ball 0 1 = G := by
    rw [← hbij.image_eq]; change _ = f '' (pt '' ball 0 1); rw [image_image]
  have himg : φ '' closedBall 0 1 = closure G := by
    refine Subset.antisymm ?_ ?_
    · rw [← hφb, ← closure_ball (0 : ℂ) one_ne_zero]
      exact ContinuousOn.image_closure (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hφc)
    · refine closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn hφc).isClosed
      rw [← hφb]; exact image_mono ball_subset_closedBall
  let ψ : Sph → ℂ := Function.invFunOn φ (closedBall 0 1)
  have hψm : ∀ x ∈ closure G, ψ x ∈ closedBall (0 : ℂ) 1 := fun x hx =>
    Function.invFunOn_mem (by rw [← himg] at hx; exact hx)
  have hψe : ∀ x ∈ closure G, φ (ψ x) = x := fun x hx =>
    Function.invFunOn_eq (by rw [← himg] at hx; exact hx)
  have hψφ : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (φ z) = z := fun z hz =>
    hφi (hψm _ (himg ▸ mem_image_of_mem φ hz)) hz (hψe _ (himg ▸ mem_image_of_mem φ hz))
  refine ⟨ψ, ?_, fun x hx y hy e => by rw [← hψe x hx, ← hψe y hy, e], hψm, ?_, ?_⟩
  · rw [continuousOn_iff_isClosed]
    intro Z hZ
    refine ⟨φ '' (closedBall 0 1 ∩ Z), (((isCompact_closedBall _ _).inter_right hZ
      ).image_of_continuousOn (hφc.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨ψ x, ⟨hψm x h2, h1⟩, hψe x h2⟩, h2⟩
    · rintro ⟨⟨z, ⟨hz, hzZ⟩, rfl⟩, h2⟩
      exact ⟨by change ψ (φ z) ∈ Z; rwa [hψφ z hz], h2⟩
  · intro x hx
    constructor
    · intro h; rw [← hφb, ← hψe x hx]; exact mem_image_of_mem φ h
    · intro h
      rw [← hφb] at h
      obtain ⟨z, hz, rfl⟩ := h
      rwa [hψφ z (ball_subset_closedBall hz)]
  · intro z hz
    have hz' := sphere_subset_closedBall hz
    refine ⟨φ z, ?_, hψφ z hz'⟩
    rw [hGo.frontier_eq, ← himg]
    refine ⟨mem_image_of_mem φ hz', fun h => ?_⟩
    rw [← hφb] at h
    obtain ⟨y, hy, e⟩ := h
    have := hφi (ball_subset_closedBall hy) hz' e
    subst this
    exact (mem_ball_zero_iff.1 hy).ne (mem_sphere_zero_iff_norm.1 hz)

end CriticalFK.P222
