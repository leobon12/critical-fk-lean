import CriticalFK.F01AtlasRiemann

/-! Small round coordinates in an arbitrary complex atlas. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem exists_round_chart (S : X ≃ₜ Sph) (p : X) :
    ∃ (c : OpenPartialHomeomorph X ℂ) (z : ℂ) (r : ℝ),
      A.IsHolomorphicChart c ∧ p ∈ c.source ∧ c.target = ball z r ∧ 0 < r := by
  obtain ⟨a, ha, hp⟩ := A.cover p
  have hah := A.chart_mem_holomorphic ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (a.open_target.mem_nhds (a.map_source hp))
  let U := a.source ∩ a ⁻¹' ball (a p) r
  have hU : IsOpen U := a.continuousOn.isOpen_inter_preimage a.open_source isOpen_ball
  have hf : A.IsHolomorphicOn a U := IsHolomorphicOn.mono A (hah.isHolomorphicOn A S) inter_subset_left
  have hi : InjOn a U := a.injOn.mono inter_subset_left
  refine ⟨A.chartFromInjection S hU hf.1 hi, a p, r,
    A.chartFromInjection_holomorphic S hU hf hi, ⟨hp, mem_ball_self hr⟩, ?_, hr⟩
  change a '' U = ball (a p) r
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro z hz
    refine ⟨a.symm z, ⟨a.map_target (hball hz), ?_⟩, a.right_inv (hball hz)⟩
    change a (a.symm z) ∈ ball (a p) r
    rwa [a.right_inv (hball hz)]

theorem exists_disk_chart (S : X ≃ₜ Sph) (p : X) :
    ∃ c : OpenPartialHomeomorph X ℂ,
      A.IsHolomorphicChart c ∧ p ∈ c.source ∧ c.target = ball 0 1 := by
  obtain ⟨a, z, r, ha, hp, hat, hr⟩ := A.exists_round_chart S p
  have hconn : IsConnected a.target := hat ▸ Metric.isConnected_ball hr
  have hsc : IsSimplyConnected a.target := hat ▸ InteractingSLE.isSimplyConnected_ball z hr
  have hne : a.target ≠ univ := by
    intro he
    have hbound : Bornology.IsBounded (univ : Set ℂ) := he ▸ (hat ▸ Metric.isBounded_ball)
    exact NormedSpace.unbounded_univ ℝ ℂ hbound
  obtain ⟨c, hc, hcs, hct⟩ := A.normalize_chart S a ha hconn hsc hne
  exact ⟨c, hc, hcs.symm ▸ hp, hct⟩

end CriticalFK.F01.ComplexAtlas
