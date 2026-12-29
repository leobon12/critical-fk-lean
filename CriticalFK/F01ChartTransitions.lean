import CriticalFK.F01HolomorphicCharts
import CriticalFK.F01Removability
import IGBlueprint.Lib.N79_1RingUnique

/-! The constructed charts have holomorphic transitions, including at vertices. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

def chartOverlap (c d : OpenPartialHomeomorph P.Space ℂ) : Set ℂ :=
  c.target ∩ c.symm ⁻¹' d.source

theorem isOpen_chartOverlap (c d : OpenPartialHomeomorph P.Space ℂ) :
    IsOpen (P.chartOverlap c d) :=
  c.continuousOn_symm.isOpen_inter_preimage c.open_target d.open_source

theorem chart_transition_differentiable_regular (S : P.Space ≃ₜ Sph)
    (c d : OpenPartialHomeomorph P.Space ℂ) (hc : P.IsHolomorphicChart c)
    (hd : P.IsHolomorphicChart d) {z : ℂ} (hz : z ∈ P.chartOverlap c d)
    (hreg : c.symm z ∉ P.vertices) :
    DifferentiableAt ℂ (fun w => d (c.symm w)) z := by
  obtain ⟨e, he, hxe⟩ := CriticalFK.F01.exists_flatChart P ⟨S⟩ (c.symm z) hreg
  let U : Set ℂ := (e.target ∩ e.symm ⁻¹' c.source) ∩ (e.target ∩ e.symm ⁻¹' d.source)
  have hU : IsOpen U :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target c.open_source).inter
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target d.open_source)
  let F : ℂ → ℂ := fun w => c (e.symm w)
  let G : ℂ → ℂ := fun w => d (e.symm w)
  have hFd : DifferentiableOn ℂ F U := fun w hw =>
    (hc e he w hw.1.1 hw.1.2).differentiableWithinAt
  have hGd : DifferentiableOn ℂ G U := fun w hw =>
    (hd e he w hw.2.1 hw.2.2).differentiableWithinAt
  have hFi : InjOn F U := by
    intro w hw v hv h
    exact e.symm.injOn hw.1.1 hv.1.1 (c.injOn hw.1.2 hv.1.2 h)
  have hw0 : e (c.symm z) ∈ U := by
    refine ⟨⟨e.map_source hxe, ?_⟩, ⟨e.map_source hxe, ?_⟩⟩
    · change e.symm (e (c.symm z)) ∈ c.source
      rw [e.left_inv hxe]
      exact c.map_target hz.1
    · change e.symm (e (c.symm z)) ∈ d.source
      rw [e.left_inv hxe]
      exact hz.2
  have hF0 : F (e (c.symm z)) = z := by
    change c (e.symm (e (c.symm z))) = z
    rw [e.left_inv hxe, c.right_inv hz.1]
  have hzV : z ∈ F '' U := ⟨_, hw0, hF0⟩
  have hV : IsOpen (F '' U) :=
    IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn hU hFd hFi hU Subset.rfl
  have hdInv := IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hU hFd hFi
  have hdcomp : DifferentiableOn ℂ (fun w => G (Function.invFunOn F U w)) (F '' U) :=
    hGd.comp hdInv (fun w hw => Function.invFunOn_mem hw)
  apply (hdcomp.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hzV] with w hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [hFi.leftInvOn_invFunOn hv]
  change d (c.symm (c (e.symm v))) = d (e.symm v)
  rw [c.left_inv hv.1.2]

/-- The complex structure extends over the vertices: all chart transitions
are holomorphic on their full open overlaps. -/
theorem holomorphicChart_compatible (S : P.Space ≃ₜ Sph)
    (c d : OpenPartialHomeomorph P.Space ℂ) (hc : P.IsHolomorphicChart c)
    (hd : P.IsHolomorphicChart d) :
    DifferentiableOn ℂ (fun z => d (c.symm z)) (P.chartOverlap c d) := by
  let K : Set ℂ := c '' P.vertices
  have hK : K.Finite := P.vertices_finite.image c
  have hcont : ContinuousOn (fun z => d (c.symm z)) (P.chartOverlap c d) :=
    d.continuousOn.comp (c.continuousOn_symm.mono inter_subset_left) (fun _ hz => hz.2)
  apply holomorphic_across_finite_of_continuous hK (P.isOpen_chartOverlap c d) hcont
  intro z hz
  have hreg : c.symm z ∉ P.vertices := by
    intro h
    exact hz.2 ⟨c.symm z, h, c.right_inv hz.1.1⟩
  exact (P.chart_transition_differentiable_regular S c d hc hd hz.1 hreg).differentiableWithinAt

end CriticalFK.F01.SidePairing
