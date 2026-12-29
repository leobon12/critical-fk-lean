import CriticalFK.P468LoopContacts
import CriticalFK.P468TourRange

/-! All components left by the full exploration are old-side disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open P25

def TreeNoTouch (ω : Om) : Prop :=
  ∀ κ, cutState κ = .standard ⟨.P, 0⟩ → ∀ l,
    cuttingTree.bd (cuttingInterior 0) ω (l ++ κ) →
      MapsTo ((T0 p4).ch l (subtree κ ω)) (closure half) half

theorem finite_evenRims {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ)
    (hg : TreeGeometry ω) (hp : TreePockets ω) (ht : TreeNoTouch ω) {z : ℂ} :
    pt z ∈ evenRims ω ↔ ∃ n, S44.Met ψ n ∧ z ∈ S44.ring ψ n := by
  constructor
  · intro hz
    simp only [evenRims, mem_iUnion] at hz
    obtain ⟨s, σ, k, hσ, he, ho, hz⟩ := hz
    obtain ⟨n, hn, hd, _⟩ := even_old_met hm hg hp hσ he ho
    refine ⟨n, hn, ?_⟩
    rw [S44.ring, hd]
    exact (pt_frontier_cs _ _).1 hz
  · rintro ⟨n, hn, hz⟩
    obtain ⟨s, σ, k, hσ, he, ho, hd⟩ := met_even_old hm hp ht hn
    apply mem_evenRims hσ he ho
    apply (pt_frontier_cs _ _).2
    simpa only [S44.ring, hd] using hz

theorem ribbonOff_eq {ω : Om} {ψ : HField} {g : S05.Geometry}
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : S44.IsTour ψ g) :
    ribbonOff ω = pt '' (H \ range g.full) := by
  have hgood : N4_5I.Good (S44.line ψ) := hm.1.symm ▸ (hp .left []).1
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, ha⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [tour_range hG]
    rintro (hr | he)
    · exact ha (Or.inl (hm.1 ▸ (finite_trunk_trace hgood).2 hr))
    · obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 he
      exact ha (Or.inr ((finite_evenRims hm hg hp ht).2 ⟨n, hn, hz⟩))
  · rintro ⟨z, ⟨hz, ha⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro (hr | he)
    · apply ha
      rw [tour_range hG]
      exact Or.inl ((finite_trunk_trace hgood).1 (hm.1.symm ▸ hr))
    · apply ha
      rw [tour_range hG]
      obtain ⟨n, hn, hz⟩ := (finite_evenRims hm hg hp ht).1 he
      exact Or.inr (mem_iUnion₂.2 ⟨n, hn, hz⟩)

theorem ribbonOff_open {ω : Om} {ψ : HField} {g : S05.Geometry}
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : S44.IsTour ψ g) : IsOpen (ribbonOff ω) := by
  rw [ribbonOff_eq hm hg hp ht hG]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (QuantumZipper.isOpen_H.sdiff (tour_range_closed hG))

theorem ribbonOff_covered {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω)
    (hopen : IsOpen (ribbonOff ω))
    (hfull : volume (H \ cuttingTree.rg beadInterior ω) = 0) {z : Sph}
    (hz : z ∈ ribbonOff ω) :
    ∃ ν, cuttingTree.bd beadInterior ω ν ∧ z ∈ cuttingTree.cs ν ω := by
  let C := connectedComponentIn (ribbonOff ω) z
  have hCo : IsOpen C := hopen.connectedComponentIn
  have hCH : pt ⁻¹' C ⊆ H := by
    intro w hw
    obtain ⟨v, hv, he⟩ := (connectedComponentIn_subset _ _ hw).1
    exact OnePoint.coe_injective he ▸ hv
  have hCn : (pt ⁻¹' C).Nonempty := by
    obtain ⟨w, hw, rfl⟩ := hz.1
    exact ⟨w, mem_connectedComponentIn hz⟩
  have hhit : (pt ⁻¹' C ∩ cuttingTree.rg beadInterior ω).Nonempty := by
    by_contra hn
    have hs : pt ⁻¹' C ⊆ H \ cuttingTree.rg beadInterior ω := by
      intro w hw
      exact ⟨hCH hw, fun h => hn ⟨w, hw, h⟩⟩
    exact ((hCo.preimage OnePoint.continuous_coe).measure_pos volume hCn).ne'
      (measure_mono_null hs hfull)
  obtain ⟨w, hw, hr⟩ := hhit
  obtain ⟨ν, hν, hv⟩ := cuttingTree_ok.mem_cl hr
  rw [Tr.cl_eq hν] at hv
  have hcs : pt w ∈ cuttingTree.cs ν ω := by
    rw [cuttingTree_ok.cs_eq]
    exact ⟨w, hv, rfl⟩
  have he : cuttingTree.cs ν ω = C := by
    rw [old_component_eq hg hp hν hcs]
    exact (connectedComponentIn_eq hw).symm
  refine ⟨ν, hν, ?_⟩
  rw [he]
  exact mem_connectedComponentIn hz

end CriticalFK.P468

#print axioms CriticalFK.P468.ribbonOff_eq
#print axioms CriticalFK.P468.ribbonOff_covered
