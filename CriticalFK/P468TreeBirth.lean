import CriticalFK.P468LoopTrace
import CriticalFK.P468TreeBounded
import CriticalFK.P468ParentComponents
import CriticalFK.P468Offspring

/-! The old-side domains are exactly the domains recorded by the branch. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open P25
open S05 hiding D
open P114 (Ma)

theorem tour_parent_limit {d : MarkedD} {ψ : HField} {g : Geometry}
    (hd : P112.Marks d) (hg : S44.IsTour ψ g) :
    Tendsto (parentTrace d g) atTop (𝓝 d.2) := by
  have hfar : Tendsto g.full atTop (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    exact hg.far
  exact ((P114.ma_infty hd).comp hfar).congr (fun t => (P114.ma_trace hd hg.full t).symm)

theorem old_half_sub {ω : Om} {ψ : HField} {g : Geometry}
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : S44.IsTour ψ g) {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) :
    V (cuttingTree.ch ν ω) ⊆ H \ range g.full := by
  intro z hz
  have hh := old_regions_sub_off hν (show pt z ∈ cuttingTree.cs ν ω by
    rw [cuttingTree_ok.cs_eq]
    exact mem_image_of_mem _ hz)
  rw [ribbonOff_eq hm hg hp ht hG] at hh
  obtain ⟨w, hw, he⟩ := hh
  exact OnePoint.coe_injective he ▸ hw

theorem old_half_component {ω : Om} {ψ : HField} {g : Geometry}
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : S44.IsTour ψ g) {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) {z : ℂ} (hz : z ∈ V (cuttingTree.ch ν ω)) :
    V (cuttingTree.ch ν ω) = connectedComponentIn (H \ range g.full) z := by
  apply Set.image_injective.mpr (show Function.Injective IGBlueprint.pt from OnePoint.coe_injective)
  have hz' : pt z ∈ cuttingTree.cs ν ω := by
    rw [cuttingTree_ok.cs_eq]
    exact mem_image_of_mem _ hz
  rw [← cuttingTree_ok.cs_eq, old_component_eq hg hp hν hz',
    ribbonOff_eq hm hg hp ht hG,
    N11_4.image_pt_connectedComponentIn (old_half_sub hm hg hp ht hG hν hz)]

theorem old_parent_born {d : MarkedD} {ω : Om} {ψ : HField} {g : Geometry}
    (hd : P112.Marks d) (hgen : P106.Gen g)
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : S44.IsTour ψ g) {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) :
    ∃ t, P212.Born d g (Ma d '' V (cuttingTree.ch ν ω)) t := by
  let z := localCoord (cuttingTree.ch ν ω) Complex.I
  have hz : z ∈ V (cuttingTree.ch ν ω) :=
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩
  have hzc := old_half_sub hm hg hp ht hG hν hz
  have he : Ma d '' V (cuttingTree.ch ν ω) =
      P212.piece (insert d.2 (range (parentTrace d g))) (Ma d z) := by
    rw [old_half_component hm hg hp ht hG hν hz]
    exact ma_full_component hd hgen.tame hzc
  rw [he]
  apply full_component_born hd hgen (tour_parent_limit hd hG)
  · rw [ma_full_complement hd hgen.tame]
    exact mem_image_of_mem _ hzc
  · rw [← he]
    apply ma_bounded_away hd (cuttingTree_ok.gd ν ω).V_sub
    obtain ⟨s, σ, k, hσ, rfl⟩ := bd_old hν
    exact old_disk_bounded hσ hg hν.2

theorem old_parent_raw {d : MarkedD} {ω : Om} {ψ : HField} {g : Geometry}
    (hd : P112.Marks d) (hgen : P106.Gen g)
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : S44.IsTour ψ g) {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) (γ : ℝ) :
    ∃ j ch, rawCut γ d g j = some ch ∧
      ch.chart '' IGBlueprint.D = Ma d '' V (cuttingTree.ch ν ω) := by
  obtain ⟨t, B⟩ := old_parent_born hd hgen hm hg hp ht hG hν
  have hj := born_raw B γ
  refine ⟨_, _, hj, ?_⟩
  exact (rawCut_image hd ⟨hgen.tame, hgen.full0⟩ hj).trans B.region

theorem raw_parent_old {d : MarkedD} {ω : Om} {ψ : HField} {g : Geometry}
    (hd : P112.Marks d) (hgen : P106.Gen g)
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : S44.IsTour ψ g)
    (hfull : volume (H \ cuttingTree.rg beadInterior ω) = 0)
    {γ : ℝ} {j : ℕ} {ch : PinchDisk S05.D} (hj : rawCut γ d g j = some ch) :
    ∃ ν, cuttingTree.bd beadInterior ω ν ∧
      ch.chart '' IGBlueprint.D = Ma d '' V (cuttingTree.ch ν ω) := by
  have hc := (P100.raw_iff.1 hj).1
  have he := cuts_full_component hd hgen hc
  have hq : rationalPoint j ∈ IGBlueprint.D \ insert d.2 (range (parentTrace d g)) := by
    exact connectedComponentIn_subset _ _ (he ▸ hc.2.2.1)
  rw [ma_full_complement hd hgen.tame] at hq
  obtain ⟨z, hz, hez⟩ := hq
  have hzr : pt z ∈ ribbonOff ω := by
    rw [ribbonOff_eq hm hg hp ht hG]
    exact mem_image_of_mem _ hz
  obtain ⟨ν, hν, hzν⟩ := ribbonOff_covered hg hp
    (ribbonOff_open hm hg hp ht hG) hfull hzr
  have hzV : z ∈ V (cuttingTree.ch ν ω) := by
    rw [cuttingTree_ok.cs_eq] at hzν
    obtain ⟨w, hw, hwz⟩ := hzν
    exact OnePoint.coe_injective hwz ▸ hw
  refine ⟨ν, hν, ?_⟩
  rw [rawCut_image hd ⟨hgen.tame, hgen.full0⟩ hj, he, ← hez,
    ← ma_full_component hd hgen.tame hz]
  exact congrArg (fun A => Ma d '' A) (old_half_component hm hg hp ht hG hν hzV).symm

end CriticalFK.P468

#print axioms CriticalFK.P468.old_parent_raw
#print axioms CriticalFK.P468.raw_parent_old
