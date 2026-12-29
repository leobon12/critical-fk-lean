import CriticalFK.P468TreeBirth
import CriticalFK.P468CellMatch

/-! Matching the two enumerations at the level of their actual planar domains. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open P25 S44
open S05 (MarkedD Geometry rawCut PinchDisk)
open P114 (Ma)

theorem cell_raw_domain {d : MarkedD} {ω : Om} {x : Duo} {g : Geometry}
    (hd : P112.Marks d) (hgen : P106.Gen g)
    (hm : LoopMatch ω x.2) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : IsTour x.2 g)
    (hnode : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hl : TreeLines x.1 x.2 ω) {s : Side} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) (γ : ℝ) :
    ∃ j ch, rawCut γ d g j = some ch ∧ ch.chart '' IGBlueprint.D = Ma d '' v.region := by
  obtain ⟨τ, k, hmatch⟩ := cell_match_forward (hnode s) hm.1 hl hp hv
  obtain ⟨a, ha, he⟩ := hmatch.chart
  have hr : v.region = V (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := he.region ha
  rw [hr]
  exact old_parent_raw hd hgen hm hg hp ht hG (old_bd hmatch.nonempty hmatch.occupied) γ

theorem raw_cell_domain {d : MarkedD} {ω : Om} {x : Duo} {g : Geometry}
    (hd : P112.Marks d) (hgen : P106.Gen g)
    (hm : LoopMatch ω x.2) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : IsTour x.2 g)
    (hnode : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hl : TreeLines x.1 x.2 ω)
    (hfull : volume (H \ cuttingTree.rg beadInterior ω) = 0)
    {γ : ℝ} {j : ℕ} {ch : PinchDisk S05.D} (hj : rawCut γ d g j = some ch) :
    ∃ s σ v, cell s x σ = some v ∧ ch.chart '' IGBlueprint.D = Ma d '' v.region := by
  obtain ⟨ν, hν, he⟩ := raw_parent_old hd hgen hm hg hp ht hG hfull hj
  obtain ⟨s, τ, k, hτ, rfl⟩ := bd_old hν
  obtain ⟨σ, v, hv, hmatch⟩ := cell_match_backward (hnode s) hm.1 hl hτ hν.2
  obtain ⟨a, ha, hh⟩ := hmatch.chart
  have hr : v.region = V (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := hh.region ha
  exact ⟨s, σ, v, hv, by rw [hr]; exact he⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.cell_raw_domain
#print axioms CriticalFK.P468.raw_cell_domain
