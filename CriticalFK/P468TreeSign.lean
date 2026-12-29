import CriticalFK.P468TourParent
import CriticalFK.P468BirthRecord
import CriticalFK.P468DomainMatch

/-! The sign in the offspring list is the parity of the bead level. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open P25 S44
open S05 (MarkedD Geometry rawCut PinchDisk)
open P114 (Ma)

theorem old_region_unique {ω : Om} {ν μ : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) (hμ : cuttingTree.bd beadInterior ω μ)
    (he : V (cuttingTree.ch ν ω) = V (cuttingTree.ch μ ω)) : ν = μ := by
  by_contra hne
  have hz : localCoord (cuttingTree.ch ν ω) Complex.I ∈ V (cuttingTree.ch ν ω) :=
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩
  have hi : cuttingTree.cs ν ω = cuttingTree.cs μ ω := by
    rw [cuttingTree_ok.cs_eq, cuttingTree_ok.cs_eq, he]
  have hz' : pt (localCoord (cuttingTree.ch ν ω) Complex.I) ∈ cuttingTree.cs ν ω := by
    rw [cuttingTree_ok.cs_eq]
    exact mem_image_of_mem _ hz
  exact disjoint_left.1 (old_regions_disjoint hν hμ hne) hz' (hi ▸ hz')

theorem met_loop_free {ω : Om} {ψ : HField} {g : Geometry}
    (hm : LoopMatch ω ψ) (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ht : TreeNoTouch ω) (hG : IsTour ψ g) {n : ℕ} (hn : Met ψ n) :
    filling ψ n ⊆ H \ range g.full := by
  obtain ⟨s, σ, k, hσ, _, ho, he⟩ := met_even_old hm hp ht hn
  rw [he]
  exact old_half_sub hm hg hp ht hG (old_bd hσ ho)

theorem old_born_positive_iff {d : MarkedD} {ω : Om} {ψ : HField} {g : Geometry}
    (hd : P112.Marks d) (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) (ht : TreeNoTouch ω) (hG : IsTour ψ g)
    (hdom : LoopDomains ψ) (hdis : DisjointRings ψ)
    {s : Side} {σ : List ℕ} {k : ℕ} (hσ : σ ≠ [])
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) {t : ℝ≥0}
    (B : P212.Born d g (Ma d '' V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω)) t) :
    S05.isPositiveBirth g t ↔ Even σ.length := by
  constructor
  · intro hpos
    obtain ⟨n, hn, he⟩ := positive_born_loop hd hG hdom hdis
      (fun n hn => met_loop_free hm hg hp ht hG hn) B hpos
    obtain ⟨s', τ, k', hτ, heven, ho', hr⟩ := met_even_old hm hp ht hn
    rw [hr] at he
    have he' := ma_image_injective hd (cuttingTree_ok.gd _ ω).V_sub
      (cuttingTree_ok.gd _ ω).V_sub he
    have heq := old_region_unique (old_bd hσ ho) (old_bd hτ ho') he'
    have hlen : σ.length = τ.length := by
      have h := congrArg List.length heq
      simpa only [List.length_cons, beadAddress_length, Nat.add_right_cancel_iff] using h
    rwa [hlen]
  · intro heven
    obtain ⟨n, hn, he, _⟩ := even_old_met hm hg hp hσ heven ho
    rw [← he] at B
    exact born_loop_positive hd hG hdom hdis hn B

theorem raw_cell_positive {d : MarkedD} {ω : Om} {x : Duo} {g : Geometry}
    (hd : P112.Marks d) (hm : LoopMatch ω x.2) (hg : TreeGeometry ω)
    (hp : TreePockets ω) (ht : TreeNoTouch ω) (hG : IsTour x.2 g)
    (hdom : LoopDomains x.2) (hdis : DisjointRings x.2)
    (hnode : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hl : TreeLines x.1 x.2 ω) {s : Side} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) {γ : ℝ} {j : ℕ} {ch : PinchDisk S05.D}
    (hj : rawCut γ d g j = some ch) (he : ch.chart '' IGBlueprint.D = Ma d '' v.region) :
    ch.positive = true ↔ Even σ.length := by
  obtain ⟨τ, k, hmatch⟩ := cell_match_forward (hnode s) hm.1 hl hp hv
  obtain ⟨a, ha, hh⟩ := hmatch.chart
  have hr : v.region = V (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := hh.region ha
  obtain ⟨B, hpos⟩ := raw_born hd hG.fine.1 hj
  rw [he, hr] at B
  rw [hpos, decide_eq_true_eq, old_born_positive_iff hd hm hg hp ht hG hdom hdis
    hmatch.nonempty hmatch.occupied B, hmatch.length]

end CriticalFK.P468

#print axioms CriticalFK.P468.old_born_positive_iff
#print axioms CriticalFK.P468.raw_cell_positive
