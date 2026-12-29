import CriticalFK.P468TreeSign

/-! The side recorded at a positive birth is the side of its bead. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open P25 S44
open S05 (MarkedD Geometry rawCut PinchDisk)
open P114 (Ma)

theorem raw_side {d : MarkedD} {g : Geometry} {γ : ℝ} {j : ℕ} {ch : PinchDisk S05.D}
    (hj : rawCut γ d g j = some ch) : ch.side = S05.birthSide d g (S05.rationalPoint j) := by
  obtain ⟨hc, hi, rfl⟩ := P100.raw_iff.1 hj
  rfl

theorem turn_side {ψ : HField} {n : ℕ} {s : Side}
    (he : (loopLayer ψ).label n = s.sign * (2 * lm4)) :
    decide (turn ψ n = -1) = sideNo s := by
  have hl := lm4_pos
  cases s <;> simp [turn, he, Side.sign, sideNo, Side.select, show 0 < 2 * lm4 by linarith,
    show ¬ 0 < -(2 * lm4) by linarith]

theorem old_born_positive_side {d : MarkedD} {ω : Om} {ψ : HField} {g : Geometry}
    (hd : P112.Marks d) (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) (hG : IsTour ψ g) (hdom : LoopDomains ψ) (hdis : DisjointRings ψ)
    {s : Side} {σ : List ℕ} {k : ℕ} (hσ : σ ≠ []) (heven : Even σ.length)
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) {q : ℂ}
    (B : P212.Born d g (Ma d '' V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω))
      (S05.birthTime d g q).toNNReal) : S05.birthSide d g q = sideNo s := by
  obtain ⟨n, hn, he, hlabel⟩ := even_old_met hm hg hp hσ heven ho
  rw [← he] at B
  obtain ⟨j, ⟨a, b, hj, hh⟩, _⟩ := hG.all n hn
  obtain ⟨hloop, hpast, hrim⟩ := parent_tour hd hG hdis hj hn hh
  have hD := parent_loop_domain hd hdom hn.1
  have ht := loop_birth_time hd hG.fine.1 B hD.2.2.1 hloop hpast
    (hD.2.2.2.trans hrim.symm)
  rw [← ht] at hj hh
  rw [P100.side_exc hG.fine hj]
  simpa only [hh.mid] using turn_side hlabel

theorem raw_positive_side {d : MarkedD} {ω : Om} {x : Duo} {g : Geometry}
    (hd : P112.Marks d) (hm : LoopMatch ω x.2) (hg : TreeGeometry ω)
    (hp : TreePockets ω) (hG : IsTour x.2 g) (hdom : LoopDomains x.2)
    (hdis : DisjointRings x.2)
    (hnode : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hl : TreeLines x.1 x.2 ω) {s : Side} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) (heven : Even σ.length) {γ : ℝ} {j : ℕ}
    {ch : PinchDisk S05.D} (hj : rawCut γ d g j = some ch)
    (he : ch.chart '' IGBlueprint.D = Ma d '' v.region) : ch.side = sideNo s := by
  obtain ⟨τ, k, hmatch⟩ := cell_match_forward (hnode s) hm.1 hl hp hv
  obtain ⟨a, ha, hh⟩ := hmatch.chart
  have hr : v.region = V (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := hh.region ha
  obtain ⟨B, _⟩ := raw_born hd hG.fine.1 hj
  rw [he, hr] at B
  rw [raw_side hj]
  exact old_born_positive_side hd hm hg hp hG hdom hdis hmatch.nonempty
    (hmatch.length.symm ▸ heven) hmatch.occupied B

end CriticalFK.P468

#print axioms CriticalFK.P468.raw_positive_side
