import CriticalFK.P468BeadMatch
import CriticalFK.P468TreeCells

/-! Matching the old-side disk at every nonempty bead address. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open S44 P25 MoT.S16RB IGBlueprint.Lib

theorem mulChart_image_half {a : ℝ} (ha : 0 < a) : mulChart (a : ℂ) '' H = H := by
  apply Subset.antisymm
  · exact image_subset_iff.2 (conf_mul_half ha).maps
  · intro z hz
    refine ⟨mulChart ((a⁻¹ : ℝ) : ℂ) z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩
    change (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

theorem ChartMatch.region {F G : SphereMap} {a : ℝ} (ha : 0 < a)
    (h : ChartMatch F G a) : V F = V G := by
  calc
    V F = (localCoord G ∘ mulChart (a : ℂ)) '' H := image_congr h.coord
    _ = V G := by rw [image_comp, mulChart_image_half ha]; rfl

theorem cell_eq_piece {s : Side} {x : Duo} {σ : List ℕ} (hσ : σ ≠ [])
    {v w : Node} (hv : bead s x σ = some v) (hg : GoodNode s σ.length v)
    {k : ℕ} (hw : v.piece s s.opp (nodeLine s σ.length v.duo.2) k = some w) :
    S44.cell s x σ = some w := by
  have hk : (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := by rw [hw]; rfl
  have hex : ∃ j, (v.piece s s.opp (nodeLine s σ.length v.duo.2) j).isSome := ⟨k, hk⟩
  have hn : σ.length ≠ 0 := fun he => hσ (List.length_eq_zero_iff.mp he)
  have hu := hg.one hn
  rw [S44.cell, ite_eq_right hσ, hv, Option.bind_some, dif_pos hex]
  rw [hu.unique (Nat.find_spec hex) hk]
  exact hw

structure CellMatch (s : Side) (ω : Om) (σ τ : List ℕ) (j : ℕ) (v : Node) : Prop where
  nonempty : τ ≠ []
  length : σ.length = τ.length
  occupied : ω ∈ cuttingTree.ex ((s, j) :: beadAddress s τ)
  chart : ∃ a : ℝ, 0 < a ∧ ChartMatch v.chart (cuttingTree.ch ((s, j) :: beadAddress s τ) ω) a

theorem cell_match_forward {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hroot : line x.2 = ω []) (hl : TreeLines x.1 x.2 ω) (hp : TreePockets ω)
    {σ : List ℕ} {w : Node} (hw : S44.cell s x σ = some w) :
    ∃ τ j, CellMatch s ω σ τ j w := by
  obtain ⟨hσ, v, k, hv, hvw⟩ := cell_entry hw
  obtain ⟨τ, hm⟩ := bead_match_forward hg hroot hl hp hv
  obtain ⟨a, ha, hc, hz⟩ := hm.chart
  have hline := hm.line hg hroot hl hv ha hc hz
  rw [hline] at hvw
  obtain ⟨j, b, hj, hb, hh⟩ := matched_piece_forward (hp s τ).1
    ((hp s τ).2 s) ha hc hvw
  refine ⟨τ, j, ⟨fun he => hσ (hm.empty_iff.2 he), hm.length, ?_, b, hb, ?_⟩⟩
  · change ω ∈ cuttingTree.ex (beadAddress s τ) ∧ _
    rw [bead_split_ok]
    exact ⟨hm.occupied, hj⟩
  · simpa only [Tr.ch, bead_split_kid] using hh

theorem cell_match_backward {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hroot : line x.2 = ω []) (hl : TreeLines x.1 x.2 ω)
    {τ : List ℕ} (hτ : τ ≠ []) {j : ℕ}
    (hj : ω ∈ cuttingTree.ex ((s, j) :: beadAddress s τ)) :
    ∃ σ w, S44.cell s x σ = some w ∧ CellMatch s ω σ τ j w := by
  obtain ⟨σ, v, hv, hm⟩ := bead_match_backward hg hroot hl hj.1
  obtain ⟨a, ha, hc, hz⟩ := hm.chart
  have hline := hm.line hg hroot hl hv ha hc hz
  have hn := hg σ v hv
  have hd := hn.old
  have hcut := hn.cut
  rw [hline] at hd hcut
  have hj' := hj.2
  rw [bead_split_ok] at hj'
  obtain ⟨k, w, b, hw, hb, hh⟩ := matched_piece_backward ha hc hcut hd hj'
  rw [← hline] at hw
  refine ⟨σ, w, cell_eq_piece (fun he => hτ (hm.empty_iff.1 he)) hv hn hw,
    ⟨hτ, hm.length, hj, _, hb, ?_⟩⟩
  simpa only [Tr.ch, bead_split_kid] using hh

theorem CellMatch.even_cell {φ : ℂ → ℂ} {U : Window}
    (hφ : SupercriticalConformalCovariance.IsConformalBijection φ (points hWin) (points U))
    {s : Side} {ω : Om} {σ τ : List ℕ} {j : ℕ} {v : Node}
    (hm : CellMatch s ω σ τ j v) (he : Even σ.length) (c : ℝ) :
    ∃ n, S10.CellIndex U (mkL U φ c (cuttingTree.rg (cuttingInterior 0) ω)
      (cuttingTree.vf (cuttingInterior 0) ω)) n ∧
      points (S10.cell U (mkL U φ c (cuttingTree.rg (cuttingInterior 0) ω)
        (cuttingTree.vf (cuttingInterior 0) ω)) n) = φ '' v.region ∧
      (mkL U φ c (cuttingTree.rg (cuttingInterior 0) ω)
        (cuttingTree.vf (cuttingInterior 0) ω)).label n = c + s.sign * (2 * lm4) := by
  obtain ⟨a, ha, hc⟩ := hm.chart
  have hreg : v.region = V (cuttingTree.ch ((s, j) :: beadAddress s τ) ω) := hc.region ha
  rw [hm.length] at he
  simpa only [hreg] using even_old_layer_cell hφ ω c s hm.nonempty he j hm.occupied

end CriticalFK.P468

#print axioms CriticalFK.P468.cell_match_forward
#print axioms CriticalFK.P468.cell_match_backward
#print axioms CriticalFK.P468.CellMatch.even_cell
