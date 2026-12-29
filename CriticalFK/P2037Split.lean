import CriticalFK.P2037Twin

/-! P2037: the interface between the branches of one disk and the tour: `Split τ`, the times τ i j at which the targets i and j are separated. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open S07 P1862
open S10 (MarkSample heightGap)

/-- **Times of separation.** Before τ i j the branches to i and j agree, at τ i j they do not (one cuts off a piece which the other does not cut off). There the branch i
has a negative jump and j stays on the disk which is cut off (`Stay`); and who stays there with j is separated from j later. -/
structure Split (m : MarkSample) (c : ℝ) (J : Fld dWin) (τ : ℕ → ℕ → ℝ≥0) : Prop where
  pos : ∀ i j, i ≠ j → 0 < τ i j
  life : ∀ i j, i ≠ j → (τ i j : ℝ≥0∞) < (br m c J i).exploration.lifetime
  symm : ∀ i j, τ i j = τ j i
  agree : ∀ i j, i ≠ j → ∀ H < τ i j, AgreeB (br m c J i) (br m c J j) H
  apart : ∀ i j, i ≠ j → ∃ σ, pieceB (br m c J i) σ (τ i j) ≠ pieceB (br m c J j) σ (τ i j)
  stay : ∀ i j, i ≠ j → ∃ σ, IsJump (branchPath (br m c J i)) (τ i j, σ) ∧ sideJump (branchPath (br m c J i)) σ (τ i j) < 0 ∧ Stay m c J i (τ i j, σ) j
  of_stay : ∀ i j e, IsJump (branchPath (br m c J i)) e → Stay m c J i e j → i ≠ j ∧ τ i j = e.1
  later : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → τ i j = τ i k → τ i j < τ j k
  corner : ∀ i, CornerRegular (branchPath (br m c J i))
  disj : ∀ i e e' k k', Piece m c J i e k → Piece m c J i e' k' → e ≠ e' → Disjoint (S10.childDomain k) (S10.childDomain k')
  inside : ∀ i σ q, pieceB (br m c J i) σ q ⊆ Metric.ball 0 1

end CriticalFK.P2037
