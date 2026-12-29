import CriticalFK.S10DefsLayers

/-! P25: two-valued local sets of the Dirichlet Gaussian free field (X-two-values).

Source: Aru, Sepulveda, Werner, arXiv 1603.03362, Proposition 2; use in the paper: p. 86, p. 92.
The words (`TwoValuedCoupling`, `TwoValuedMap`, `Layer`, `cell`) are those of S10. The coupling
tests THROUGH the closed set, so thinness is part of it, and `IsConnected (trace ∪ Uᶜ)` excludes
polar additions. `λ = heightGap = π/2`. Domains: bounded simply connected plane domains, with no
condition on the boundary. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint CriticalFK.S10
namespace CriticalFK.P25

/-- A bounded simply connected plane domain (nonempty, connected, conformal to the disc). -/
def BoundedDisk (U : Window) : Prop :=
  (∃ f, IsUniformization f disc (onSphere U)) ∧ Bornology.IsBounded (points U)

/-- The four pairs of offsets which the paper uses, in units of `λ`. -/
def IsPaperPair (a b : ℝ) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)

/-! The facts about these objects are proved in other files: existence
`P25.exists_twoValuedMap` and `P25.four_cases` (`P25Exist`), uniqueness `P25.unique` and monotonicity `P25.monotone`
(`P25Unique`), neighbouring cells `P25.neighbours` (`P25NbC`), Jordan domains `P25.jordan` (`P25JoFin`). -/

end CriticalFK.P25
