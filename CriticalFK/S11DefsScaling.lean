import CriticalFK.S11DefsEnrichment

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- The same individual input marginals as ComparisonLaw, but the Liouville
fields agree only after subtracting their specified LOCAL constants. No
global comparison of the fields outside U is required. -/
def ShiftedComparisonLaw (d : DepthReader) (K : Set ℂ) (U : Window)
    (p q : Sph) (a : ℕ → ℝ) (P : Measure ComparisonBase) : Prop :=
  IsProbabilityMeasure P ∧ Buffered K U p q ∧
  (∃ κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray,
    ConditionalMarginals U κ ∧ P.map ComparisonBase.scalar =
      (S10.auxiliaryLaw.map (S10.localField U)).bind κ) ∧
  (∀ᵐ b ∂P, (∀ s, RingSeparates (b.scalar s) (b.roots s) p q) ∧
    (∀ s, restrictField U (shift (b.liouville s) (-a s)) =
      restrictField U (shift (b.liouville 0) (-a 0))) ∧
    ∀ s n, Present d b s n → ValidQuantumChart d b s n) ∧
  ∀ s n, CallerBirthMarginal d P s n

/-- `LocalLengthReadouts` with the scale factor, for both clauses. The designated finite
sets are as in `SharedJumps`. -/
def WeylReadouts (d : DepthReader) (w : ComparisonSample)
    (U : Window) (a : ℕ → ℝ) : Prop :=
  (∀ s n r m V arc, Present d w.1 s n → Present d w.1 r m → V ≤ U →
    MeasurableSet arc → SameSideArc (slotCaller d w.1 s n).node.domain
      (slotCaller d w.1 r m).node.domain V arc →
    (localBoundaryMeasure w s n V).restrict arc =
      ENNReal.ofReal (Real.exp (a s - a r)) • (localBoundaryMeasure w r m V).restrict arc) ∧
  ∀ s n j r m k t u v z, MatchedInternalSegments w d s n j r m k t u v z U →
    let B := fullBranch d w s n ((w.2 s n).2 j)
    let C := fullBranch d w r m ((w.2 r m).2 k)
    let f := (w.1.quantum s n).embed
    let g := (w.1.quantum r m).embed
    let scale := Real.exp (a s - a r)
    ∀ F G : Finset (ℝ≥0 × S07.Side),
      SharedJumps B C f g t u v z U F G → SharedJumps C B g f v z t u U G F →
      (∀ side, localIncrement (S07.branchPath B) side t u F =
        scale * localIncrement (S07.branchPath C) side v z G) ∧
      elapsedClock (S07.branchPath B) t u F = scale * elapsedClock (S07.branchPath C) v z G ∧
      (SameFrontier B C f g t v U → F = ∅ → G = ∅ → t < u → ∀ δ : ℝ≥0, δ ≤ z - v →
        B.exploration.lengths.val (t + ⟨scale, (Real.exp_pos _).le⟩ * δ) =
          scale • C.exploration.lengths.val (v + δ))

example (s r : ℕ) : Real.exp ((fun _ : ℕ => (0 : ℝ)) s - 0 * r) = 1 := by simp

end CriticalFK.S11
