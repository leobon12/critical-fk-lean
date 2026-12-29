import CriticalFK.K13Tests
import CriticalFK.K14Shown

/-! K15: **the one statement from which the producers of surfaces get the clause of K13**: `H18.RealizedExists`, moved here from `H18Joint.lean`, below `P1637.bare_of`, which needs it now.
Its proof is the plan P1854. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.H18
open I01 S48 P1637

/-- **New text of `K13.RealizedExists`** (test (B), `K13.Gap2`): ONE embedding K with exploration and exact law. -/
def RealizedExists : Prop :=
  ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (T : TreeSpace Ω)
    (Φ : FanSpace T Z) (K : Kernel (Core Z) EmbeddedPart),
    IsDiskTree T ∧ IsFan Φ ∧ Φ.start = none ∧ IsEmbedding Φ K ∧ P1816.MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd) ∧
      K13.HasExploration (K13.builtLaw Φ K)

end CriticalFK.H18
