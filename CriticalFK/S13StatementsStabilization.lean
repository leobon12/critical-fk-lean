import CriticalFK.S13StatementsProjection

noncomputable section
open MeasureTheory Filter
namespace CriticalFK.S13

/-- Corrected finite-test indexing for L7.15, pp.121–122. Both readings retain
the test coordinate; stabilization is of finite combinatorial decisions only.
Real path and area coordinates converge rather than becoming exactly equal.
from: P5.11, L7.2, predictable canonical birth keys, no jump at an old threshold.
Supersedes the unused L7_15_stabilization draft. -/
def L7_15_stabilization_by_test {Ω Code : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (actualStrict : Ω → ℕ → Prop)
    (finiteRead : ℕ → ℕ → Ω → Code) (limitRead : ℕ → Ω → Code) : Prop :=
  ∀ᵐ ω ∂P, ∀ test, actualStrict ω test →
    ∀ᶠ n in atTop, finiteRead n test ω = limitRead test ω

/-- L7.15-birth-keys, p.122. Compatible rediscoveries reuse their canonical
birth key; conflicting hypothetical starts use distinct keys. The event of a
fresh query is measurable BEFORE revealing that key's seed.
from: finite S08 operations; S11 canonical caller/birth/source definitions.
The supplied past excludes the seed at k, not merely its displayed value. -/
def L7_15_birth_keys {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (pastWithoutSeed : ℕ → MeasurableSpace Ω) (key : ℕ → Ω → ℕ)
    (freshQuery : ℕ → Ω → Prop) (sameBirth conflicting : Ω → ℕ → ℕ → Prop) : Prop :=
  (∀ query k, MeasurableSet[pastWithoutSeed k]
    {ω | freshQuery query ω ∧ key query ω = k}) ∧
  ∀ᵐ ω ∂P, ∀ i j,
    (sameBirth ω i j → key i ω = key j ω) ∧
    (conflicting ω i j → key i ω ≠ key j ω)

/-- L7.15-projector-exists, pp.121–123. One jointly Borel local projector
recovers the ACTUAL S12 continuation tree from that block's augmented payload
and incoming instruction, with all volumes retained. No other payload is an
argument. from: L7.15-stabilization-by-test, L7.15-birth-keys, P5.17. -/
def L7_15_projector_exists {Ω U I : Type} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace I]
    (P : Measure Ω) (payload : Ω → U) (entry : Ω → I)
    (actualContinuation : Ω → S12.PrimaryInput) : Prop :=
  ∃ g : U × I → S12.PrimaryInput, Measurable g ∧
    ∀ᵐ ω ∂P, g (payload ω, entry ω) = actualContinuation ω

end CriticalFK.S13
