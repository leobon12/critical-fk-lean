import CriticalFK.P706Metric
import CriticalFK.P706Coupling

/-! The metric bridge is proved. These separate obligations complete whole-wall
exhaustion; no open obligation is used as a theorem. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P706
open S10
open ST3 (LoopCollection Occurrence occurrenceLoop)

/-- Interface migration, not a new CLE identification theorem. After that repair this is the whole-plane marginal projection of h.1 false
in S10StatementsReconstruction/S10DefsPalm. -/
def Gap1 : Prop :=
  S10.P6_1 → ∃ ν : ProbabilityMeasure LoopCollection,
    S43.IsWholePlaneNestedCLE4 ν ∧
      (preliminaryLaw false).map (fun x : WallSample => unmarked x.2) =
        (ν : Measure LoopCollection)

/-- Fixed poles are avoided by all loops. Apply P618.same_of_invariant
(P618Same.lean) to the affine transformations supplied by MobiusInvariant.
A loop through zero would contain every rational point, contradicting its
simple circle trace; inversion transports zero to the pole. Use
P38.loop_map_trace and P614.toPole_law_invariant's explicit map calculation. -/
def Gap2 : Prop :=
  ∀ ν : ProbabilityMeasure LoopCollection,
    (∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint) →
    MobiusInvariant ν →
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ i : Occurrence Γ,
      pole ∉ (occurrenceLoop i).trace

/-- A fixed point lies in some bounded disk. For a pole-free collection let
C be the closed complement of the union of its bounded open sides. Affine
invariance, P618.compact_shift, and Fubini show that on {0 in C} all rational
points belong to C; closedness then gives C = univ. Nonempty simple loops
exclude that case. Openness gives a positive inner radius. Component and
measurability tools: P39Inside, P170Count, P207ValidRecords. -/
def Gap3 : Prop :=
  ∀ ν : ProbabilityMeasure LoopCollection,
    (∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint) →
    (∀ᵐ Γ ∂(ν : Measure LoopCollection), Nonempty (Occurrence Γ)) →
    (∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ i : Occurrence Γ,
      pole ∉ (occurrenceLoop i).trace) →
    MobiusInvariant ν →
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∃ δ > (0 : ℝ), Encloses Γ δ

/-- Enlarge the inner ball by dilation invariance. First prove null
measurability of Encloses using P170's measurable counting kernel and
P39's component window; inclusion of a compact ball is measurable.
The events at radii 1/(n+1) increase to full measure, and dilation makes
their probabilities equal to that at any fixed positive radius. Include
radius zero by monotonicity. -/
def Gap4 : Prop :=
  ∀ ν : ProbabilityMeasure LoopCollection, MobiusInvariant ν →
    (∀ᵐ Γ ∂(ν : Measure LoopCollection), ∃ δ > (0 : ℝ), Encloses Γ δ) →
    ∀ m : ℕ, ∀ᵐ Γ ∂(ν : Measure LoopCollection), Encloses Γ m

theorem WholeWallExhaustion_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h6 : S10.P6_1) (hw : S43.WholePlane) (hm : S43.WholePlaneMobius) :
    I01.WholeWallExhaustion := by
  obtain ⟨ν, hν, hlaw⟩ := h1 h6
  have hinv : MobiusInvariant ν := hm ν hν
  have hs := (hw.2 ν hν).2.1
  have hn := (hw.2 ν hν).2.2
  exact exhaustion_from_coupling h6 hlaw
    (h4 ν hinv (h3 ν hs hn (h2 ν hs hinv) hinv))

#print axioms WholeWallExhaustion_plan
end CriticalFK.P706
