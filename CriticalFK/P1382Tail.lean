import CriticalFK.P1382Clauses

/-! P1382: "from some stage on the stage lies in S c j" passes from x to every recoupling which follows the tail events. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1382
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Finite map and chart of a stage, without the limit sphere. -/
abbrev StagePart := PalmSample × ChartPair

def partOf (s : RawStage) : StagePart := (s.1,s.2.1)

theorem measurable_partOf : @Measurable _ _ _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) partOf := by
  let _ : MeasurableSpace SphereContinuous := borel _
  exact measurable_fst.prodMk measurable_snd.fst

/-- The event c: from some stage on the finite map with its chart lies in S c j. -/
def tailEvents (x : RawSurfaceData Ω) (S : ℕ → ℕ → Set StagePart) : Events Ω where
  stage c i := partOf ⁻¹' S c i
  limit c := {ω | ∀ᶠ j in atTop, partOf (rawStage x j ω) ∈ S c j}
  count j := j

theorem tailEvents_valid {x : RawSurfaceData Ω} (hx : ∀ j, Measurable (rawStage x j)) {S : ℕ → ℕ → Set StagePart}
    (hS : ∀ c i, @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) (S c i)) :
    (tailEvents x S).Valid x := by
  intro c
  have h : ∀ i, MeasurableSet (partOf ⁻¹' S c i) := fun i => measurable_partOf (hS c i)
  refine ⟨h, ?_, Eventually.of_forall fun ω hω => hω⟩
  have e : (tailEvents x S).limit c = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j), rawStage x j ⁻¹' (partOf ⁻¹' S c j) := by
    ext ω
    simp [tailEvents, eventually_atTop]
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hx j (h j)

/-- **Transfer of tails**: one null set for all tests, one limit sample. -/
theorem tail_transfer {x : RawSurfaceData Ω} {S : ℕ → ℕ → Set StagePart} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x (tailEvents x S) y r) :
    ∃ π : Ω' → Ω, Measurable π ∧ y.primary.law.map π = x.primary.law ∧
      (∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧
        y.height ω = x.height (π ω)) ∧
      ∀ᵐ ω ∂y.primary.law, ∀ c, (∀ᶠ j in atTop, partOf (rawStage x j (π ω)) ∈ S c j) →
        ∀ᶠ j in atTop, partOf (rawStage y j ω) ∈ S c (r j) := by
  obtain ⟨π, Z, a1, a2, a3, -, a5⟩ := h.ae fun c => eventually_ge_atTop c
  refine ⟨π, a1, a2, a3, a5.mono fun ω h1 c h2 => (h1.2 c).mono fun j h3 => ?_⟩
  have h4 : partOf (Z j ω).1 = partOf (rawStage y j ω) := Prod.ext (h1.1 j).1 (h1.1 j).2
  exact h4 ▸ h3.2 h2

/-- What holds almost surely at every stage of x holds almost surely at every stage of y. -/
theorem every_stage {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x e y r) {A : ℕ → Set StagePart}
    (hA : ∀ i, @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) (A i))
    (hx : ∀ i, ∀ᵐ ω ∂x.primary.law, partOf (rawStage x i ω) ∈ A i) :
    ∀ᵐ ω ∂y.primary.law, ∀ j, partOf (rawStage y j ω) ∈ A (r j) := by
  obtain ⟨-, -, -, π, Z, -, -, -, a4, a5, -⟩ := h
  have h1 : ∀ᵐ ω ∂y.primary.law, ∀ j, partOf (Z j ω).1 ∈ A (r j) := ae_all_iff.2 fun j => by
    have hM : MeasurableSet {p : RawStage × Bits | partOf p.1 ∈ A (r j)} :=
      measurable_fst (measurable_partOf (hA (r j)))
    have h2 := (ae_map_iff (a4 j).2.2.1.aemeasurable hM).2 (hx (r j))
    rw [← (a4 j).2.2.2] at h2
    exact (ae_map_iff (a4 j).2.1.aemeasurable hM).1 h2
  filter_upwards [a5, h1] with ω h2 h3 j
  have h4 : partOf (Z j ω).1 = partOf (rawStage y j ω) := Prod.ext (h2 j).1 (h2 j).2
  exact h4 ▸ h3 j

/-- Almost sure statements about x hold at the limit sample of y. -/
theorem ae_limit {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {π : Ω' → Ω} (h1 : Measurable π)
    (h2 : y.primary.law.map π = x.primary.law) {p : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, p ω) :
    ∀ᵐ ω ∂y.primary.law, p (π ω) := ae_of_ae_map h1.aemeasurable (h2 ▸ h)

/-- Convergence in a second countable regular space, read by tails of the basis sets. -/
theorem tendsto_transfer {X : Type*} [TopologicalSpace X] {b : Set (Set X)}
    (hb : TopologicalSpace.IsTopologicalBasis b) {u v : ℕ → X} {l : X} (hu : Tendsto u atTop (𝓝 l))
    (h : ∀ U ∈ b, (∀ᶠ j in atTop, u j ∈ U) → ∀ᶠ j in atTop, v j ∈ U) : Tendsto v atTop (𝓝 l) :=
  hb.nhds_hasBasis.tendsto_right_iff.2 fun U hU =>
    h U hU.1 (hu ((hb.isOpen hU.1).mem_nhds hU.2))

end CriticalFK.P1382
