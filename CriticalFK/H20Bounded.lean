import CriticalFK.H20Plan

/-! H20: the reading of the exterior without tests around the third mark, installed in
`I01.supportedRetained` (K48); the text of `P567.RegionKernels` with this reading, and what the reading still determines. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H20
open I01 P567

/-! Since K48 `compactCoordinate` stands in `I01DefsActualSupport.lean` and is the coordinate of `I01.supportedRetained`; the names here stay. -/
export I01 (compactCoordinate compactCoordinate_exact compactCoordinate_eq)

/-- `I01.supportedRetained`, whose coordinate is `compactCoordinate` since K48. -/
def boundedRetained {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (U : Window)
    (s : S15.Shell) (ω : OrdinaryFieldSample Ω) : RetainedOrdinary U :=
  let V := (fun z : ℂ => s.center + s.radius * z) '' (U : Set ℂ)
  (S15.zoomPair U s.center s.radius 0 (x.field ω.1) ω.2.1,
    ((fun q => (ordinaryProfiles x ξ 0 ω.1).1 (compactCoordinate V q)),
      fun q => (ordinaryProfiles x ξ 0 ω.1).2 (compactCoordinate V q)))

/-- `I01.supportedPair` (K48). -/
def boundedPair {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ)
    (s : S15.Shell) (ω : OrdinaryFieldSample Ω) :
    RetainedOrdinary (innerWindow shellGeometry) × RetainedOrdinary (exteriorWindow shellGeometry) :=
  (boundedRetained x ξ (innerWindow shellGeometry) s ω, boundedRetained x ξ (exteriorWindow shellGeometry) s ω)

/-- Gap 4 with the repaired reading. -/
def RegionKernels {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∀ c, Safe c → ∀ (r : S18.Recipe) (W : Set ℂ) (b : ℝ), RecipeOK r → Plateau r W b → ∀ᵐ F ∂fieldLaw x,
    (ordinaryGivenFields x (S16.changedFields (r.placed (actualShell c)) F)).map
        (fun ω => (boundedPair x ξ (actualShell c) ω, profilesIn x ξ (place (actualShell c) '' W) ω)) =
      ((ordinaryGivenFields x F).map (boundedPair x ξ (actualShell c))).prod
        ((ordinaryGivenFields x (shift F.1 b, F.2)).map (profilesIn x ξ (place (actualShell c) '' W)))

/-- Since K48 the two readings are the same. -/
theorem boundedPair_eq {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : boundedPair x ξ = supportedPair x ξ := rfl

theorem bounded_of_supported {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {U : Window} {s : S15.Shell}
    {ω ω' : OrdinaryFieldSample Ω} (h : supportedRetained x ξ U s ω' = supportedRetained x ξ U s ω) :
    boundedRetained x ξ U s ω' = boundedRetained x ξ U s ω := h

/-- What the users of `supportedPair` need: equal readings give equal lower profiles in every bounded part of the region. -/
theorem lower_of_bounded {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {U : Window} {s : S15.Shell}
    {ω ω' : OrdinaryFieldSample Ω} (h : boundedRetained x ξ U s ω' = boundedRetained x ξ U s ω) (R : ℝ) :
    P569.SameLower x ξ ((fun z : ℂ => s.center + s.radius * z) '' (U : Set ℂ) ∩ Metric.ball 0 R) ω'.1 ω.1 := by
  intro q hq
  have h1 := congrFun (congrArg (fun v => v.2.1) h) q
  change (x.observations ξ 0 ω'.1).lowerProfile (compactCoordinate _ q) =
    (x.observations ξ 0 ω.1).lowerProfile (compactCoordinate _ q) at h1
  rw [compactCoordinate_exact _ q (hq.trans inter_subset_left) (Metric.isBounded_ball.subset (hq.trans inter_subset_right))] at h1
  exact h1.symm

end CriticalFK.H20
