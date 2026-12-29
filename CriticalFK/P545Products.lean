import CriticalFK.P545Transfer

/-! P545: `I01.OrdinaryProfileProducts_actual` from `P8_7_actual` and `OrdinarySurfaceCompanion`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

/-- The two passage profiles of all tests supported in K. -/
def readK (K : Set ℂ) (p : PassageProfiles) : ℕ → ℝ≥0∞ × ℝ≥0∞ :=
  fun j => (p.1 (supportCoordinate K j),p.2 (supportCoordinate K j))

theorem readK_measurable (K : Set ℂ) : Measurable (readK K) := by unfold readK; fun_prop

theorem output_eq {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (b : ℕ) :
    (supportedOrdinaryExperiment x ξ i).output b =
      fun ω => readK (protectedBall b) (ordinaryProfiles x ξ i ω.1) := rfl

def costOf (v : SurfaceProfiles) : ℕ → ℝ≥0∞ × ℝ≥0∞ := fun j => (v 0 j).1

theorem costOf_measurable : Measurable costOf := by unfold costOf; fun_prop

theorem readK_passOf (K : Set ℂ) (v : SurfaceProfiles) : readK K (passOf v) = costOf (restrictProfiles K v) := rfl

/-- All balls at once. -/
def ballRead (p : PassageProfiles) : ℕ → ℕ → ℝ≥0∞ × ℝ≥0∞ := fun b => readK (protectedBall b) p

theorem ballRead_measurable : Measurable ballRead := Measurable.of_eval fun b => readK_measurable (protectedBall b)

theorem ballRead_restrict (s : Finset ℕ) (v : SurfaceProfiles) :
    s.restrict (ballRead (passOf v)) = (fun (w : SurfaceProfiles) (b : s) => costOf (restrictProfiles (protectedBall b) w))
      (restrictProfiles (⋃ b ∈ s, protectedBall b) v) := by
  funext b
  exact congrArg costOf (P704.restrictProfiles_comp (subset_biUnion_of_mem (u := fun b => protectedBall b) b.2) v).symm

section
variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ}

/-- P8.7 on the surface: the kernel of the tests in K is a function of the fields. -/
theorem Carrier.free (c : Carrier x ξ i) (h : P8_7_actual) (hi : FieldInputMeasurable) [IsFiniteMeasure c.law]
    {K : Set ℂ} (hK : IsCompact K) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {g : SurfaceProfiles → Y} (hg : Measurable g) :
    ∀ᵐ s ∂c.law, condDistrib (fun s => g (restrictProfiles K (c.profiles s))) c.input c.law (c.input s) =
      condDistrib (fun s => g (restrictProfiles K (c.profiles s))) c.fields c.law (c.fields s) := by
  have : IsFiniteMeasure (surfaceLaw .marks c.surface) := ‹IsFiniteMeasure c.law›
  have h1 := (h .free _ c.surface c.units c.isSurface c.shared c.positive c.limits .marks (by decide)).1 K hK
  exact condDistrib_push ((P704.restrictProfiles_measurable K).comp c.profiles_measurable).aemeasurable
    (c.input_aem hi) (c.fields_aem hi) hg h1

theorem Carrier.free_balls (c : Carrier x ξ i) (h : P8_7_actual) (hi : FieldInputMeasurable) [IsFiniteMeasure c.law] :
    ∀ᵐ s ∂c.law, condDistrib (fun s => ballRead (passOf (c.profiles s))) c.input c.law (c.input s) =
      condDistrib (fun s => ballRead (passOf (c.profiles s))) c.fields c.law (c.fields s) := by
  refine condDistrib_eq_of_finite (Z := fun a => ballRead (passOf (c.profiles a))) (ballRead_measurable.comp (passOf_measurable.comp c.profiles_measurable)).aemeasurable
    (c.input_aem hi) (c.fields_aem hi) fun s => ?_
  rw [show (fun a => s.restrict (ballRead (passOf (c.profiles a)))) = _ from funext fun a => ballRead_restrict s _]
  exact c.free h hi (s.isCompact_biUnion fun b _ => P704.protectedBall_compact b)
    (g := fun (w : SurfaceProfiles) (b : s) => costOf (restrictProfiles (protectedBall b) w))
    (Measurable.of_eval fun b => costOf_measurable.comp (P704.restrictProfiles_measurable _))

theorem Carrier.products (c : Carrier x ξ i) (h : P8_7_actual) (hi : FieldInputMeasurable) [IsFiniteMeasure c.law] :
    S16.ProductsGiven c.law c.fields (fun s => ballRead (passOf (c.profiles s))) disjointProtectedBalls := by
  have : IsFiniteMeasure (surfaceLaw .marks c.surface) := ‹IsFiniteMeasure c.law›
  have h1 := (h .free _ c.surface c.units c.isSurface c.shared c.positive c.limits .marks (by decide)).2
  exact products_push (Z := fun s i => restrictProfiles (protectedBall i) (c.profiles s))
    (Measurable.of_eval fun i => (P704.restrictProfiles_measurable _).comp c.profiles_measurable).aemeasurable
    (c.fields_aem hi) costOf_measurable h1

end

theorem fieldInputs (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) : FieldInputMeasurable :=
  P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hS hU)

theorem OrdinaryProfileProducts_actual_of (hS : CriticalFK.S02.CLE4SphereLaw) (hU : CriticalFK.S10.U6_1b)
    (hc : CriticalFK.I01.OrdinarySurfaceCompanion) (h : CriticalFK.I01.P8_7_actual) :
    CriticalFK.I01.OrdinaryProfileProducts_actual := by
  intro Ω _ x ξ i E hp
  have hx := x.property.1
  have hi := fieldInputs hS hU
  obtain ⟨c⟩ := carrier_exists hc (P513.FieldCompanionExtension_of hS hU) hx ξ i
  have := c.prob hi
  have : IsProbabilityMeasure (ordinaryFieldLaw x.val) := hp
  have h1 := c.kernel_eq hx hi ballRead_measurable (c.free_balls h hi)
  have h2 := (c.fields_ac hx hi).ae_le (c.products h hi)
  change ∀ᵐ f ∂(ordinaryFieldLaw x.val).map (ordinaryFields x.val), _
  filter_upwards [h1, h2] with f a b s hs A hA
  have := b s hs A hA
  rw [← a] at this
  exact this

end CriticalFK.P545

#print axioms CriticalFK.P545.OrdinaryProfileProducts_actual_of
