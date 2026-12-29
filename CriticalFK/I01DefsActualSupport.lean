import CriticalFK.I01DefsOrdinaryKernels

/-! Supports of the regularized profiles (task I02). `testFootprint q` is the closure of the UNION of
the buffers; the buffer k = 0 has slack 1 on a sphere of diameter 2, so no small test fits into a small
ball. The profiles are suprema over k of increasing values, hence they only read the INTERSECTION of the
buffers. All adapters of Sections 8 and 9 in the files `I01...Actual...` use this support. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- The closed spatial support of test q after removal of the buffer. -/
def testSupport (q : ℕ) : Set ℂ := ⋂ k : ℕ, closure (pt ⁻¹' (tests q k).confinement)

theorem testSupport_subset_footprint (q : ℕ) : testSupport q ⊆ testFootprint q :=
  (iInter_subset _ 0).trans (closure_mono (subset_iUnion (fun k => pt ⁻¹' (tests q k).confinement) 0))

/-- Tests whose support is not in V are replaced by the empty test. -/
def supportCoordinate (V : Set ℂ) (q : ℕ) : ℕ :=
  if testSupport q ⊆ V then q else emptyTestIndex

theorem supportCoordinate_exact (V : Set ℂ) (q : ℕ) (h : testSupport q ⊆ V) :
    supportCoordinate V q = q := by simp [supportCoordinate, h]

/-- Every test that the older reader retained is retained by the repaired one. -/
theorem supportCoordinate_of_footprint (V : Set ℂ) (q : ℕ) (h : testFootprint q ⊆ V) :
    supportCoordinate V q = regionCoordinate V q := by
  rw [supportCoordinate_exact V q ((testSupport_subset_footprint q).trans h),
    regionCoordinate_exact V q h]

/-- Tests with bounded support in V; all others are replaced by the empty test. Tests around ∞ (the third mark) have no
finite reading in the steps of Section 8. -/
def compactCoordinate (V : Set ℂ) (q : ℕ) : ℕ :=
  if testSupport q ⊆ V ∧ Bornology.IsBounded (testSupport q) then q else emptyTestIndex

theorem compactCoordinate_exact (V : Set ℂ) (q : ℕ) (h : testSupport q ⊆ V) (hb : Bornology.IsBounded (testSupport q)) :
    compactCoordinate V q = q := ite_eq_left ⟨h, hb⟩

/-- In a bounded window (the hole, a compartment) nothing changes. -/
theorem compactCoordinate_eq {V : Set ℂ} (hV : Bornology.IsBounded V) : compactCoordinate V = supportCoordinate V := by
  funext q
  by_cases h : testSupport q ⊆ V
  · rw [compactCoordinate_exact V q h (hV.subset h), supportCoordinate_exact V q h]
  · simp [compactCoordinate, supportCoordinate, h]

/-- L8.8's experiment on the actual exact-area maps, with the repaired supports. -/
def supportedExperiment {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (T : ℕ → ℝ) (h : HasFieldCompanion x) : S16.FieldKernelExperiment Ω (fun _ => WalkCode) :=
  { fieldExperiment x T h with coordinate := fun b => supportCoordinate (protectedBall b) }

/-- L8.8's experiment on the actual ordinary maps at offset i, with the repaired supports. -/
def supportedOrdinaryExperiment {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (i : ℤ) : S16.FieldKernelExperiment (OrdinaryFieldSample Ω) (fun _ => WalkCode) :=
  { ordinaryFieldExperiment x ξ i with coordinate := fun b => supportCoordinate (protectedBall b) }

/-- Both fields in shell coordinates and every profile with BOUNDED support in the placed window, offset zero. -/
def supportedRetained {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (U : Window)
    (s : S15.Shell) (ω : OrdinaryFieldSample Ω) : RetainedOrdinary U :=
  let V := (fun z : ℂ => s.center + s.radius * z) '' (U : Set ℂ)
  (S15.zoomPair U s.center s.radius 0 (x.field ω.1) ω.2.1,
    ((fun q => (ordinaryProfiles x ξ 0 ω.1).1 (compactCoordinate V q)),
      fun q => (ordinaryProfiles x ξ 0 ω.1).2 (compactCoordinate V q)))

/-- The central hole and the exterior of the enlarged disk, the two regions kept by a modification. -/
def supportedPair {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ)
    (s : S15.Shell) (ω : OrdinaryFieldSample Ω) :
    RetainedOrdinary (innerWindow shellGeometry) × RetainedOrdinary (exteriorWindow shellGeometry) :=
  (supportedRetained x ξ (innerWindow shellGeometry) s ω,
    supportedRetained x ξ (exteriorWindow shellGeometry) s ω)

end CriticalFK.I01
