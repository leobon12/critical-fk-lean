import CriticalFK.P1081Counting
import CriticalFK.P206SideDomains
import CriticalFK.P1020Interfaces

/-! Interfaces separating intensity locality, full intersection records,
and spherical chart analysis. These definitions assert no open result. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1081
open S10 P801

/-- Count occurrences using the supplied disintegration, not the selected
`wallKernel`. The original system remains available in `pairCampbell`. -/
def countedKernel (K : Kernel AuxiliaryField WallSystem) :
    Kernel AuxiliaryField S10.Wall :=
  Kernel.sum fun n => (K.restrict (P203.measurableSet_wallSlot n)).map
    (fun S => selectedWall S n)

/-- Whole-loop intensity locality, including the stored side and level.
This is an intensity identity, not determination of the wall system. -/
def LoopLocality (K : Kernel AuxiliaryField WallSystem) : Prop :=
  ∀ U : Window, ∃ A : Kernel (LocalAuxiliaryField U) S10.Wall,
    ∀ᵐ J ∂auxiliaryLaw,
      (countedKernel K J).restrict {W | W.loop.trace ⊆ onSphere U} =
        A (localField U J)

/-- A fresh field in either physical side of a valid wall. Its full law
is retained before any success event is selected. The side can contain
the coordinate pole; the physical side is never replaced by `onSphere U`. -/
structure SphereSample where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  probability : IsProbabilityMeasure P
  wall : S10.Wall
  valid : wall.Valid
  side : Side
  c : ℝ
  h : Ω → Fld (sideWindow wall side)
  measurable_h : Measurable h
  law_h : P.map h = gffLaw (sideWindow wall side) (fun _ => c)

attribute [instance] SphereSample.mΩ SphereSample.probability

abbrev SphereSample.U (D : SphereSample) : Window := sideWindow D.wall D.side
def SphereSample.Q (D : SphereSample) : Set ST3.Sphere := D.wall.side D.side

/-- Once the parent has been moved off the pole, its field data already
give the bounded-parent sample required by P1020's analytic interfaces. -/
def SphereSample.asDisk (D : SphereSample) (hb : S43.BoundedDisk D.U) :
    P1020.DiskSample where
  Ω := D.Ω
  P := D.P
  probability := D.probability
  U := D.U
  bounded := hb
  c := D.c
  h := D.h
  measurable_h := D.measurable_h
  law_h := D.law_h

/-- A genuine fresh-field witness for every valid wall and either side. -/
def SphereSample.canonical (W : S10.Wall) (hv : W.Valid) (s : Side) (c : ℝ) :
    SphereSample where
  Ω := Fld (sideWindow W s)
  P := gffLaw (sideWindow W s) (fun _ => c)
  probability := Lib.N25_2.isProbabilityMeasure_gffLaw (P206.side_admissible hv s)
    ((locallyIntegrable_const _).locallyIntegrableOn _)
  wall := W
  valid := hv
  side := s
  c := c
  h := id
  measurable_h := measurable_id
  law_h := Measure.map_id

/-- The same sleeve trace as P801.BoundaryTraceOn, with physical spherical
sides rather than a planar image that deletes the pole. -/
def PhysicalBoundaryTrace (U : Window) (g : Fld U)
    (E Q : Set ST3.Sphere) (e : ℝ) : Prop :=
  ∀ f : SphereMap, Extended f disc E → InjOn f (closure disc) →
    ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      (∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ Q) →
      Tendsto (fun n => g (transportedSleeve U f θ n ψ)) atTop
        (𝓝 (e * ∫ t, ψ t))

/-- A full intersection record with a fresh parent marginal. The second
wall is observed, not given a falsely fresh law after double conditioning.
The complete parent field is included on failure. The full-circle,
one-physical-contact case is included in `arc`. -/
structure SphereIntersection (D : SphereSample) where
  record : MeasurableSpace D.Ω
  G : Set D.Ω
  other : D.Ω → S10.Wall
  side : Side
  e : D.Ω → ℝ
  g : D.Ω → Fld D.U
  v : D.Ω → ℂ → ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  measurable_other : Measurable[record] other
  measurable_e : Measurable[record] e
  full : FullRecordOn (mΩ := D.mΩ) record D.P D.U G D.h g
    (fun ω => D.U ⊓ sideWindow (other ω) side)
  failure_record : Measurable[record] (fun ω => if ω ∈ G then 0 else D.h ω)
  valid : ∀ᵐ ω ∂D.P, ω ∈ G → (other ω).Valid
  mean : ∀ᵐ ω ∂D.P, ω ∈ G →
    Harmonic (points (D.U ⊓ sideWindow (other ω) side)) (v ω) ∧
    ∀ φ : Test D.U,
      tsupport φ ⊆ points (D.U ⊓ sideWindow (other ω) side) →
      g ω φ = ∫ z, v ω z * φ z
  bounds : ∀ᵐ ω ∂D.P, ω ∈ G →
    2 * heightGap ≤ σ * (e ω - D.c) ∧
    ∀ z ∈ points (D.U ⊓ sideWindow (other ω) side),
      0 ≤ σ * (v ω z - D.c) ∧ σ * (v ω z - D.c) ≤ σ * (e ω - D.c)
  trace : ∀ᵐ ω ∂D.P, ω ∈ G →
    PhysicalBoundaryTrace D.U (g ω) ((other ω).side side) D.Q (e ω)
  arc : ∀ᵐ ω ∂D.P, ω ∈ G →
    ProperBoundaryComponent D.Q ((other ω).side side)
  not_contained : ∀ᵐ ω ∂D.P, ω ∈ G → ¬ (other ω).side side ⊆ D.Q

/-- Empty success is a witness, with the original fresh marginal and the
whole parent field retained on failure. Positivity is a separate obligation. -/
def SphereIntersection.empty (D : SphereSample) : SphereIntersection D where
  record := D.mΩ
  G := ∅
  other := fun _ => D.wall
  side := D.side
  e := fun _ => D.c
  g := D.h
  v := fun _ _ => 0
  σ := 1
  sign := Or.inl rfl
  measurable_other := measurable_const
  measurable_e := measurable_const
  full := {
    le := le_rfl
    hm := D.measurable_h
    gm := D.measurable_h
    om := measurable_const
    success := MeasurableSet.empty
    sub := ae_of_all _ fun _ h => h.elim
    cond := by
      intro E _ hE φ
      have he : E = ∅ := subset_empty_iff.mp hE
      simp [he] }
  failure_record := by simpa using D.measurable_h
  valid := ae_of_all _ fun _ h => h.elim
  mean := ae_of_all _ fun _ h => h.elim
  bounds := ae_of_all _ fun _ h => h.elim
  trace := ae_of_all _ fun _ h => h.elim
  arc := ae_of_all _ fun _ h => h.elim
  not_contained := ae_of_all _ fun _ h => h.elim

end CriticalFK.P1081
