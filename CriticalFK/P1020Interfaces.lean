import CriticalFK.P1020Extremal
import CriticalFK.P25Std
import CriticalFK.P201Core

/-! Separate interfaces for conditioning, chart selection, and SLE composition.
All almost-sure assertions are on the displayed sample space. The records
are full records; no passage to a law of arbitrary maps is implicit. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1020
open S10

/-- A fresh constant-boundary field, before conditioning on a success event. -/
structure DiskSample where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  probability : IsProbabilityMeasure P
  U : Window
  bounded : S43.BoundedDisk U
  c : ℝ
  h : Ω → Fld U
  measurable_h : Measurable h
  law_h : P.map h = gffLaw U (fun _ => c)

attribute [instance] DiskSample.mΩ DiskSample.probability

/-- Nonvacuity: the carrier can be the original GFF sample space. -/
def DiskSample.canonical (U : Window) (hU : S43.BoundedDisk U) (c : ℝ) :
    DiskSample where
  Ω := Fld U
  P := gffLaw U (fun _ => c)
  probability := P201.gff_prob hU.2 c
  U := U
  bounded := hU
  c := c
  h := id
  measurable_h := measurable_id
  law_h := Measure.map_id

/-- A fixed fresh parent and its random intersection record. `G` need not
have positive probability. The contained-child case is removed separately
by STAR and compact containment, before attempting a chordal chart. -/
structure MarkedIntersection (D : DiskSample) where
  record : MeasurableSpace D.Ω
  G : Set D.Ω
  E : D.Ω → Window
  e : D.Ω → ℝ
  g : D.Ω → Fld D.U
  v : D.Ω → ℂ → ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  measurable_E : Measurable[record] E
  measurable_e : Measurable[record] e
  full : P801.FullRecordOn (mΩ := D.mΩ) record D.P D.U G D.h g (fun ω => D.U ⊓ E ω)
  mean : ∀ᵐ ω ∂D.P, ω ∈ G →
    Harmonic (points (D.U ⊓ E ω)) (v ω) ∧
    ∀ φ : Test D.U, tsupport φ ⊆ points (D.U ⊓ E ω) →
      g ω φ = ∫ z, v ω z * φ z
  bounds : ∀ᵐ ω ∂D.P, ω ∈ G →
    2 * heightGap ≤ σ * (e ω - D.c) ∧
    ∀ z ∈ points (D.U ⊓ E ω),
      0 ≤ σ * (v ω z - D.c) ∧ σ * (v ω z - D.c) ≤ σ * (e ω - D.c)
  trace : ∀ᵐ ω ∂D.P, ω ∈ G → P801.BoundaryTraceOn D.U (g ω) (E ω) D.U (e ω)
  arc : ∀ᵐ ω ∂D.P, ω ∈ G →
    P801.ProperBoundaryComponent (onSphere D.U) (onSphere (E ω))
  not_contained : ∀ᵐ ω ∂D.P, ω ∈ G → ¬ E ω ≤ D.U

/-- A charted component with nonnegative harmonic excess above ordinary
step data `0, 2λ`. The endpoint condition asks only for a physical contact
of the high side. It does not require an extension over the whole frontier
of the parent or distinct physical endpoints. -/
structure StepRecord (D : DiskSample) where
  record : MeasurableSpace D.Ω
  G : Set D.Ω
  W : D.Ω → Window
  g : D.Ω → Fld D.U
  v : D.Ω → ℂ → ℝ
  chart : D.Ω → ℂ → ℂ
  excess : D.Ω → ℂ → ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  full : P801.FullRecordOn (mΩ := D.mΩ) record D.P D.U G D.h g W
  measurable_chart : Measurable[record] chart
  measurable_excess : Measurable[record] excess
  mean : ∀ᵐ ω ∂D.P, ω ∈ G →
    Harmonic (points (W ω)) (v ω) ∧
    ∀ φ : Test D.U, tsupport φ ⊆ points (W ω) →
      g ω φ = ∫ z, v ω z * φ z
  conformal : ∀ᵐ ω ∂D.P, ω ∈ G →
    IsConformalBijection (chart ω) (points hWin) (points (W ω))
  shift : ∀ᵐ ω ∂D.P, ω ∈ G →
    Harmonic (points hWin) (excess ω) ∧
    ∀ z ∈ H, 0 ≤ excess ω z ∧
      σ * (v ω (chart ω z) - D.c) =
        P25.two 0 (2 * heightGap) z + excess ω z
  endpoint : ∀ᵐ ω ∂D.P, ω ∈ G →
    ∀ N : Set ℂ, IsOpen N → N ⊆ H →
      {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure N →
      (closure (pt '' (chart ω '' N)) ∩ frontier (onSphere D.U)).Nonempty

/-- The output of composing the chordal kernel with the full record.
`B` is the complement of the surviving open side in the parent chart.
Choosing one deterministic point is enough: positive probability of a
nonempty open side gives such a point by a countable dense family. -/
structure SideProbe (D : DiskSample) where
  chart : ℂ → ℂ
  conformal : IsConformalBijection chart (points hWin) (points D.U)
  record : MeasurableSpace D.Ω
  G : Set D.Ω
  B : D.Ω → Set ℂ
  g : D.Ω → HField
  v : D.Ω → ℂ → ℝ
  z : ℂ
  z_inside : 0 < z.im
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  local_set : P25.LSet (mΩ := D.mΩ) record D.P
    (fun ω => P25.fieldH conformal D.c (D.h ω)) B g v
  success : MeasurableSet[record] G
  avoids : ∀ᵐ ω ∂D.P, ω ∈ G → z ∉ B ω
  bound : ∀ᵐ ω ∂D.P, ω ∈ G →
    ∀ y ∈ connectedComponentIn (H \ B ω) z, 2 * heightGap ≤ σ * v ω y
  endpoint : ∀ᵐ ω ∂D.P, ω ∈ G →
    (closure (pt '' (chart '' connectedComponentIn (H \ B ω) z)) ∩
      frontier (onSphere D.U)).Nonempty

/-- The canonical two-valued layer and its union with a supplied local set.
Compactness is required for the whole component of the deterministic
probe point; the mean bound tests the full distribution through the set. -/
structure ComparisonLayer (D : DiskSample) (N : SideProbe D) where
  record : MeasurableSpace D.Ω
  A : D.Ω → Set ℂ
  gA : D.Ω → HField
  gC : D.Ω → HField
  vA : D.Ω → ℂ → ℝ
  vC : D.Ω → ℂ → ℝ
  local_set : P25.LSet (mΩ := D.mΩ) record D.P
    (fun ω => P25.fieldH N.conformal D.c (D.h ω)) A gA vA
  union_set : P25.LSet (mΩ := D.mΩ) (record ⊔ N.record) D.P
    (fun ω => P25.fieldH N.conformal D.c (D.h ω))
    (fun ω => A ω ∪ N.B ω) gC vC
  bounded : @P801.BoundedFullMean D.Ω D.mΩ D.P gA (2 * heightGap)
  avoids : ∀ᵐ ω ∂D.P, N.z ∉ A ω
  values : ∀ᵐ ω ∂D.P, ∀ y ∈ H \ A ω, |vA ω y| ≤ 2 * heightGap
  compact : ∀ᵐ ω ∂D.P,
    closure (pt '' (N.chart '' connectedComponentIn (H \ A ω) N.z)) ⊆ onSphere D.U

/-- Empty success events test the junk branches without assuming a
nonempty contradictory configuration. The full exterior may be revealed. -/
theorem fullRecordOn_empty (D : DiskSample) (W : Window) :
    P801.FullRecordOn D.mΩ D.P D.U ∅ D.h D.h (fun _ => W) where
  le := le_rfl
  hm := D.measurable_h
  gm := D.measurable_h
  om := measurable_const
  success := MeasurableSet.empty
  sub := ae_of_all _ fun _ h => h.elim
  cond E _ hE _ := by
    have he : E = ∅ := subset_empty_iff.mp hE
    simp [he]

def MarkedIntersection.empty (D : DiskSample) : MarkedIntersection D where
  record := D.mΩ
  G := ∅
  E := fun _ => ⊥
  e := fun _ => 0
  g := D.h
  v := fun _ _ => 0
  σ := 1
  sign := Or.inl rfl
  measurable_E := measurable_const
  measurable_e := measurable_const
  full := fullRecordOn_empty D (D.U ⊓ ⊥)
  mean := ae_of_all _ fun _ h => h.elim
  bounds := ae_of_all _ fun _ h => h.elim
  trace := ae_of_all _ fun _ h => h.elim
  arc := ae_of_all _ fun _ h => h.elim
  not_contained := ae_of_all _ fun _ h => h.elim

def StepRecord.empty (D : DiskSample) : StepRecord D where
  record := D.mΩ
  G := ∅
  W := fun _ => ⊥
  g := D.h
  v := fun _ _ => 0
  chart := fun _ z => z
  excess := fun _ _ => 0
  σ := 1
  sign := Or.inl rfl
  full := fullRecordOn_empty D ⊥
  measurable_chart := measurable_const
  measurable_excess := measurable_const
  mean := ae_of_all _ fun _ h => h.elim
  conformal := ae_of_all _ fun _ h => h.elim
  shift := ae_of_all _ fun _ h => h.elim
  endpoint := ae_of_all _ fun _ h => h.elim

end CriticalFK.P1020
