import CriticalFK.I01DefsExtraction
import CriticalFK.S10DefsPalm

/-! The imaginary field is coupled to the very CLE in the spatial extraction.
Its law and its incidence with that CLE are explicit extraction obligations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.I01

/-- This joint law uses the existing real sphere and preliminary CLE/field
coupling. In particular the imaginary field is independent of the real sphere,
but it is not independent of the CLE supplied by that coupling. -/
def sphereFieldLaw : Measure (ST2.State × S10.WallSample) :=
  (ST2.Pcrit : Measure ST2.State).prod (S10.preliminaryLaw false)

/-- Conditional extension of the fixed sphere/CLE marginal. -/
def FieldCompanionKernelSpec
    (K : Kernel (ST2.State × ST3.LoopCollection) S10.WallSample) : Prop :=
  IsMarkovKernel K ∧
  ((ST2.Pcrit : Measure ST2.State).prod
    (ST3.cle4Law : Measure ST3.LoopCollection)) ⊗ₘ K =
  sphereFieldLaw.map (fun z => ((z.1,S10.unmarked z.2.2),z.2))

def fieldCompanionKernel : Kernel (ST2.State × ST3.LoopCollection) S10.WallSample :=
  if h : ∃ K, FieldCompanionKernelSpec K then h.choose else 0

/-- All finite maps, original tapes and actual comparison coordinates remain
in the conditioning input (compact-open Borel maps). The extension cannot use their costs to choose the added field. -/
def fieldPast {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (ω : Ω) :
    S09.SphereSample × (ℕ → Σ k : ℕ, FiniteSample k) ×
      (ℕ → C(ST1.Sphere,ST1.Sphere)) :=
  (x.limit ω,(fun j => ⟨x.index j,x.finite j ω⟩),
    fun j => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩)

/-- The full joint identity specifies conditional sampling over the original
extraction. Marginal compatibility alone would permit the added imaginary
field to encode finite graph information. -/
def IsFieldCompanion {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (J : Ω → S10.AuxiliaryField) (walls : Ω → S10.WallSystem) : Prop :=
  Measurable J ∧ Measurable walls ∧
  x.law.map (fun ω => (x.state ω, J ω, walls ω)) = sphereFieldLaw ∧
  (∀ᵐ ω ∂x.law, S10.Enumerates (walls ω) (x.loops ω)) ∧
  x.law.map (fun ω => (fieldPast x ω,J ω,walls ω)) =
    x.law.bind (fun ω => (fieldCompanionKernel (x.target ω)).map
      (fun w => (fieldPast x ω,w)))

def HasFieldCompanion {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) : Prop :=
  ∃ J walls, IsFieldCompanion x J walls

/-- Total choice of an existing companion; the proof argument records which
common extraction supplies it. No unverified law is hidden in the fallback. -/
def imaginaryCompanion {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (h : HasFieldCompanion x) : Ω → S10.AuxiliaryField := h.choose

def wallCompanion {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (h : HasFieldCompanion x) : Ω → S10.WallSystem := h.choose_spec.choose

theorem fieldCompanion_spec {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (h : HasFieldCompanion x) :
    IsFieldCompanion x (imaginaryCompanion x h) (wallCompanion x h) :=
  h.choose_spec.choose_spec

end CriticalFK.I01
