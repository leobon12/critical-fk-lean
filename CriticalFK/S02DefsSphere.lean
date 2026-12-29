import CriticalFK.S02DefsSigned
import CriticalFK.ST3Joint
import CriticalFK.S01DefsSampling
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- Conditional ordered independent area samples; the field is retained. -/
def stateAndFiniteMarks (n : ℕ) : Measure (ST2.State × (Fin n → ST2.Sphere)) :=
  (ST2.Pcrit : Measure ST2.State).bind
    (S01.sampleKernel n (fun s : ST2.State => (s.2 : Measure ST2.Sphere)))

/-- Original marks first, followed by the fresh finite sample. -/
def trackedPoint {n : ℕ} (p : Fin n → ST2.Sphere) (i : Fin (3 + n)) : ST2.Sphere :=
  if hi : i.val < 3 then ST2.standardMarks ⟨i.val, hi⟩
  else p ⟨i.val - 3, by omega⟩

/-- Inverse coordinate map determined by any ordered triple of tracked labels. -/
def sampledChart {n : ℕ} (p : Fin n → ST2.Sphere)
    (t : Fin 3 → Fin (3 + n)) : ST2.Sphere ≃ₜ ST2.Sphere :=
  ST2.normalizingMap (fun i => trackedPoint p (t i))

/-- The marked Möbius orbit remembers where the exceptional triple moved.
It is given the subspace/cylinder sigma algebra of the field and three points. -/
abbrev OrbitState := ST2.HMinusOne × (Fin 3 → ST2.Sphere)
abbrev OrbitOutput := Measure ST2.Sphere × ST2.SphereDistance

def initialOrbitState (s : ST2.State) : OrbitState := (s.1, ST2.standardMarks)

def orbitAction (f : ST2.Sphere ≃ₜ ST2.Sphere) (x : OrbitState) : OrbitState :=
  (ST2.recoordinate 2 x.1 f, fun i => f.symm (x.2 i))

/-- Output action, new coordinates to old: area pushes by f⁻¹, distances by f. -/
def outputAction (f : ST2.Sphere ≃ₜ ST2.Sphere) (y : OrbitOutput) : OrbitOutput :=
  (y.1.map f.symm, y.2.comp ⟨fun xy => (f xy.1, f xy.2),
    (f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd)⟩)

/-- The orbit includes all further deterministic Möbius changes, with marks. -/
def OnMarkedOrbit (x : OrbitState) : Prop :=
  ∃ H : ST2.HMinusOne, ∃ f : ST2.Sphere ≃ₜ ST2.Sphere,
    ST2.IsMobius f ∧ x = orbitAction f (H, ST2.standardMarks)

/-- Product with CLE, retaining the entire marked field/area state. -/
abbrev decoratedLaw : Measure (ST2.State × ST3.LoopCollection) :=
  (ST3.independentDecorationLaw ST2.Pcrit : Measure (ST2.State × ST3.LoopCollection))

theorem trackedPoint_original {n : ℕ} (p : Fin n → ST2.Sphere) (i : Fin 3) :
    trackedPoint p ⟨i.val, by omega⟩ = ST2.standardMarks i := by
  simp [trackedPoint, i.isLt]

theorem decoratedLaw_rectangle (A : Set ST2.State) (B : Set ST3.LoopCollection)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    decoratedLaw (A ×ˢ B) = (ST2.Pcrit : Measure ST2.State) A *
      (ST3.cle4Law : Measure ST3.LoopCollection) B := by
  exact Measure.prod_prod A B

end CriticalFK.S02
