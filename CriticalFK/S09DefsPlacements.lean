import CriticalFK.S09DefsCouplings
import CriticalFK.ST1RandomModel
import CriticalFK.S08DefsCuts
import CriticalFK.S04DefsCharts
import CriticalFK.S03DefsTutte
import Mathlib.Topology.Homotopy.Basic

/-! Actual finite spheres and the specified Pcrit/CLE4 target. No sphere,
finite map, area law, or loop space is redefined. These are comparison readouts. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

abbrev FiniteSample := Σ n : ℕ+, ST1.Sample n
abbrev SphereSample := (ST2.State × ST3.LoopCollection) × (Fin 3 → ST3.Sphere)
abbrev Source (x : FiniteSample) := ST1.FlagSphere (ST1.representative x.2.1).1.val
abbrev SourceLoop (x : FiniteSample) :=
  ST1.Interface (ST1.representative x.2.1).1.val (ST1.representative x.2.1).2

def finiteSphereLaw (n : ℕ) : Measure FiniteSample :=
  (ST1.sampleMeasure ⟨n + 1, Nat.succ_pos n⟩).map (Sigma.mk ⟨n + 1, Nat.succ_pos n⟩)

def sphereSamplingLaw : Measure SphereSample :=
  ((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)).bind
    (fun x => (ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)).map (fun p => (x, p)))

/-- Orientation is the positive sphere homotopy class determined by ST1's
intrinsic conformal charts. No conformality of the comparison is asserted. -/
def PositivePlacement (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) : Prop :=
  ∃ f : Source x ≃ₜ ST3.Sphere,
    ST1.IsConformalUniformization (ST1.representative x.2.1).1.val f ∧
    ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨H, H.continuous⟩

/-- A strip field read in the unit disk. -/
def unitChart (h : S04.StripField) : S04.DiskField :=
  MoT.chg 2 dWin (fun z => Complex.log (S04.uncayley z)) h

/-- At this field the chosen critical boundary measure is the chart-independent
one. `S04.boundaryCritical` is a version fixed only almost surely; a cut chart may
depend on the field, sit in the exceptional set, and read a wrong length. -/
def GoodReading (h : S04.StripField) : Prop :=
  unitChart h ∈ S04.intrinsicGood 2 ∧
    S04.intrinsicDiskBoundary 2 (unitChart h) = S04.diskChartBoundary 2 (unitChart h)

/-- Both disks of the pair are read correctly. -/
def ProperPair (p : S08.QuantumPair) : Prop := GoodReading p.2.1.1.1 ∧ GoodReading p.2.1.2.1

/-- Select the intrinsic cut-length from actual field cut records whose two disks
are read correctly (either side may be the designated one), with zero fallback.
Correctness, uniqueness and measurability are separate statements. -/
def intrinsicLength (s : ST2.State) (η : ST3.Loop) : ℝ :=
  if h : ∃ (p : S08.QuantumPair) (side : Bool) (e : Bool → S08.SphereClosureMap),
    S08.ActualPair 2 (s, η, side) p e ∧ ProperPair p then h.choose.1.1 else 0

def placedFlagMesh (x : ℕ → FiniteSample) (H : ∀ n, Source (x n) ≃ₜ ST3.Sphere) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ST1.Flag (x n).1, ∀ p q : ST1.Triangle,
    ST3.rho (H n (ST1.flagInclusion _ t p)) (H n (ST1.flagInclusion _ t q)) < ε

def placedArea (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) : Measure ST3.Sphere :=
  (ST1.area (ST1.representative x.2.1).1.val).map H

/-- Unconditioned normalization at the reference scale B_n. The actual
sample may have a different edge count. Each flag has mass 1/(4n), and each
Tutte triangle mass 1/(2n); total mass is not forced to be one. -/
def unconditionedPlacedArea (n : ℕ) (x : FiniteSample)
    (H : Source x ≃ₜ ST3.Sphere) : Measure ST3.Sphere :=
  ENNReal.ofReal (((x.1 : ℕ) : ℝ) / n) • placedArea x H

example (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) :
    unconditionedPlacedArea (x.1 : ℕ) x H = placedArea x H := by
  have h : (((x.1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt x.1.property)
  simp [unconditionedPlacedArea, h]

example (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) :
    unconditionedPlacedArea 0 x H = 0 := by simp [unconditionedPlacedArea]

/-- Complete simple tours and multiplicities, with both intrinsic perimeter
labels in the SAME matching. No large unmatched loop survives on either side. -/
def FullLoopComparison (x : ℕ → FiniteSample) (y : SphereSample)
    (H : ∀ n, Source (x n) ≃ₜ ST3.Sphere) : Prop :=
  ∃ η : ∀ n, SourceLoop (x n) → ST3.ParametrizedLoop,
    (∀ n i, Function.Injective (η n i) ∧ Set.range (η n i) = H n ''
      ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
        (ST1.representative (x n).2.1).2 i) ∧
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∃ (A : Set (SourceLoop (x n))) (B : Set (ST3.Occurrence y.1.2)) (e : A ≃ B),
        (∀ i : A,
          ST3.dLoop (ST3.loopOf (η n i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
          |(S03.bluePerimeter (ST1.representative (x n).2.1) i.val : ℝ) /
            S03.B (x n).1 - intrinsicLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
          |(S03.redPerimeter (ST1.representative (x n).2.1) i.val : ℝ) /
            S03.B (x n).1 - intrinsicLength y.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
        (∀ i, i ∉ A → (ST3.loopOf (η n i)).diameter ≤ ε) ∧
        (∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter ≤ ε)

def OrdinaryComparison (x : ℕ → FiniteSample) (y : SphereSample) : Prop :=
  ∃ H : ∀ n, Source (x n) ≃ₜ ST3.Sphere,
    (∀ n, PositivePlacement (x n) (H n)) ∧ placedFlagMesh x H ∧
    FiniteWeakly (fun n => placedArea (x n) (H n)) (y.1.1.2 : Measure ST3.Sphere) ∧
    FullLoopComparison x y H ∧
    ∀ i : Fin 3, Tendsto (fun n => H n ((x n).2.2.val i)) atTop (𝓝 (y.2 i))

example (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) :
    placedArea x H = (ST1.area (ST1.representative x.2.1).1.val).map H := rfl

example (s : ST2.State) (η : ST3.Loop)
    (h : ¬ ∃ (p : S08.QuantumPair) (side : Bool) (e : Bool → S08.SphereClosureMap),
      S08.ActualPair 2 (s, η, side) p e ∧ ProperPair p) : intrinsicLength s η = 0 :=
  dif_neg h

end CriticalFK.S09
