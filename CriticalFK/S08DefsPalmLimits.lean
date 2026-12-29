import CriticalFK.S08DefsChain
import IGBlueprint.Lib.N29_8PlaneMeasRel

noncomputable section
open MeasureTheory Set Filter IGBlueprint
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

def scaleDiskAt (γ A : ℝ) (d : S04.DiskState) : S04.DiskState :=
  (shift d.1 (Real.log A / γ),
    S04.finiteVersion (ENNReal.ofReal A • (d.2.1 : Measure ℂ)),
    S04.finiteVersion (ENNReal.ofReal (Real.sqrt A) • (d.2.2 : Measure ℂ)))

/-- Homogeneous construction from independent UNIT-perimeter disks. -/
def homogeneousPairLaw (γ C : ℝ) : Measure QuantumPair :=
  (((S04.diskLaw γ 1).prod (S04.diskLaw γ 1)).prod phaseLaw).withDensity
    (fun x => unitPairWeight (S04.shape γ) C (diskArea x.1.1) (diskArea x.1.2)) |>.map
      (fun x => let A := diskArea x.1.1 + diskArea x.1.2
        ((A ^ (-(1 / 2 : ℝ)), diskArea x.1.1 / A),
          (scaleDiskAt γ A⁻¹ x.1.1, scaleDiskAt γ A⁻¹ x.1.2), x.2))

/-- Marks are sampled from area, independently in the two actual disk charts. -/
def pairAreaMarks (p : QuantumPair) : Measure (Bool → ℂ) :=
  Measure.pi (fun side : Bool =>
    let d := if side then p.2.1.2 else p.2.1.1
    ((d.2.1 : Measure ℂ) univ)⁻¹ • (d.2.1 : Measure ℂ))

abbrev MarkedCutRecord := CutRecord × (Bool → ℂ)

def markCutLaw (J : Measure CutRecord) : Measure MarkedCutRecord :=
  J.bind (fun r => (pairAreaMarks r.2.1).map (fun a => (r, a)))

/-- Parent state, complete abstract pair, phase, BOTH closed maps, and the
stable interior marks converge on ONE sample, in their specified topologies. -/
def JointCutConverges (r : ℕ → MarkedCutRecord) (q : MarkedCutRecord) : Prop :=
  Tendsto (fun n => (r n).1.1.1) atTop (𝓝 q.1.1.1) ∧
  Tendsto (fun n => (r n).1.1.2.2.1) atTop (𝓝 q.1.1.2.2.1) ∧
  Tendsto (fun n => (r n).1.2.1) atTop (𝓝 q.1.2.1) ∧
  (∀ side, Tendsto (fun n => (r n).1.2.2.1 side) atTop (𝓝 (q.1.2.2.1 side))) ∧
  Tendsto (fun n => (r n).2) atTop (𝓝 q.2) ∧
  (∀ side, ‖q.2 side‖ < 1) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ side : Bool,
    let dn := if side then (r n).1.2.1.2.1.2 else (r n).1.2.1.2.1.1
    let d := if side then q.1.2.1.2.1.2 else q.1.2.1.2.1.1
    ‖S04.boundaryLabel dn.2.2 (-1) u - S04.boundaryLabel d.2.2 (-1) u‖ < ε

/-- Variable finite masses are handled before probability coupling. At a
zero limiting mass only the finite-mass convergence is required. -/
def FiniteCutCoupling (J : ℕ → Measure CutRecord) (J₀ : Measure CutRecord)
    (A : Set CutRecord) : Prop :=
  Tendsto (fun n => J n A) atTop (𝓝 (J₀ A)) ∧
  (0 < J₀ A → ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → MarkedCutRecord) × MarkedCutRecord), IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) =
        (J (ι n) A)⁻¹ • markCutLaw ((J (ι n)).restrict A)) ∧
      μ.map Prod.snd = (J₀ A)⁻¹ • markCutLaw (J₀.restrict A) ∧
      ∀ᵐ x ∂μ, JointCutConverges x.1 x.2)

def SeparatedCutMeasure (γ C : ℝ) (P : Measure ST2.State)
    (ν νdisk : Measure ST3.LoopCollection) (J : Measure CutRecord) : Prop :=
  J.map Prod.fst = (decoratedLoopPalm P ν).withDensity
    (fun x => separationWeight (sideArea (forgetPalm x))) ∧
  J.map (fun r => (r.2.1, r.2.2.2)) =
    decoratedPairLaw (separatedQuantumPairLaw γ C) νdisk ∧
  (∀ᵐ r ∂J, r.Valid γ) ∧
  AEMeasurable Prod.fst J ∧ AEMeasurable (fun r => (r.2.1, r.2.2.2)) J

example (d : S04.DiskState) (A : ℝ) : scaleDiskAt 2 A d = scaleDisk A d := rfl
example (p : QuantumPair) : pairAreaMarks p = Measure.pi (fun side : Bool =>
    let d := if side then p.2.1.2 else p.2.1.1
    ((d.2.1 : Measure ℂ) univ)⁻¹ • (d.2.1 : Measure ℂ)) := rfl

end CriticalFK.S08
