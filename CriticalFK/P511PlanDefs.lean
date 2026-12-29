import CriticalFK.P511Topology
import CriticalFK.P511Levels
import CriticalFK.S08DefsLocalLimits
import Mathlib.MeasureTheory.Measure.Tight

/-! Explicit analytic interfaces for the annular extraction proof. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P511

abbrev Experiment := S20.MainExperiment I01.FiniteBalancedSample
abbrev Prefix (p : ℕ) := Fin (F14.segmentBudget p) → Fin 2 → ℤ

def prefixReading (E : Experiment) (n : ℕ) (x : I01.FiniteBalancedSample) :
    Prefix (E.parameters n).p :=
  fun i a => E.path n x (i.val + 1) a - E.path n x i.val a

def prefixReference (p : ℕ) : Measure (Prefix p) :=
  (S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p)).map
    (fun w i a => if (if a = (0 : Fin 2) then (w i).1 = .left else (w i).1 = .right)
      then (w i).2 else 0)

def prefixPath {p : ℕ} (v : Prefix p) : S20.IntegerPath :=
  fun t a => ∑ i : Fin (F14.segmentBudget p), if i.val < t.toNat then v i a else 0

def prefixAddressReference (c : S20.ScaleParameters) (E : Experiment) (n : ℕ) :=
  (prefixReference (E.parameters n).p).prod (S20.tupleUniform (E.candidates n) c.moment)

def PrefixDomination (c : S20.ScaleParameters) (E : Experiment) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n,
    (S20.liftedLaw c E n).map (fun z => (prefixReading E n z.1, z.2)) ≤
      ENNReal.ofReal (Real.exp (C * ((E.parameters n).N + 1))) •
        prefixAddressReference c E n

def prefixWindow (c : S20.ScaleParameters) (E : Experiment) (n : ℕ)
    (t l : ℤ) (j : ℕ) (b : Bool) (U : ℝ≥0) (v : Prefix (E.parameters n).p) :
    S08.VectorPath :=
  S08.stopVector U ((S20.observeTangent (prefixPath v) t
    (S20.tangentTime (E.parameters n) (Real.log c.shellRatio * l))
    (S20.tangentPerimeter (E.parameters n) (Real.log c.shellRatio * l))).windows j b)

/-- Compactness is requested only for fixed stopped annuli. The finite
prefix therefore suffices even though a record's windows extend to infinity. -/
def RawAnnulusTight (c : S20.ScaleParameters) (E : Experiment) : Prop :=
  ∀ (h : ℤ) (j : ℕ) (b : Bool) (U : ℝ≥0) (δ : ℝ), 0 < δ →
    ∃ K : Set S08.VectorPath, IsCompact K ∧
      ∀ᶠ n in atTop, ∀ t ∈ E.candidates n, ∀ l ∈ S20.logLevels c (E.parameters n),
        prefixReference (E.parameters n).p
          {v | prefixWindow c E n t (l + h) j b U v ∉ K} ≤ ENNReal.ofReal δ

def atypicalLevels (c : S20.ScaleParameters) (E : Experiment) (n : ℕ)
    (h : ℤ) (a : Fin c.moment) (j : ℕ) (b : Bool) (U : ℝ≥0)
    (K : Set S08.VectorPath)
    (z : Prefix (E.parameters n).p × (Fin c.moment → ℤ)) : Finset ℤ :=
  (S20.logLevels c (E.parameters n)).filter fun l =>
    prefixWindow c E n (z.2 a) (l + h) j b U z.1 ∉ K

def AnnulusConcentration (c : S20.ScaleParameters) (E : Experiment) : Prop :=
  ∀ (h : ℤ) (a : Fin c.moment) (j : ℕ) (b : Bool) (U : ℝ≥0)
    (L ε : ℝ), 0 < L → 0 < ε →
    ∃ K : Set S08.VectorPath, IsCompact K ∧ ∀ᶠ n in atTop,
      prefixAddressReference c E n
        {z | ε * (S20.logLevels c (E.parameters n)).card ≤
          ((atypicalLevels c E n h a j b U K z).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-L * ((E.parameters n).N + 1)))

def jointLaw (c : S20.ScaleParameters) (E : Experiment) (n : ℕ) :
    Measure (I01.MainTangentArray c.moment) :=
  (S20.typicalLaw c E n).map (S20.shiftedTangentReading c E n)

def WindowTight {d : ℕ} (ν : ℕ → Measure (I01.MainTangentArray d)) : Prop :=
  ∀ (h : ℤ) (a : Fin d) (j : ℕ) (b : Bool),
    IsTightMeasureSet (range fun n => (ν n).map (fun w => (w h a).windows j b))

end CriticalFK.P511
