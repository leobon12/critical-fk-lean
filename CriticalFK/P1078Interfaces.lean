import CriticalFK.P1013Plan
import CriticalFK.P201Ext

/-! The analytic and geometric inputs for exterior filling. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1078
open S10 P201

def FibreStep : Prop :=
  ∀ (U : Window), LQGMetric.ZBAdmissible U → ∀ (Sel : Set ℝ) (B : ℝ),
    0 ≤ B → MeasurableSet Sel → ∀ (x : Rec) (N : ℕ),
    x.1.label N ∈ Sel → |x.1.label N| ≤ B → ∀ (V : Window),
    V = cel (off U x.1) N → ∀ (H : Fld V → Layer), Measurable H →
    Reveals V (x.1.label N) H (fun s z => clip B (layerMean V s z)) (off V) →
    FibStep (SM U Sel B (· < N) x) (SW U Sel (· < N) x)
      (fun T : Fld U => H (restrictField V T))
      (fun s => SM U Sel B (· < N + 1) (x.1, Function.update x.2 N s))
      (fun s => SW U Sel (· < N + 1) (x.1, Function.update x.2 N s))

def StageLimit : Prop :=
  ∀ (U : Window), LQGMetric.ZBAdmissible U → ∀ (Sel : Set ℝ) (B : ℝ),
    MeasurableSet Sel → 0 ≤ B → ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld U),
    Measurable h → ∀ r : Ω → Rec, Measurable r →
    (∀ N, Ident P h (fun ω => trunc N (r ω))
      (SM U Sel B (· < N)) (SW U Sel (· < N))) →
    Ident P h r (SM U Sel B fun _ => True) (SW U Sel fun _ => True)

def LayerData (U : Window) (S : Set ℝ) (a : Layer) : Prop :=
  (∀ n, idx (off U a) n → a.label n ∈ S) ∧
    ∀ n, idx (off U a) n → IsDirichletDomain (cel (off U a) n)

def FillGeometry : Prop :=
  S43.U6_1a → ∀ (U : Window), IsDirichletDomain U → ∀ (c B : ℝ) (S : Set ℝ),
    0 ≤ B → (∀ s ∈ S, |s| ≤ B) → MeasurableSet S → ∀ A : Fld U → Layer,
    IsRev U (gffLaw U (fun _ => c)) S A →
    (∀ᵐ h ∂gffLaw U (fun _ => c), Bornology.IsBounded (A h).trace) →
    (∀ᵐ a ∂(gffLaw U (fun _ => c)).map A, LayerData U S a) ∧
    (∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n,
      CellGood U univ (2 * heightGap) (2 * heightGap) n (A h)
        (FF U univ (HH (2 * heightGap) (2 * heightGap)) n (A h) h)) ∧
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      Bornology.IsBounded (fillA U univ (HH (2 * heightGap) (2 * heightGap)) A h).trace

end CriticalFK.P1078
