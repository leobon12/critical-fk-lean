import CriticalFK.ST4Finite
import CriticalFK.ST4Continuum

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST4

/-- Size k+1 lists every positive integer, with no restriction or subsequence. -/
def size (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

abbrev Scales := ℕ+ → ℝ≥0

def PositiveVanishing (a : Scales) : Prop :=
  (∀ n, 0 < a n) ∧ Tendsto (fun k => a (size k)) atTop (𝓝 0)

def JointLimit (a : Scales) (M : ST2.HMinusOne → ST2.SphereDistance) : Prop :=
  TargetMeasurable M ∧
  Tendsto (fun k => (finiteRandom (size k) (a (size k))).law)
    atTop (𝓝 (targetLaw M))

def MeshLimit (a : Scales) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun k => ((finiteRandom (size k) (a (size k))).law : Measure ST3.JointWithMesh)
      {x | ε < (x.2 : ℝ)}) atTop (𝓝 0)

/-- One scale sequence simultaneously for the full graph, area, loops and mesh. -/
def Calibrated (D : ST2.DGMetric) (a : Scales) : Prop :=
  PositiveVanishing a ∧ JointLimit a (criticalMetric D) ∧ MeshLimit a

def JointUniversality : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ a : Scales, Calibrated D a

def rescaleMetric (c : ℝ≥0) (M : ST2.HMinusOne → ST2.SphereDistance) :
    ST2.HMinusOne → ST2.SphereDistance := fun H => (c : ℝ) • M H

def DGScale (c : ℝ≥0) (D D' : ST2.DGMetric) : Prop :=
  ∀ h p, (D' h).val p = (c : ℝ≥0∞) * (D h).val p

def DGNormalizationCompatibility : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D D' : ST2.DGMetric),
    ST2.IsCriticalDG ξ D → ST2.IsCriticalDG ξ D' →
    ∀ c : ℝ≥0, 0 < c → DGScale c D D' →
      (∀ᵐ s ∂(criticalLaw : Measure ST2.State),
        criticalMetric D' s.1 = rescaleMetric c (criticalMetric D) s.1) ∧
      ∀ a : Scales, Calibrated D a → Calibrated D' (fun n => c * a n)

/-- The italic remark after (1.7): multiply the SAME sequence by the fixed
metric factor. It does not choose a fresh sequence for each observable. -/
def MetricNormalizationRemark : Prop :=
  DGNormalizationCompatibility ∧
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (a : Scales), Calibrated D a → ∀ c : ℝ≥0, 0 < c →
      PositiveVanishing (fun n => c * a n) ∧
      JointLimit (fun n => c * a n) (rescaleMetric c (criticalMetric D)) ∧
      MeshLimit (fun n => c * a n)

/-- Theorem 1.2, including (1.6), (1.7), the full continuum specification and
every deterministic critical-metric normalization. All requirements are goals. -/
def T1_2 : Prop :=
  T1_1 ∧ FiniteSetup ∧ JointUniversality ∧ MetricNormalizationRemark

theorem every_size (n : ℕ+) : ∃ k : ℕ, size k = n := by
  refine ⟨(n : ℕ) - 1, ?_⟩
  apply Subtype.ext
  exact Nat.sub_add_cancel n.property

theorem first_size : size 0 = 1 := rfl

theorem T1_2_of (h1 : T1_1) (h2 : FiniteSetup)
    (h3 : JointUniversality) (h4 : MetricNormalizationRemark) : T1_2 :=
  ⟨h1, h2, h3, h4⟩

end CriticalFK.ST4
