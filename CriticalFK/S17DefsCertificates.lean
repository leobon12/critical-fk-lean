import CriticalFK.S17DefsPorts
import CriticalFK.S18Defs
import Mathlib.Topology.UniformSpace.Compact

/-! S17-owned protected certificates and F_U, p.160. All infinitary definitions
are total. A coherent countable marked record has no assumed continuous clock:
the lower factor may be zero. Closed subranges retain chronological order. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S17

abbrev MarkTime := Icc (0 : ℚ) 1

/-- Data only. Additivity is expressed through a cumulative nonnegative budget. -/
structure CertificateRecord (X : Type*) where
  point : MarkTime → X
  spent : MarkTime → ℝ≥0
  subrange : MarkTime → MarkTime → Set X

def CertificateRecord.Coherent {X : Type*} [TopologicalSpace X]
    (r : CertificateRecord X) (K : Set X) (x y : X) (t : ℝ≥0) : Prop :=
  IsCompact K ∧ r.point 0 = x ∧ r.point 1 = y ∧
    r.spent 0 = 0 ∧ r.spent 1 ≤ t ∧ Monotone r.spent ∧
    r.subrange 0 1 ⊆ K ∧
    (∀ a b, a ≤ b → IsCompact (r.subrange a b) ∧
      r.point a ∈ r.subrange a b ∧ r.point b ∈ r.subrange a b) ∧
    ∀ a b c, a ≤ b → b ≤ c →
      r.subrange a c = r.subrange a b ∪ r.subrange b c

/-- Every finite ordered collection of marks is realized simultaneously on the
fixed extraction, including all its pairwise subbudgets and open range margins. -/
def RealizesRecord {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (r : CertificateRecord O) : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 1) → MarkTime), Monotone s →
    s 0 = 0 → s (Fin.last n) = 1 →
    ∀ (V : Fin (n + 1) → Fin (n + 1) → Set O),
    (∀ a b, a ≤ b → IsOpen (V a b) ∧ r.subrange (s a) (s b) ⊆ V a b) →
    ∀ ε η : ℝ≥0, 0 < ε → 0 < η → ∀ᶠ j in atTop,
      ∃ (w : W j) (k : Fin (n + 1) → ℕ), E.available ω j w ∧
        Monotone k ∧ k 0 = 0 ∧ k (Fin.last n) = E.edges ω j w ∧
        (∀ a, dist (E.vertex ω j w (k a)) (r.point (s a)) < ε) ∧
        ∀ a b, a ≤ b →
          E.available ω j (E.part j w (k a) (k b)) ∧
          range (E.draw ω j (E.part j w (k a) (k b))) ⊆ V a b ∧
          E.cost ω j (E.part j w (k a) (k b)) ≤
            ((r.spent (s b) - r.spent (s a) : ℝ≥0) : ℝ≥0∞) + η

/-- Fixed protection is inside the loss quantifiers. This definition is already
closed in every endpoint/budget loss; it never chooses a new random subsequence. -/
def ProtectedCertificate {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (K : Set O) (x y : O) (t : ℝ≥0) : Prop :=
  ∃ r : CertificateRecord O, r.Coherent K x y t ∧ RealizesRecord E ω r

def CertificateBudget {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (U : Set O) (x y : O) (t : ℝ≥0) : Prop :=
  ∃ K : Set O, IsCompact K ∧ K ⊆ U ∧ ProtectedCertificate E ω K x y t

/-- The requested extended nonnegative infimum. No attained minimizer is asserted. -/
def F_U {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (U : Set O) (x y : O) : ℝ≥0∞ :=
  if x = y then 0 else
    ⨅ (t : ℝ≥0) (_ : CertificateBudget E ω U x y t), (t : ℝ≥0∞)

/-- Finite admissible factors, embedded in S18's extended optimum convention. -/
def finiteUpper {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (d : Ω → P02.Distance O) (a : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, (C : ℝ≥0∞) = a ∧ Upper μ E d C

def finiteLower {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (d : Ω → P02.Distance O) (a : ℝ≥0∞) : Prop :=
  ∃ c : ℝ≥0, (c : ℝ≥0∞) = a ∧ Lower μ E d c

/-- A component is specified as a connected component of the open subspace. -/
def SameComponent {O : Window} (U : Set O) (x y : O) : Prop :=
  x ∈ U ∧ y ∈ connectedComponentIn U x

/-- Finite certificates with ordered ports. A mark is chosen for each port and
the entire intervening closed subrange lies strictly inside the corresponding tube. -/
def RecordFollows {O : Window} (r : CertificateRecord O)
    (p : PortInstruction O) : Prop :=
  p.IsOpen ∧ ∃ (s : Fin (p.segments + 1) → MarkTime) (ε : ℝ),
    0 < ε ∧ Monotone s ∧ s 0 = 0 ∧ s (Fin.last p.segments) = 1 ∧
    (∀ i, Metric.closedBall (r.point (s i)) ε ⊆ p.port i) ∧
    ∀ i : Fin p.segments, ∀ z ∈ r.subrange (s i.castSucc) (s i.succ),
      Metric.closedBall z ε ⊆ p.tube i

def PortCertificate {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (K : Set O) (x y : O) (t : ℝ≥0) (p : PortInstruction O) : Prop :=
  ∃ r : CertificateRecord O, r.Coherent K x y t ∧
    RealizesRecord E ω r ∧ RecordFollows r p

theorem F_U_self {Ω O W} (E : PassageData Ω O W) (ω : Ω) (U : Set O) (x : O) :
    F_U E ω U x x = 0 := by simp [F_U]

theorem F_U_empty_budget {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (U : Set O) (x y : O) (hxy : x ≠ y)
    (h : ∀ t, ¬ CertificateBudget E ω U x y t) : F_U E ω U x y = ∞ := by
  simp [F_U, hxy, h]

theorem F_U_le_certificate {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (U : Set O) (x y : O) (t : ℝ≥0) (h : CertificateBudget E ω U x y t) :
    F_U E ω U x y ≤ t := by
  classical
  by_cases hxy : x = y
  · simp [F_U, hxy]
  · simp only [F_U, if_neg hxy]
    exact iInf_le_of_le t (iInf_le_of_le h le_rfl)

/-- A constant marked record is a nonempty, additive zero-budget record. -/
def constantRecord {X : Type*} (x : X) : CertificateRecord X :=
  ⟨fun _ => x, fun _ => 0, fun _ _ => {x}⟩

theorem constantRecord_coherent {X : Type*} [TopologicalSpace X] (x : X) :
    (constantRecord x).Coherent {x} x x 0 := by
  simp [CertificateRecord.Coherent, constantRecord, monotone_const, isCompact_singleton]

end CriticalFK.S17
