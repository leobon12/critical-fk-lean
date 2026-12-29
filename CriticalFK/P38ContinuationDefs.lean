import CriticalFK.P38CommonCellCoupling
import CriticalFK.P38FieldCoupling
import CriticalFK.P38FieldReadoutAssembly

/-! Interfaces for the remaining construction. These are propositions, not
assumed results. In particular, locality across different roots is explicit. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

/-- Recognition on an overlap, with both shielding cells present. No conditional
GFF law under an arbitrary coupling is silently asserted. -/
def OverlapRecognition : Prop :=
  ∀ (U V : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ r N : ℝ, 0 < r → r < N → roundWindow N ≤ U → roundWindow N ≤ V →
    ∀ Q : ProbabilityMeasure (Fld U × Fld V),
      (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => 0) →
      (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => 0) →
      ∀ᵐ p ∂(Q : Measure (Fld U × Fld V)),
        reduceField unsignedPeriod (restrictField (roundWindow N) p.1) =
          reduceField unsignedPeriod (restrictField (roundWindow N) p.2) →
        AnnularCell U 0 p.1 0 r N → AnnularCell V 0 p.2 0 r N →
        CommonCell r (roundWindow N) U V 0 0 p.1 p.2

/-- The outer shielding window is fixed before the root domain is chosen. -/
def UniformAnnularSeparation : Prop :=
  ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ N > r, ∃ R₀ > N,
    ∀ U : Window, S43.BoundedDisk U → roundWindow R₀ ≤ U →
      (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} ≤ ENNReal.ofReal ε

/-- Every retained loop avoids the missing point of the plane chart. -/
def PlaneSupported (Γ : LoopCollection) : Prop :=
  ∀ a : NonconstantLoop, Γ.multiplicity a ≠ 0 → OnePoint.infty ∉ a.val.trace

/-- A field readout is approximated locally under every coupling. This controls
its dependence on the field, not just the marginal distribution of its loops. -/
def FieldApproximation (F : WPField unsignedPeriod → LoopCollection) : Prop :=
  ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ N > r,
    ∀ U : Window, S43.BoundedDisk U → roundWindow N ≤ U →
    ∀ Q : ProbabilityMeasure (Fld U × WPField unsignedPeriod),
      (Q : Measure (Fld U × WPField unsignedPeriod)).map Prod.fst =
        gffLaw U (fun _ => 0) →
      (Q : Measure (Fld U × WPField unsignedPeriod)).map Prod.snd =
        wpField unsignedPeriod →
      (Q : Measure (Fld U × WPField unsignedPeriod))
        {p | localCollection (S43.disk r) (nestingCollectionReader U 0 p.1) ≠
          localCollection (S43.disk r) (F p.2)} ≤
      (Q : Measure (Fld U × WPField unsignedPeriod))
        {p | reduceField unsignedPeriod (restrictField (roundWindow N) p.1) ≠
          localUnsignedField (roundWindow N) p.2} + ENNReal.ofReal ε

abbrev LocalJointLaw := ProbabilityMeasure (WPField unsignedPeriod × LoopCollection)

def restrictLocalJoint (n : ℕ) (p : WPField unsignedPeriod × LoopCollection) :=
  (p.1, localCollection (S43.disk ((n : ℝ) + 1)) p.2)

/-- Compatible finite-window joint laws, retaining the field coordinate. -/
structure LocalJointSystem (K : ℕ → LocalJointLaw) : Prop where
  field : ∀ n, (K n : Measure (WPField unsignedPeriod × LoopCollection)).map Prod.fst =
    wpField unsignedPeriod
  supported : ∀ n : ℕ, ∀ᵐ p ∂(K n : Measure (WPField unsignedPeriod × LoopCollection)),
    localCollection (S43.disk ((n : ℝ) + 1)) p.2 = p.2
  consistent : ∀ m n, m ≤ n → (K n).map (restrictLocalJoint m) = K m
  comparison : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N > (n : ℝ) + 1,
    ∀ U : Window, S43.BoundedDisk U → roundWindow N ≤ U →
    ∀ Q : ProbabilityMeasure (Fld U × (WPField unsignedPeriod × LoopCollection)),
      (Q : Measure (Fld U × (WPField unsignedPeriod × LoopCollection))).map Prod.fst =
        gffLaw U (fun _ => 0) →
      (Q : Measure (Fld U × (WPField unsignedPeriod × LoopCollection))).map Prod.snd =
        (K n : Measure (WPField unsignedPeriod × LoopCollection)) →
      (Q : Measure (Fld U × (WPField unsignedPeriod × LoopCollection)))
        {p | localCollection (S43.disk ((n : ℝ) + 1))
          (nestingCollectionReader U 0 p.1) ≠ p.2.2} ≤
      (Q : Measure (Fld U × (WPField unsignedPeriod × LoopCollection)))
        {p | reduceField unsignedPeriod (restrictField (roundWindow N) p.1) ≠
          localUnsignedField (roundWindow N) p.2.1} + ENNReal.ofReal ε

/-- Tightness of large spherical loops, as opposed to mere local finiteness
within each bounded window. -/
def LocalJointTight (K : ℕ → LocalJointLaw) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ m : ℕ, ∀ n,
    (K n : Measure (WPField unsignedPeriod × LoopCollection))
      {p | ∃ a : NonconstantLoop, p.2.multiplicity a ≠ 0 ∧
        δ < a.val.diameter ∧ ¬ a.val.trace ⊆ S43.disk ((m : ℝ) + 1)} ≤
      ENNReal.ofReal ε

def LocalJointRegular (K : ℕ → LocalJointLaw) : Prop :=
  (∀ n, ∀ᵐ p ∂(K n : Measure (WPField unsignedPeriod × LoopCollection)),
    p.2.IsSimpleDisjoint) ∧
  Tendsto (fun n => (K n : Measure (WPField unsignedPeriod × LoopCollection))
    {p | p.2 = emptyCollection}) atTop (𝓝 0)

end CriticalFK.P38
