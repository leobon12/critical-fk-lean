import CriticalFK.S43Defs

/-! Statements which replace `S10.U6_1a`, `S10.SignedDiskLaw` and the open theorems of `ST3CLE.lean`. No Brownian loop soup occurs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S43

/-- New text of `S10.U6_1a` (p. 86): existence with joint measurability, uniqueness among all
couplings, loops of the layer with heights `c ± 2λ`, monotonicity. The signs are a statement of
their own, `U6_1a_signs`.
from: D6.1a; X-ASW-BTLS (P25), X-WW-Level. -/
def U6_1a : Prop :=
  S10.TwoValuedFamilySpec S10.twoValuedFamily ∧
  (∀ (U : Window), S10.IsDirichletDomain U → ∀ c a b : ℝ,
    0 < a → 0 < b → 2 * S10.heightGap ≤ a + b →
      S10.TwoValuedMap U c a b (S10.twoValued U c a b) ∧
      ∀ P : Measure (Fld U × S10.Layer), S10.TwoValuedCoupling U c a b P →
        ∀ᵐ x ∂P, x.2.trace = (S10.twoValued U c a b x.1).trace ∧
          ∀ n, S10.CellIndex U x.2 n → x.2.label n = (S10.twoValued U c a b x.1).label n) ∧
  (∀ (U : Window), S10.IsDirichletDomain U → Bornology.IsBounded (points U) →
    ∀ c, LayerIsLoops U c) ∧
  (∀ (U : Window), S10.IsDirichletDomain U → ∀ c a b a' b' : ℝ,
    0 < a → 0 < b → 2 * S10.heightGap ≤ a + b → a ≤ a' → b ≤ b' →
      ∀ᵐ h ∂gffLaw U (fun _ => c),
        (S10.twoValued U c a b h).trace ⊆ (S10.twoValued U c a' b' h).trace)

/-- p. 86: given the closed set the signs `±2λ` are independent and fair.
Proof: it is enough that the mean of a product of `k ≥ 1` signs of different
cells against a function of the closed set is 0. For `k = 1` flip the field in the domain. For
`k ≥ 2` explore along the trunk (level line with heights ∓λ and the lines in its beads) until the
chosen points are no longer in one component: loops are completed one at a time and every other
component has height 0, so one group of points lies in a component of height 0; induct there.
from: U6_1a, the exploration at kappa = 4 read from the field. -/
def U6_1a_signs : Prop :=
  ∀ (U : Window), S10.IsDirichletDomain U → ∀ c : ℝ, FairLabels U c

/-- Existence and uniqueness of the nested law of a bounded simply connected domain, conformal
transport included. from: U6_1a. -/
def NestedDisk : Prop :=
  (∀ W : Window, BoundedDisk W → ∃! ν : ProbabilityMeasure ST3.LoopCollection,
    IsNestedCLE4In (onSphere W) ν) ∧
  ∀ (W V : Window), BoundedDisk W → BoundedDisk V → ∀ f : ST3.Sphere ≃ₜ ST3.Sphere,
    IsUniformization f (onSphere W) (onSphere V) → ∀ ν : ProbabilityMeasure ST3.LoopCollection,
      IsNestedCLE4In (onSphere W) ν → IsNestedCLE4In (onSphere V) (ν.map (ST3.mapCollection f))

/-- X-Kemppainen-Werner: the law on the sphere exists, is unique, and is the limit along all radii.
from: U6_1a, NestedDisk. -/
def WholePlane : Prop :=
  (∃! ν : ProbabilityMeasure ST3.LoopCollection, IsWholePlaneNestedCLE4 ν) ∧
  ∀ ν : ProbabilityMeasure ST3.LoopCollection, IsWholePlaneNestedCLE4 ν →
    (∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
      ∀ νR : ℕ → ProbabilityMeasure ST3.LoopCollection,
        (∀ n, IsNestedCLE4In (disk (R n)) (νR n)) → Tendsto νR atTop (𝓝 ν)) ∧
    (∀ᵐ Γ ∂(ν : Measure ST3.LoopCollection), Γ.IsSimpleDisjoint) ∧
    ∀ᵐ Γ ∂(ν : Measure ST3.LoopCollection), Nonempty (ST3.Occurrence Γ)

/-- X-Kemppainen-Werner: invariance under every fractional linear map of the sphere. Stated for
homeomorphisms which act in this way. from: WholePlane. -/
def WholePlaneMobius : Prop :=
  ∀ ν : ProbabilityMeasure ST3.LoopCollection, IsWholePlaneNestedCLE4 ν →
    ∀ a b c d : ℂ, a * d - b * c ≠ 0 → ∀ f : ST3.Sphere ≃ₜ ST3.Sphere,
      (∀ w : ℂ, c * w + d ≠ 0 → f (OnePoint.some w) = OnePoint.some ((a * w + b) / (c * w + d))) →
      ν.map (ST3.mapCollection f) = ν

end CriticalFK.S43
