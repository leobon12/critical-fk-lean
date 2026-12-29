import CriticalFK.P1065Defs
import CriticalFK.P1223Main
import CriticalFK.P1167Reader
import CriticalFK.P1165Record
import CriticalFK.P1078Bounded
import CriticalFK.P1205Cut

/-! P1205: the sphere law is Gibbs at the pole. Definitions only. A test is cut off inside a
random side by countably many smooth functions; the limit is the part of the field in the side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 P38 P203 P1065 P1167

/-- A test multiplied by a smooth function. -/
def cutT {U : Window} (φ : Test U) (χ : PlaneTest) : Test U :=
  InteractingSLE.Sobolev.mulTest φ χ.contDiff

/-- The part of the field in `D`, on a test which may cross the boundary of `D`. -/
def inn (χ : ℕ → Window → PlaneTest) (D : Window) {U : Window} (φ : Test U) (h : Fld U) : ℝ :=
  limUnder atTop fun k => h (cutT φ (χ k D))

/-- The bounded side of `W` has its datum in the field raised by `k` periods. -/
def ReadsAt (U : Window) (W : S10.Wall) (h : Fld U) (k : ℤ) : Prop :=
  inner W ≤ U ∧ Level P1223.good (inner W) (innerDatum W - k * commonPeriod)
    (restrictField (inner W) h)

theorem turns_ex (U : Window) (W : S10.Wall) (h : Fld U) :
    ∃ m, ReadsAt U W h (dec m) ∨ ∀ j, ¬ ReadsAt U W h (dec j) := by
  by_cases H : ∃ m, ReadsAt U W h (dec m)
  · exact H.imp fun m hm => Or.inl hm
  · exact ⟨0, Or.inr (not_exists.1 H)⟩

/-- The number of periods; a junk value if the side has no height. -/
def turns (U : Window) (W : S10.Wall) (h : Fld U) : ℤ := dec (Nat.find (turns_ex U W h))

/-- The field raised by whole periods to the datum of the bounded side of `W`. -/
def normal (U : Window) (W : S10.Wall) (h : Fld U) : Fld U :=
  fieldHeightEquiv U (turns U W h * commonPeriod) h

/-- The lift of the sphere field normalized at the counted wall. -/
def sphereLift (x : PalmSample) : PlaneField := normal ⊤ x.2 x.1.1.rep

section Record
variable {X : Type} {U : Window} (χ : ℕ → Window → PlaneTest)
    (W : X → S10.Wall) (L : X → Fld U) (N : X → Measure S10.Wall)

/-- The walls which are not inside the bounded side. -/
def outside (V : S10.Wall) (ν : Measure S10.Wall) : Measure S10.Wall :=
  ν.restrict {Y | ¬ Y.loop.trace ⊆ onSphere (inner V)}

/-- The counted wall, the walls outside its bounded side, and the field without its part there. -/
def extRecord : MeasurableSpace X :=
  MeasurableSpace.comap W inferInstance ⊔
  MeasurableSpace.comap (fun x => outside (W x) (N x)) inferInstance ⊔
  ⨆ φ : Test U, MeasurableSpace.comap
    (fun x => L x φ - inn χ (inner (W x)) φ (L x)) inferInstance

/-- The first layer in the bounded side. -/
def layerAt (x : X) : Layer :=
  rootLayer (inner (W x)) (innerDatum (W x)) (restrictField (inner (W x)) (L x))

def layerRecord : MeasurableSpace X :=
  extRecord χ W L N ⊔ MeasurableSpace.comap (layerAt W L) inferInstance

/-- The field in the bounded side is fresh given the outside record, and its remainder is fresh
given the first layer too. Tests may cross the wall. -/
structure IsFresh [MeasurableSpace X] (M : Measure X) : Prop where
  windows : ∃ T : ℕ → Set X, (∀ n, MeasurableSet[extRecord χ W L N] (T n) ∧ M (T n) < ∞) ∧
    ∀ᵐ x ∂M, ∃ n, x ∈ T n
  lim : ∀ φ : Test U, ∀ᵐ x ∂M, Tendsto (fun k => L x (cutT φ (χ k (inner (W x))))) atTop
    (𝓝 (inn χ (inner (W x)) φ (L x)))
  first : ∀ E : Set X, MeasurableSet[extRecord χ W L N] E → M E < ∞ → ∀ φ : Test U,
    (∫ x in E, cis (inn χ (inner (W x)) φ (L x)) ∂M) =
      ∫ x in E, charGaussian (innerDatum (W x) * ∫ z in points (inner (W x)), φ z)
        (greenCov (points (inner (W x))) φ φ) ∂M
  layer : ∀ E : Set X, MeasurableSet[layerRecord χ W L N] E → M E < ∞ → ∀ φ : Test U,
    (∫ x in E, cis (inn χ (inner (W x)) φ (L x)) ∂M) =
      ∫ x in E, charGaussian (∫ z, layerMean (inner (W x)) (layerAt W L x) z * φ z)
        (greenCov (points (inner (W x)) \ (layerAt W L x).trace) φ φ) ∂M

end Record

/-- The generations up to the depth of the parent, and the field without its part in the cell. -/
def nodeRecord (χ : ℕ → Window → PlaneTest) (U : Window) (c : ℝ) (i : ℕ) (t : List ℕ) :
    MeasurableSpace (Fld U) :=
  P1013.generationPast U c t.length ⊔
  ⨆ φ : Test U, MeasurableSpace.comap
    (fun h => h φ - inn χ (nodeState U c h (i :: t)).1 φ h) inferInstance

/-- Freshness in the cell of one address of the tree, with no walls. -/
def NodeFresh (χ : ℕ → Window → PlaneTest) : Prop :=
  ∀ U : Window, S43.BoundedDisk U → ∀ (c : ℝ) (i : ℕ) (t : List ℕ),
    let M := (gffLaw U fun _ => c).restrict {h | ActiveNode U c h (i :: t)}
    (∀ φ : Test U, ∀ᵐ h ∂M, Tendsto (fun k => h (cutT φ (χ k (nodeState U c h (i :: t)).1)))
      atTop (𝓝 (inn χ (nodeState U c h (i :: t)).1 φ h))) ∧
    (∀ E : Set (Fld U), MeasurableSet[nodeRecord χ U c i t] E → ∀ φ : Test U,
      (∫ h in E, cis (inn χ (nodeState U c h (i :: t)).1 φ h) ∂M) =
        ∫ h in E, charGaussian ((nodeState U c h (i :: t)).2 *
          ∫ z in points (nodeState U c h (i :: t)).1, φ z)
          (greenCov (points (nodeState U c h (i :: t)).1) φ φ) ∂M) ∧
    ∀ E : Set (Fld U), MeasurableSet[nodeRecord χ U c i t ⊔
        MeasurableSpace.comap (fun h => nodeLayer U c h (i :: t)) inferInstance] E →
      ∀ φ : Test U,
      (∫ h in E, cis (inn χ (nodeState U c h (i :: t)).1 φ h) ∂M) =
        ∫ h in E, charGaussian
          (∫ z, layerMean (nodeState U c h (i :: t)).1 (nodeLayer U c h (i :: t)) z * φ z)
          (greenCov (points (nodeState U c h (i :: t)).1 \ (nodeLayer U c h (i :: t)).trace) φ φ) ∂M

/-- Every slot of the signed disk system is fresh given the outside record. -/
def DiskFresh (χ : ℕ → Window → PlaneTest) : Prop :=
  ∀ U : Window, S43.BoundedDisk U → ∀ (m : ℤ) (n : ℕ),
    IsFresh χ (fun h : Fld U => selectedWall (signedDiskSystem U (integerHeight m) h) n)
      (fun h => normal U (selectedWall (signedDiskSystem U (integerHeight m) h) n) h)
      (fun h => wallCounting (signedDiskSystem U (integerHeight m) h))
      ((gffLaw U fun _ => integerHeight m).restrict
        {h | (signedDiskSystem U (integerHeight m) h n).isSome})

def SphereFresh (χ : ℕ → Window → PlaneTest) (Q : Measure WallSample) : Prop :=
  IsFresh χ (Prod.snd : PalmSample → S10.Wall) sphereLift (fun x => wallCounting x.1.2)
    (wallCampbell Q)

/-- What is used of almost every counted wall, with one height for each slot. -/
structure PalmFacts (x : PalmSample) (κ : ℕ → ℝ) : Prop where
  level : Level P1223.good (inner x.2) (innerDatum x.2) (restrictField (inner x.2) (sphereLift x))
  cells : points (inner x.2) \ (layerAt Prod.snd sphereLift x).trace =
    points (childWindow x.1.2 x.2 (innerSide x.2))
  null : volume (points (inner x.2) \ points (childWindow x.1.2 x.2 (innerSide x.2))) = 0
  height : ∀ n X, x.1.2 n = some X → DirectChild x.1.2 x.2 (innerSide x.2) X →
    κ n = innerDatum x.2 + 2 * heightGap ∨ κ n = innerDatum x.2 - 2 * heightGap
  mean : ∀ᵐ z : ℂ, z ∈ points (inner x.2) →
    layerMean (inner x.2) (layerAt Prod.snd sphereLift x) z =
      childValue x.1.2 x.2 (innerSide x.2) κ (innerDatum x.2) z

end CriticalFK.P1205
