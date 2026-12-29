import CriticalFK.S11DefsDepths
import CriticalFK.S11DefsCallers
import CriticalFK.S10DefsPalm

/-! Conditional-extension experiment and common shield/caller readouts.
The only variable global-depth reader is specified by its shortest-route
formula: this is an adapter, not a second S10 wall-system definition. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

abbrev ExtensionArray := ℕ → S10.AuxiliaryField

def ConditionalMarginals (U : Window)
    (κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray) : Prop :=
  ∀ n, ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U),
    (κ x).map (fun a => a n) = S10.exteriorKernel U x

/-- Both parities, with the owner's wall identities unchanged. -/
def comparisonWalls (J : S10.AuxiliaryField) : S10.WallSystem :=
  fun n => if n % 2 = 0 then S10.walls true J (n / 2) else S10.walls false J (n / 2)

abbrev DepthReader := S10.WallSystem → ℕ → ℕ → ℕ∞

/-- Exact interface for S10 graph depth: start anywhere on the chosen rim,
end anywhere on the destination wall, minimize actual full-wall changes.
No finite-depth or separator theorem is assumed here. -/
def IsGraphDepth (d : DepthReader) : Prop :=
  ∀ S root j, d S root j =
    ⨅ x : {x : Sph // x ∈ wallTrace S root},
      ⨅ y : {y : Sph // y ∈ wallTrace S j},
        localWallDistance S univ (root, x.val) (j, y.val)

def RingSeparates (J : S10.AuxiliaryField) (root : ℕ) (p q : Sph) : Prop :=
  ∃ W, comparisonWalls J root = some W ∧ S10.WallParity false W ∧
    ((p ∈ W.left ∧ q ∈ W.right) ∨ (q ∈ W.left ∧ p ∈ W.right))

def Buffered (K : Set ℂ) (U : Window) (p q : Sph) : Prop :=
  IsCompact K ∧ K ⊆ points U ∧ p ≠ q ∧ p ∉ onSphere U ∧ q ∉ onSphere U

def callerFrom (d : DepthReader) (J : S10.AuxiliaryField)
    (root n : ℕ) (s : Side) (a : List ℕ) : UnroutedCaller :=
  let W := S10.selectedWall (comparisonWalls J) n
  let V := S10.sideWindow W s
  let h := restrictField V (S10.liftAtWall J W)
  ⟨S10.rootNode V (W.datum s / S10.heightGap) h, a,
    if a = [] then 0 else if Even a.length then 2 else 1,
    decide (s = .left), (d (comparisonWalls J) root n).toNat + a.length⟩

def CanonicalCaller (d : DepthReader) (J : S10.AuxiliaryField)
    (root : ℕ) (C : UnroutedCaller) : Prop :=
  ∃ n s a W, comparisonWalls J n = some W ∧ S10.WallParity false W ∧
    (n = root ∨ Disjoint (wallTrace (comparisonWalls J) root) (W.side s)) ∧
    C = callerFrom d J root n s a ∧ C.node.present = true

structure SharedShield where
  size : ℕ
  arcs : Fin (size + 1) → DirectedPortion
  vertex : ℕ → Fin (size + 1) → ℕ
  basepoint : Fin (size + 1) → Sph
  comparison : Set Sph
  inside : Set Sph
  distinguished : ℕ → Option ℕ

def SharedShield.at (H : SharedShield) (s : ℕ) : Shield :=
  ⟨H.size, fun i => ⟨H.vertex s i, H.arcs i⟩, H.basepoint,
    H.comparison, H.inside, H.distinguished s⟩

def ShieldGeometry (J : ExtensionArray) (H : SharedShield) : Prop :=
  (∀ s, (H.at s).Valid (comparisonWalls (J s))) ∧
  ∃ γ : DirectedPortion, γ.start = γ.finish ∧
    γ.trace = ⋃ i, (H.arcs i).trace ∧
    ∀ z ∈ H.inside, ∀ w ∉ H.comparison,
      ¬ w ∈ connectedComponentIn γ.traceᶜ z

def shieldDifferences (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) (s : ℕ) : Fin (H.size + 1) → ℤ :=
  fun i => ((d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat : ℤ) -
    ((d (comparisonWalls (J s)) (roots s) (H.vertex s 0)).toNat : ℤ)

def localArcDepth (d : DepthReader) (J : S10.AuxiliaryField) (root : ℕ)
    (a : DirectedPortion) : ℕ∞ :=
  ⨅ i : {i : ℕ // a.Nontrivial ∧ a.trace ⊆ wallTrace (comparisonWalls J) i},
    d (comparisonWalls J) root i.val

/-- Finitely many depth arrays. The mask reads the arcs of copy 0; that every copy has
the same arcs inside the shield is `S10.P6_1_local` with the finite reachability in
`ShieldAt` (`P221.relativeArraysWithSupport_of_localWalls`), not a clause here. -/
def RelativeArrays (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) : Prop :=
  (range (shieldDifferences d J roots H)).Finite ∧
  ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
    (range (fun s => fun a : DirectedPortion =>
      if a.Nontrivial ∧ a.trace ⊆ H.inside ∧
          localArcDepth d (J 0) (roots 0) a < ⊤ then
        ((localArcDepth d (J s) (roots s) a).toNat : ℤ) - origins s else 0)).Finite

/-- Side-gasket equality and the SINGLE real lift, in physical height units. -/
def CommonSideGasket (J : ExtensionArray) (B : Window) (V : Set Sph) : Prop :=
  ∃ bases : ℕ → S10.Wall, ∃ sides : ℕ → Side,
    (∀ s, S10.Occurs (S10.walls false (J s)) (bases s)) ∧
    (∀ s, S10.sideCarpet (S10.walls false (J s)) (bases s) (sides s) ∩ V =
      S10.sideCarpet (S10.walls false (J 0)) (bases 0) (sides 0) ∩ V) ∧
    ∀ s, restrictField B
      (shift (S10.liftAtWall (J s) (bases s)) (-(bases s).datum (sides s))) =
      restrictField B
      (shift (S10.liftAtWall (J 0) (bases 0)) (-(bases 0).datum (sides 0)))

def CommonInternalAt (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (U : Window) (z : ℂ) : Prop :=
  ∃ C : ℕ → UnroutedCaller,
    (∀ s, CanonicalCaller d (J s) (roots s) (C s) ∧
      z ∈ points (C s).node.domain ∧ InternalCaller (C s) (points U)) ∧
    ∀ s, SameInternalHierarchy (C s) (C 0)

/-- The last clause is the finite reachability which the construction supplies
(`L6_10_shields`): without it the finite minimum in `DepthFormula` fails for a shield
around unreachable walls, where interception holds trivially, and E6.4 speaks of every
such family of shields. -/
def ShieldAt (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (U : Window) (z : ℂ) (V B : Window) (shields : List SharedShield) : Prop :=
  z ∈ points V ∧ IsCompact (closure (points B)) ∧
  closure (points V) ⊆ points B ∧ closure (points B) ⊆ points U ∧
  shields ≠ [] ∧ (∀ H ∈ shields, H.comparison ⊆ onSphere B ∧
    ShieldGeometry J H ∧ CommonSideGasket J B H.inside) ∧
  (∀ s i, wallTrace (comparisonWalls (J s)) i ∩ onSphere V ⊆
    ⋃ H ∈ shields, H.inside) ∧
  (∀ H ∈ shields, ∀ s,
    SameWallInterception (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s)) ∧
  ∀ s i, (comparisonWalls (J s) i).isSome →
    d (comparisonWalls (J s)) (roots s) i < ⊤

def LocalShields (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (K : Set ℂ) (U : Window) : Prop :=
  ∀ z ∈ K, CommonInternalAt d J roots U z ∨
    ∃ V B shields, ShieldAt d J roots U z V B shields ∧
      ∀ H ∈ shields, RelativeArrays d J roots H ∧
        ∀ s, DepthFormula (comparisonWalls (J s))
          (d (comparisonWalls (J s)) (roots s)) (H.at s)

def FiniteCallerPatterns (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (K : Set ℂ) (U : Window) : Prop :=
  ∃ V : Window, K ⊆ points V ∧ closure (points V) ⊆ points U ∧
    ∃ origins : ℕ → DepthOrigins, ValidDepthOrigins K U origins ∧
    ∃ patterns : List CellPattern,
      ∀ s C, CanonicalCaller d (J s) (roots s) C →
        CrossingCaller C (points V) (points U) →
        restrictCaller C V (origins s) ∈ patterns

example (J : ExtensionArray) (d : DepthReader) (roots : ℕ → ℕ) (U : Window) :
    LocalShields d J roots ∅ U := by simp [LocalShields]
example (H : SharedShield) (s : ℕ) (i : Fin (H.size + 1)) :
    ((H.at s).arcs i).arc = H.arcs i := rfl

end CriticalFK.S11
