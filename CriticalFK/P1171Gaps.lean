import CriticalFK.P1171Cell
import CriticalFK.P1171Parent
import CriticalFK.P1150Stable

/-! P1171: the interfaces between the probability part and the analytic part. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1171
open S10 P801 P1080 P202

/-- One countable family of stable bounded windows which separates compact sets from the
complements of their open neighbourhoods. Stability is what makes the exterior tests determine
the boundary values (`P801.StableWindow`). -/
def stab : ℕ → Window := P1150.exists_stable_family.choose

theorem stab_stable (n : ℕ) : StableWindow (stab n) ∧ Bornology.IsBounded (points (stab n)) :=
  P1150.exists_stable_family.choose_spec.1 n

theorem exists_stab {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (h : K ⊆ O) :
    ∃ n, K ⊆ points (stab n) ∧ closure (points (stab n)) ⊆ O :=
  P1150.exists_stable_family.choose_spec.2 K O hK hO h

/-- The marked wall, and the tests inside its side `t` which avoid `D`. -/
@[instance_reducible] def sideExt (t : Side) (D : Window) (L : Marked → PlaneField) : MeasurableSpace Marked :=
  MeasurableSpace.comap Prod.snd inferInstance ⊔
  ⨆ φ : PlaneTest, MeasurableSpace.comap (fun y : Marked =>
    if tsupport φ ⊆ points (sideWindow y.2 t) ∧ Disjoint (tsupport φ) (points D)
      then L y φ else 0) inferInstance

/-- The event that the closed set of `D` lies in the random open set. -/
def below {Ω : Type} (D : Window) (E : Ω → Window) : Set Ω :=
  {ω | closure (points D) ⊆ points (E ω)}

/-- Avoidance form of locality, counted over the outer walls: for the windows `D` of the
countable stable family `stab` inside the marked side, the field in `D` given the marked wall, the field of its side off
`D`, AND the event `D ⊆⊆ E` (or its failure), is the harmonic extension plus a zero-boundary
field. The mean `g` does not see the event. -/
def CellFresh (Λ : Measure Marked) (t : Side) (L : Marked → PlaneField)
    (E : Marked → Window) : Prop :=
  ∀ n : ℕ, ∃ g : Marked → Fld (stab n),
    Measurable[sideExt t (stab n) L] g ∧
    (∀ᵐ y ∂Λ, closure (points (stab n)) ⊆ points (sideWindow y.2 t) →
      HarmonicMean (stab n) (g y)) ∧
    ∀ A, MeasurableSet[sideExt t (stab n) L ⊔ MeasurableSpace.generateFrom {below (stab n) E}] A →
      (∀ y ∈ A, closure (points (stab n)) ⊆ points (sideWindow y.2 t)) → Λ A < ∞ →
      ∀ φ : Test (stab n),
        (∫ y in A, cis (restrictField (stab n) (L y) φ) ∂Λ) =
          ∫ y in A, charGaussian (g y φ) (greenCov (points (stab n)) φ φ) ∂Λ

/-- Inside the selected cell the field has the constant mean `e` of the marked wall. -/
def CellMean (Λ : Measure Marked) (L : Marked → PlaneField) (E : Marked → Window)
    (e : S10.Wall → ℝ) : Prop :=
  ∀ A, MeasurableSet[MeasurableSpace.comap (fun y : Marked => (y.2, E y)) inferInstance] A →
    Λ A < ∞ → ∀ φ : PlaneTest, (∀ y ∈ A, tsupport φ ⊆ points (E y)) →
      (∫ y in A, cis (L y φ) ∂Λ) =
        ∫ y in A, charGaussian (∫ z, e y.2 * φ z) (greenCov (points (E y)) φ φ) ∂Λ

/-- `CellFresh` at one fixed parent window. -/
def FreshAt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (h : Ω → Fld U)
    (E : Ω → Window) : Prop :=
  ∀ n : ℕ, closure (points (stab n)) ⊆ points U → ∃ g : Ω → Fld (stab n),
    Measurable[exteriorRecord U (stab n) h] g ∧
    (∀ᵐ ω ∂P, HarmonicMean (stab n) (g ω)) ∧
    ∀ A, MeasurableSet[exteriorRecord U (stab n) h ⊔
        MeasurableSpace.generateFrom {below (stab n) E}] A → ∀ φ : Test (stab n),
        (∫ ω in A, cis (restrictField (stab n) (h ω) φ) ∂P) =
          ∫ ω in A, charGaussian (g ω φ) (greenCov (points (stab n)) φ φ) ∂P

/-- `CellMean` at one fixed parent window. -/
def MeanAt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (h : Ω → Fld U)
    (E : Ω → Window) (e : ℝ) : Prop :=
  ∀ A, MeasurableSet[MeasurableSpace.comap E inferInstance] A → ∀ φ : Test U,
    (∀ ω ∈ A, tsupport φ ⊆ points (E ω)) →
      (∫ ω in A, cis (h ω φ) ∂P) =
        ∫ ω in A, charGaussian (∫ z, e * φ z) (greenCov (points (E ω)) φ φ) ∂P

/-- Empty, or a side of a wall inside the side `t` of `V`. The pole may lie in both sides. -/
def CellShape (V : S10.Wall) (t : Side) (E : Window) : Prop :=
  E = ⊥ ∨ ∃ W s, S10.Wall.Valid W ∧ pole ∉ W.loop.trace ∧ W.side s ⊆ V.side t ∧
    E = sideWindow W s

/-- The premises on the two couplings and their two kernels over the field. -/
structure Pair (p : Bool) (Q R : Measure WallSample)
    (K L : Kernel AuxiliaryField WallSystem) : Prop where
  prelimQ : PreliminaryCoupling p Q
  prelimR : PreliminaryCoupling p R
  gibbsQ : FullSphereGibbs Q
  gibbsR : FullSphereGibbs R
  rootedQ : RootedPalmGibbs Q
  rootedR : RootedPalmGibbs R
  markovK : IsMarkovKernel K
  markovL : IsMarkovKernel L
  eqQ : auxiliaryLaw.compProd K = Q
  eqR : auxiliaryLaw.compProd L = R

/-- The counted law of the pair sample with a marked outer wall. -/
def pairMark (K L : Kernel AuxiliaryField WallSystem) : Measure Marked :=
  outerMark (auxiliaryLaw.compProd (K.prod L))

/-- The conclusion for one parent: a nonempty `E` lies in one cell of the first layer. -/
def InOneCell {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (c : ℝ)
    (h : Ω → Fld U) (E : Ω → Window) : Prop :=
  ∀ᵐ ω ∂P, (points (E ω)).Nonempty →
    ∃ i, CellIndex U (P38.rootLayer U c (h ω)) i ∧
      E ω ≤ S10.cell U (P38.rootLayer U c (h ω)) i

/-- A full record with free part `E` and constant mean `e` on `E`. -/
def HasRecord {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (U : Window)
    (h : Ω → Fld U) (E : Ω → Window) (e : ℝ) : Prop :=
  ∃ (𝒦 : MeasurableSpace Ω) (g : Ω → Fld U), FullRecord (mΩ := mΩ) 𝒦 P U h g E ∧
    ∀ᵐ ω ∂P, ∀ φ : Test U, tsupport φ ⊆ points (E ω) → g ω φ = ∫ z, e * φ z

end CriticalFK.P1171
