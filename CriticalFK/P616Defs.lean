import CriticalFK.S49Statements3
import CriticalFK.S43Statements
import CriticalFK.P47Shift

/-! P616, definitions for E3. A disk with loops and the sphere with loops are put on ONE sample space, such that they agree in a large window up to a dilation
and a rotation `z ↦ c z` (`Seen`, `Coupling`). The cut of the sphere is compared there with the cut of the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P616
open S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- The sphere with its loops. -/
abbrev Ball := CField × LoopCollection
def ballLaw : Measure Ball := twoEnded.prod whole

/-- `z ↦ c z` on the sphere. -/
def turn (c : ℂ) : Sph → Sph := atInfinity fun z => c * z

/-- The disk `x` and the sphere `y` agree on `|z| < e^K`, where the point `z` of the sphere is the point `c z` of the disk. -/
structure Seen (K : ℝ) (c : ℂ) (x : Core) (y : Ball) : Prop where
  scale : c ≠ 0 ∧ ‖c‖ * Real.exp K < 1
  field : restrictField (coreWin K) y.1 = chg 2 (coreWin K) (fun z => c * z) x.1
  loops : ∃ b : {i : Occurrence y.2 // (occurrenceLoop i).trace ⊆ S43.disk (Real.exp K)} ≃
      {i : Occurrence x.2 // (occurrenceLoop i).trace ⊆ S43.disk (‖c‖ * Real.exp K)},
    ∀ i, (occurrenceLoop (b i).1).trace = turn c '' (occurrenceLoop i.1).trace

/-- The areas in the window `[a, 1/a]`. -/
def areaWin (a : ℝ) : Set ℝ≥0∞ := Icc (ENNReal.ofReal a) (ENNReal.ofReal a⁻¹)

/-- **The coupling**: above the sphere `y` there is a sequence of disks `x j` with perimeters `l j → 0`. On the event `S j` the disk has (a part of) the law
`l⁻² D°(l) ⊗ nest` and agrees with the sphere up to `e^{K j}`. Nothing is lost on the sphere; of the disks with areas in a compact window only a small mass
is lost. -/
def Coupling : Prop := ∃ (l K : ℕ → ℝ) (κ : Kernel Ball (ℕ → Core)) (S : ℕ → Set (Ball × (ℕ → Core))),
  IsMarkovKernel κ ∧ (∀ j, 0 < l j) ∧ Tendsto l atTop (𝓝 0) ∧ Tendsto K atTop atTop ∧ (∀ j, MeasurableSet (S j)) ∧
  (∀ j, ((ballLaw ⊗ₘ κ).restrict (S j)).map (fun ω => ω.2 j) ≤ ENNReal.ofReal (l j ^ (-2 : ℝ)) • coreLaw (l j)) ∧
  (∀ᵐ ω ∂ballLaw ⊗ₘ κ, (∀ j, ω ∈ S j → ∃ c, Seen (K j) c (ω.2 j) ω.1) ∧ (∀ᶠ j in atTop, ω ∈ S j) ∧
    Tendsto (fun j => mass 2 (ω.2 j).1) atTop (𝓝 (mass 2 ω.1.1))) ∧
  ∀ a ∈ Ioo (0 : ℝ) 1, Tendsto (fun j => (ENNReal.ofReal (l j ^ (-2 : ℝ)) • coreLaw (l j)) {x | mass 2 x.1 ∈ areaWin a} -
    (ballLaw ⊗ₘ κ) {ω | ω ∈ S j ∧ mass 2 (ω.2 j).1 ∈ areaWin a}) atTop (𝓝 0)

/-! ## Holes -/

/-- The inner half of a cut at `L` with the root `p`. -/
structure Inner (W : Window) (h : Fld W) (Γ : LoopCollection) (L : Loop) (p : ℂ) (I : Core) : Prop where
  simple : L.IsSimple
  around : S08.surroundsZero L
  sub : L.trace ⊆ pt '' points W
  chart : ∃ b, RingChart 0 (inside L) (flat L.trace) p b ∧ I.1 = chg 2 pWin b h ∧ LoopsThrough b (ring 0) (pt '' inside L) Γ I.2 ∧
    (S41.area 2 I.1).map b = (S41.area 2 h).restrict (inside L)
  finite : (0 < perim 2 I.1 ∧ perim 2 I.1 < ⊤ ∧ mass 2 I.1 < ⊤) ∧ S04.CircleLength (circleLen 2 I.1) (perim 2 I.1).toReal
  charted : Charted I.1

/-- The sphere seen after `z ↦ 1/z`. -/
def FlipOf (y y' : Ball) : Prop := y'.1 = chg 2 deletedPlane inv y.1 ∧
  ∃ b : Occurrence y'.2 ≃ Occurrence y.2, ∀ i, (occurrenceLoop (b i)).trace = invSphere '' (occurrenceLoop i).trace

/-- What is known about a loop `L` of the sphere from the disks: both sides can be read from inside, and some disk which agrees with the sphere around `L`
has a cut at the image of `L`. -/
structure Ready (y : Ball) (L : Loop) : Prop where
  good : P47.CriticalGood y.1
  finite : mass 2 y.1 < ⊤
  disjoint : y.2.IsSimpleDisjoint
  near : ∃ p I, Inner deletedPlane y.1 y.2 L p I
  far : ∃ y' : Ball, FlipOf y y' ∧ ∃ (L' : Loop) (p' : ℂ) (I' : Core), L'.trace = invSphere '' L.trace ∧ Inner deletedPlane y'.1 y'.2 L' p' I'
  disk : ∃ (K : ℝ) (c : ℂ) (x : Core) (M : Loop) (q : ℂ) (O : Rim) (I : Core), Seen K c x y ∧ L.trace ⊆ S43.disk (Real.exp K) ∧
    M.trace = turn c '' L.trace ∧ LoopHole pWin (pt 1) x.1 x.2 M q O I

/-- Loops around arbitrarily large disks. -/
def Unbounded (Γ : LoopCollection) : Prop :=
  ∀ R : ℝ, ∃ i : Occurrence Γ, S43.disk R ⊆ loopInterior (occurrenceLoop i) ∧ pole ∉ (occurrenceLoop i).trace

/-- All cuts of the sphere exist. -/
def Holes : Prop := ∀ᵐ y ∂ballLaw, ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
  ∀ p ∈ flat (occurrenceLoop i).trace, ∃ O I, LoopHole deletedPlane pole y.1 y.2 (occurrenceLoop i) p O I

/-! ## Tests of the outside -/

/-- A continuous test of the outside: finitely many values of the field on rings with positive inner radius, and the loops. -/
structure Probe where
  k : ℕ
  n : Fin k → ℕ
  pos : ∀ i, 0 < radius (n i)
  φ : ∀ i, Test (ringWin (radius (n i)))
  f : Fin k → ℝ → ℝ
  cont : ∀ i, Continuous (f i)
  bd : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1
  g : LoopCollection → ℝ
  gcont : Continuous g
  gbd : ∀ Γ, 0 ≤ g Γ ∧ g Γ ≤ 1

def Probe.val (Φ : Probe) (O : Rim) : ℝ≥0∞ := ENNReal.ofReal (Φ.g O.2.2 * ∏ i, Φ.f i (O.2.1 (Φ.n i) (Φ.φ i)))

/-- The identity of a free inside for continuous tests with weights `w m`, which are functions of the outside and see everything. -/
def Limited (J : Measure (Rec deletedPlane)) : Prop := ∃ w : ℕ → Rim → ℝ≥0∞, (∀ m, Measurable (w m)) ∧
  (∀ᵐ r ∂J, ∃ m, w m r.rim ≠ 0 ∧ w m r.rim ≠ ⊤) ∧ (∀ m, ∫⁻ r, w m r.rim * gauge r.core.1 ∂J < ⊤) ∧
  ∀ (m : ℕ) (Φ : Probe) (G : Core → ℝ≥0∞), Measurable G → (∀ I, G I ≤ 1) →
    ∫⁻ r, w m r.rim * Φ.val r.rim * (gauge r.core.1 * G r.core) ∂J =
      ∫⁻ r, w m r.rim * Φ.val r.rim * refresh (fun I => gauge I.1 * G I) r.core ∂J

/-! ## Area and number of the loops, read from the outside -/

/-- Area of the outside. -/
def rimArea (O : Rim) : ℝ≥0∞ := ⨆ n, if ‖O.1‖ ≤ radius n then mass 2 (O.2.1 n) else 0

/-- Loops around 0 in the window which surround `L` and have at least the area `a` outside. -/
def bigger (a : ℝ) (W : Window) (h : Fld W) (Γ : LoopCollection) (L : Loop) : ℕ∞ :=
  {i : Occurrence Γ | S08.surroundsZero (occurrenceLoop i) ∧ (occurrenceLoop i).trace ⊆ pt '' points W ∧ L.trace ⊆ loopInterior (occurrenceLoop i) ∧
    ENNReal.ofReal a ≤ S41.area 2 h (outside W (occurrenceLoop i))}.encard

end CriticalFK.P616
