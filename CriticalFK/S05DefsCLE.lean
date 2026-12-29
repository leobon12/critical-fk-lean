import CriticalFK.S05DefsGeometry
import CriticalFK.ST3Soup

/-! Subcritical exploration decorations in ST3's existing loop space.
The central-charge-one intensity and outermost-cluster operation are imported,
not redefined. All selectors have fallbacks; their laws are separate targets.
This does not define another critical CLE4 or nested CLE4. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

abbrev BranchTree := ℕ → Geometry

def centralCharge (κ : ℝ) : ℝ := (3 * κ - 8) * (6 - κ) / (2 * κ)

def SubcriticalSoup (κ : ℝ) (P : Measure ST3.LoopCollection) : Prop :=
  IsProbabilityMeasure P ∧ ∀ f : ST3.Loop → ℝ≥0∞, Measurable f →
    (∫⁻ Γ, ST3.expNeg (ST3.loopSum Γ f) ∂P) =
      ST3.expNeg (ENNReal.ofReal (centralCharge κ) *
        ST3.brownianLoopIntegral (ST3.disk 1) (fun a => 1 - ST3.expNeg (f a)))

def subcriticalSoupLaw (κ : ℝ) : Measure ST3.LoopCollection :=
  if h : ∃ P, SubcriticalSoup κ P then h.choose else 0

def outermostLoops (S : ST3.LoopCollection) : ST3.LoopCollection :=
  if h : ∃ Γ, ST3.IsOuterBoundaryCollection S Γ then h.choose else ST3.emptyCollection

def simpleCLELaw (κ : ℝ) : Measure ST3.LoopCollection :=
  (subcriticalSoupLaw κ).map outermostLoops

def treeTarget (n : ℕ) : ℂ :=
  let q := (Encodable.decode (α := ℚ) n).getD (1 / 2)
  S04.circleFrom 1 (if 0 < q ∧ q < 1 then (q : ℝ) else 1 / 2)

def treeParent (n : ℕ) : MarkedD := (((0, 0, 0), 1), treeTarget n)

def TreeSpecification (κ : ℝ) (P : Measure BranchTree) : Prop :=
  IsProbabilityMeasure P ∧ (∀ n, P.map (fun g => g n) = branchLaw κ) ∧
  ∀ᵐ g ∂P, ∀ i j s,
    targetCollar (targetComponent (treeParent i) (g i) s) (treeTarget j) →
    ∃ t, physicalPart (treeParent i) (g i) s = physicalPart (treeParent j) (g j) t

def branchTreeLaw (κ : ℝ) : Measure BranchTree :=
  if h : ∃ P, TreeSpecification κ P then h.choose else 0

/-- A closed chronological loop, with a constant-loop fallback. Quotienting
uses ST3's circle-reparametrization quotient, not equality of physical traces. -/
def tourLoop (η : ℝ≥0 → ℂ) (a b : ℝ≥0) : ST3.Loop :=
  let f := AddCircle.liftIco (1 : ℝ) 0
    (fun u : ℝ => (OnePoint.some (η (a + (b - a) * u.toNNReal)) : ST3.Sphere))
  if h : Continuous f then ST3.loopOf ⟨f, h⟩
  else ST3.loopOf (ContinuousMap.const _ (OnePoint.some 0))

def HasTreeTours (g : BranchTree) (Γ : ST3.LoopCollection) : Prop :=
  ∀ a : ST3.NonconstantLoop, Γ.multiplicity a =
    if ∃ i n s t, (g i).excursion n = some (s, t) ∧
      tourLoop (parentTrace (treeParent i) (g i)) s t = a.val then 1 else 0

/-- The loops met by the branches to targets on the ORIGINAL boundary. This is not the
whole CLE: components cut off by the trunk without an arc of the original boundary are
never entered. The whole CLE is kept in `CLEBranch`. -/
def treeLoops (g : BranchTree) : ST3.LoopCollection :=
  if h : ∃ Γ, HasTreeTours g Γ then h.choose else ST3.emptyCollection

/-- Only loops contained in the open component are unexplored. The loops
already traced on its frontier are excluded. This keeps occurrence counts. -/
def residualLoop (f : ℂ → ℂ) (a : ST3.Loop) : ST3.Loop :=
  let h := fun q => (Quot.out a q).elim (OnePoint.infty : ST3.Sphere)
    (fun z => OnePoint.some (inverseChart f z))
  if hc : Continuous h then ST3.loopOf ⟨h, hc⟩
  else ST3.loopOf (ContinuousMap.const _ (OnePoint.some 0))

def ResidualSpecification (Γ : ST3.LoopCollection) (f : ℂ → ℂ)
    (Δ : ST3.LoopCollection) : Prop :=
  ∀ a : ST3.NonconstantLoop, (Δ.multiplicity a : ℝ≥0∞) =
    ∑' i : ST3.Occurrence Γ,
      if (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' (f '' IGBlueprint.D) ∧
          residualLoop f (ST3.occurrenceLoop i) = a.val then 1 else 0

def residualLoops (Γ : ST3.LoopCollection) (f : ℂ → ℂ) : ST3.LoopCollection :=
  if h : ∃ Δ, ResidualSpecification Γ f Δ then h.choose else ST3.emptyCollection

/-- Index 0 is the remaining target component. Index n+1 is the nth negative
component completed by s. Positive interiors receive fresh nested seeds. -/
def unexploredChart (g : BranchTree) (s : ℝ≥0) : ℕ → Option (ℂ → ℂ)
  | 0 => some (componentChart (targetComponent (treeParent 0) (g 0) s))
  | n + 1 => (rawCut 1 (treeParent 0) (g 0) n).bind fun c =>
      if c.positive = false ∧ c.time ≤ s then some c.chart else none

def unexploredLoops (g : BranchTree) (s : ℝ≥0) (n : ℕ) : ST3.LoopCollection :=
  match unexploredChart g s n with
  | none => ST3.emptyCollection
  | some f => residualLoops (treeLoops g) f

/-- Independent unit-domain seeds at every finite nesting address. They are
transplanted into encountered positive interiors by their component charts.
Existing nonnested CLE in negative components is handled by residualLoops. -/
def freshNestingLaw (κ : ℝ) : Measure (List ℕ → ST3.LoopCollection) :=
  Measure.infinitePi fun _ : List ℕ => simpleCLELaw κ

def treePast {F : Type} [MeasurableSpace F] (P : Measure F) (κ : ℝ)
    (t : ℝ≥0) : MeasurableSpace (F × BranchTree) :=
  ⨅ u : {u : ℝ≥0 // t < u}, nullCompletion (P.prod (branchTreeLaw κ))
    (MeasurableSpace.comap (fun p : F × BranchTree => (p.1, p.2 0))
      (MeasurableSpace.prod inferInstance (geometricPast u.val)))

def treeStopPast {F : Type} [MeasurableSpace F] (P : Measure F) (κ : ℝ)
    (σ : F × BranchTree → ℝ≥0) : MeasurableSpace (F × BranchTree) :=
  MeasurableSpace.generateFrom {A | ∀ t,
    MeasurableSet[treePast P κ t] (A ∩ {p | σ p ≤ t})}

example : centralCharge 4 = 1 := by norm_num [centralCharge]
example (g : BranchTree) (s : ℝ≥0) :
    unexploredChart g s 0 =
      some (componentChart (targetComponent (treeParent 0) (g 0) s)) := rfl
example (κ : ℝ) (h : ¬ ∃ P, SubcriticalSoup κ P) : subcriticalSoupLaw κ = 0 := by
  simp [subcriticalSoupLaw, h]

end CriticalFK.S05
