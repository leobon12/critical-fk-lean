import CriticalFK.S03DefsDisks
import CriticalFK.ST1Interfaces

/-! The Tutte construction is specified by its actual flag-side permutations.
Existence of the target map and invariance are statements, not definition fields. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.S03
open ST1

def seam {n : ℕ+} (M : Decorated n) (t : Flag n) : Flag n :=
  across M.1.val (if t.1.1 ∈ M.2 then 0 else 2) t

abbrev TutteTriangle {n : ℕ+} (M : Decorated n) :=
  Quotient (Relation.EqvGen.setoid (fun t u : Flag n => seam M t = u))

def triangleOf {n : ℕ+} (M : Decorated n) (t : Flag n) : TutteTriangle M :=
  Quotient.mk _ t

def triangleFlag {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) : Flag n :=
  if q.out.2 = decide (q.out.1.1 ∉ M.2) then q.out else seam M q.out

abbrev TutteSide {n : ℕ+} (M : Decorated n) := Flag n ⊕ TutteTriangle M

/-- Face rotation lists the two crossed links and the monochromatic base. -/
def tutteNext {n : ℕ+} (M : Decorated n) : TutteSide M → TutteSide M
  | .inl t => if t.2 = decide (t.1.1 ∉ M.2) then .inl (seam M t) else .inr (triangleOf M t)
  | .inr q => .inl (triangleFlag M q)

def tutteFlip {n : ℕ+} (M : Decorated n) : TutteSide M → TutteSide M
  | .inl t => .inl (across M.1.val 1 t)
  | .inr q => .inr (triangleOf M
      (across M.1.val (if (triangleFlag M q).1.1 ∈ M.2 then 2 else 0) (triangleFlag M q)))

/-- A relation between two existing ST1 maps. The face/edge permutations,
crossed links and directed root are all transported, so this is not just equality
of counts or weights. -/
def TutteRelation {n : ℕ+} (M : Decorated n) (T : ColoredSphere) : Prop :=
  ∃ e : Dart T.1 ≃ TutteSide M,
    (∀ a, e (edgeFlip T.1 a) = tutteFlip M (e a)) ∧
    (∀ a, e (faceRotation (representative T.2.val).1.val a) = tutteNext M (e a)) ∧
    (∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t) ∧
    e (root T.1) = .inl (root n, false)

def bluePerimeter {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) : ℕ :=
  (Finset.univ.filter (fun t : Flag n =>
    (interfaceGraph M.1.val M.2).connectedComponentMk t = L ∧ t.1.1 ∈ M.2)).card / 2

def redPerimeter {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) : ℕ :=
  (Finset.univ.filter (fun t : Flag n =>
    (interfaceGraph M.1.val M.2).connectedComponentMk t = L ∧ t.1.1 ∉ M.2)).card / 2

/-- Component of the complement of THIS loop, hence includes all nested regions.
The primal corner of any incident flag lies on its blue side. -/
def blueSide {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) : Set (FlagSphere M.1.val) :=
  connectedComponentIn (interfaceTrace M.1.val M.2 L)ᶜ
    (flagInclusion M.1.val L.out (triangleCorner 0))

def blueArea {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) : ℝ :=
  (area M.1.val (blueSide M L)).toReal

def loopTest {n : ℕ+} (ψ : ℝ × ℝ → ℝ) (M : ST1.F n) : ℝ :=
  ∑ L : Interface (representative M).1.val (representative M).2,
    ψ (bluePerimeter (representative M) L / B n, blueArea (representative M) L)

def loopIntensity (n : ℕ) (ψ : ℝ × ℝ → ℝ) : ℝ := if hn : 0 < n then
  ∫ M, loopTest ψ M ∂ST1.FiniteModel.finiteModelMeasure ⟨n, hn⟩ else 0

def loopTypeCount {n : ℕ+} (k l : ℕ) (M : ST1.F n) : ℕ :=
  (Finset.univ.filter (fun L : Interface (representative M).1.val (representative M).2 =>
    bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l)).card

/-- Compactly supported tests on the relative domain (0,∞)×[0,1].
Only values in that domain or at perimeter zero are used. -/
def IsIntensityTest (ψ : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1) ∧ (∀ u ∈ Icc (0:ℝ) 1, ψ (0,u) = 0) ∧
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ s u, u ∈ Icc (0:ℝ) 1 →
    s ∉ Icc a b → ψ (s,u) = 0

def limitingIntensity (ψ : ℝ × ℝ → ℝ) : ℝ :=
  1 / (2*Real.pi^2) * ∫ s in Ioi (0:ℝ),
    ∫ u in Icc (0:ℝ) 1, ψ (s,u) / s^5 * d s u * d s (1-u)

example {n : ℕ+} (M : Decorated n) (t : Flag n) (ht : t.2 ≠ decide (t.1.1 ∉ M.2)) :
    tutteNext M (.inl t) = .inr (triangleOf M t) := by simp only [tutteNext, if_neg ht]
example : loopIntensity 0 (fun _ => 1) = 0 := by simp [loopIntensity]
example (n : ℕ) : loopIntensity n (fun _ => 0) = 0 := by
  simp [loopIntensity, loopTest]
end CriticalFK.S03
