import CriticalFK.S07DefsContinuations
import CriticalFK.ST3CLE
import CriticalFK.S07DefsNesting

/-! The actual recursive disk cutting, driven by one auxiliary field and
fresh independent boundary-length fractions. Null children stay absent. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

def freshTreeUniforms : Measure (Node → ℝ) :=
  Measure.infinitePi (fun _ : Node => volume.restrict (Ioo (0 : ℝ) 1))

/-- First child index is the head. Descending recursion transports the SAME
auxiliary distribution with charge zero and composes into the ancestor. -/
def descend (U : Node → ℝ) : Node → Option LaunchState → Node → Option LaunchState
  | _, none, _ => none
  | _, some s, [] => some s
  | v, some s, j :: rest =>
    match s.branch.exploration.offspring j with
    | none => none
    | some ch => descend U (v ++ [j]) (some (childLaunch s ch (U (v ++ [j])))) rest

def recursiveStates (d : S05.D) (c : ℝ) (J : Fld dWin) (U : Node → ℝ) :
    Node → Option LaunchState :=
  descend U [] (some (initialLaunch (freshMarked d (U [])) c J))

def recursiveDomain (F : Node → Option LaunchState) (v : Node) : Set ℂ :=
  match F v with | none => ∅ | some s => s.intoAncestor '' IGBlueprint.D

def recursivePerimeter (F : Node → Option LaunchState) (v : Node) : ℝ :=
  match F v with | none => 0 | some s => (s.branch.parent.disk.1.2.2 univ).toReal

def positiveNode (F : Node → Option LaunchState) (v : Node) : Bool :=
  match v.getLast? with
  | none => false
  | some j => match F v.dropLast with
    | none => false
    | some s => match s.branch.exploration.offspring j with
      | none => false | some ch => ch.positive

abbrev LoopEnumerator := ST3.LoopCollection → ℕ → Option (ST3.NonconstantLoop × ℕ)

def IsLoopEnumerator (e : LoopEnumerator) : Prop :=
  Measurable e ∧ ∀ Γ,
    (∀ p, p.2 < Γ.multiplicity p.1 ↔ ∃ n, e Γ n = some p) ∧
    (∀ n m p, e Γ n = some p → e Γ m = some p → n = m)

/-- ONE globally measurable enumerator, rather than arbitrary separate enumerations
for each CLE sample. -/
def loopEnumerator : LoopEnumerator :=
  if h : ∃ e, IsLoopEnumerator e then h.choose else fun _ _ => none

/-- The nested CLE input is owned by ST3. Occurrences, including repeated
values, are enumerated only after the law is supplied. -/
def loopAt (Γ : ST3.LoopCollection) (n : ℕ) : Set ℂ :=
  match loopEnumerator Γ n with
  | none => ∅
  | some p => OnePoint.some ⁻¹' p.1.val.trace

def tilingRecord (d : S05.D) (F : Node → Option LaunchState)
    (Γ : ST3.LoopCollection) : TilingRecord where
  present v := (F v).isSome
  positive := positiveNode F
  perimeter := recursivePerimeter F
  domain := recursiveDomain F
  area := d.1.2.1
  discovery v := Encodable.encode v
  loops := loopAt Γ

abbrev RecursiveInput := S05.D × Fld dWin × (Node → ℝ)

def recursiveInputLaw (s c : ℝ) : Measure RecursiveInput :=
  (S05.K 2 s).prod ((gffLaw dWin (fun _ => c)).prod freshTreeUniforms)

/-- The field/branch hierarchy is explicit. The CLE coordinate is supplied by
the coupling theorem; it cannot be sampled independently of the same J. -/
def treeStates (c : ℝ) (w : RecursiveInput) : Node → Option LaunchState :=
  recursiveStates w.1 c w.2.1 w.2.2

def recursiveTiling (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) : TilingRecord :=
  tilingRecord w.1.1 (treeStates c w.1) w.2

def IsRecursiveCoupling (s c : ℝ)
    (Q : Measure (RecursiveInput × ST3.LoopCollection)) : Prop :=
  IsProbabilityMeasure Q ∧ Q.map Prod.fst = recursiveInputLaw s c ∧
  (∀ᵐ w ∂Q, SignedNesting c w.1.2.1 w.2) ∧
  ∃ ν : ProbabilityMeasure ST3.LoopCollection,
    S43.IsNestedCLE4In (S43.disk 1) ν ∧ Q.map Prod.snd = (ν : Measure _) ∧
    (∀ᵐ w ∂Q, ∀ v st, treeStates c w.1 v = some st →
      ∀ j ch, st.branch.exploration.offspring j = some ch → ch.positive = true →
        ∃ i : ST3.Occurrence w.2,
          OnePoint.some '' (st.intoAncestor '' (ch.image '' Icc 0 ch.perimeter)) =
            (ST3.occurrenceLoop i).trace)

/-- Selected coupled law, with a zero fallback. Existence is P5.7's recursive
construction obligation, not an assumed fact in the sampler. -/
def recursiveCoupling (s c : ℝ) : Measure (RecursiveInput × ST3.LoopCollection) :=
  if h : ∃ Q, IsRecursiveCoupling s c Q then h.choose else 0

/-- The law of the records, for identities of laws and total mass only. Mesh, areas and
the loops read uncountably many points of the domains: "almost surely" about them is
said on the coupling, for `recursiveTiling c w`. -/
def tilingLaw (s c : ℝ) : Measure TilingRecord :=
  (recursiveCoupling s c).map (recursiveTiling c)

example (Γ : ST3.LoopCollection) (n : ℕ) (h : loopEnumerator Γ n = none) :
    loopAt Γ n = ∅ := by simp [loopAt, h]
example (U : Node → ℝ) (v : Node) : descend U v none [] = none := rfl
example (d : S05.D) (c : ℝ) (J : Fld dWin) (U : Node → ℝ) :
    recursiveStates d c J U [] = some (initialLaunch (freshMarked d (U [])) c J) := rfl

end CriticalFK.S07
