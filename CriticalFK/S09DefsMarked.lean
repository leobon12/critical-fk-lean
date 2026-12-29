import CriticalFK.S09DefsCounting
import CriticalFK.S03DefsGluing

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

instance sourceLoopMeasurable (x : FiniteSample) : MeasurableSpace (SourceLoop x) := ⊤

abbrev FiniteMarked := Σ x : FiniteSample, SourceLoop x × Bool

/-- Read a finite marked sample through its map with roots, a slot of a representative
of its loop, and the side. Mathlib's sigma-algebra on a Σ-type tests every fiber
separately; over the uncountable base `FiniteSample` this makes every set measurable
whose fibers are, so `finiteMarkedLaw` was no measure on it. -/
instance finiteMarkedMeasurable : MeasurableSpace FiniteMarked :=
  MeasurableSpace.comap
    (fun x : FiniteMarked => (x.1, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2))
    (inferInstance : MeasurableSpace (FiniteSample × ℕ × Bool × Bool × Bool))

abbrev SphereMarked := SphereSample × ST3.Loop × Bool

def finiteMarkedLaw (n : ℕ) : Measure FiniteMarked :=
  (finiteSphereLaw n).bind (fun x =>
    (∑ i : SourceLoop x, Measure.dirac i).prod S08.fairSide |>.map (Sigma.mk x))

def sphereMarkedLaw : Measure SphereMarked :=
  sphereSamplingLaw.bind (fun y => ((S08.loopCounting y.1.2).prod S08.fairSide).map
    (fun p => (y, p)))

def markedDegree (x : FiniteMarked) : ℕ :=
  if x.2.2 then S03.redPerimeter (ST1.representative x.1.2.1) x.2.1
  else S03.bluePerimeter (ST1.representative x.1.2.1) x.2.1

/-- The marked loop with a start flag of bit `false`, where a ring cut has to begin
(`S03.IsRingCut`). Repair: before, the start was the flag which
`Quot.out` picks. If its bit is `true` and the two perimeters differ, no cut exists and
`markedFillingArea` was 0 on both sides (proved: `P191.filling_zero`). The seam neighbour of
a flag is in the same loop and has the other bit. -/
def markedLoopRoot (x : FiniteMarked) : S03.MarkedLoop x.1.1 :=
  ⟨x.1.2.1, x.2.1, if x.2.1.out.2 = false then x.2.1.out
      else S03.seam (ST1.representative x.1.2.1) x.2.1.out, by
    split_ifs with h
    · exact x.2.1.out_eq
    · refine Eq.trans ?_ x.2.1.out_eq
      refine SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        ⟨fun e => ?_, Or.inr (Or.inr rfl)⟩
      have h2 := congrArg Prod.snd e
      revert h2
      unfold S03.seam ST1.across
      split_ifs <;> simp_all⟩

/-- The source side is read from the ACTUAL ring cut, including the chosen
fair side. The negligible central ring triangles are outside these fillings. -/
def markedFillingArea (x : FiniteMarked) (side : Bool) : ℝ :=
  let k := S03.bluePerimeter (ST1.representative x.1.2.1) x.2.1
  let l := S03.redPerimeter (ST1.representative x.1.2.1) x.2.1
  match S03.selectedCut (markedLoopRoot x) k l with
  | none => 0
  | some q => (if side then (S03.diskVolume q.2.2 : ℝ)
      else (S03.diskVolume q.2.1 : ℝ)) / (2 * x.1.1)

def finiteWindowLaw (a b : ℝ) (n : ℕ) : Measure FiniteMarked :=
  (finiteMarkedLaw n).restrict {x | a ≤ markedDegree x / S03.B x.1.1 ∧
    markedDegree x / S03.B x.1.1 ≤ b}

def sphereWindowLaw (a b : ℝ) : Measure SphereMarked :=
  sphereMarkedLaw.restrict {y | a ≤ intrinsicLength y.1.1.1 y.2.1 ∧
    intrinsicLength y.1.1.1 y.2.1 ≤ b}

/-- A central marking is part of the coupling, not a permanently biased
choice of a single continuum loop. Both side marks are retained. -/
def MarkedComparison (x : ℕ → FiniteMarked) (y : SphereMarked) : Prop :=
  ∃ (H : ∀ n, Source (x n).1 ≃ₜ ST3.Sphere)
    (η : ℕ → ST3.ParametrizedLoop),
    (∀ n, PositivePlacement (x n).1 (H n)) ∧
    placedFlagMesh (fun n => (x n).1) H ∧
    FiniteWeakly (fun n => placedArea (x n).1 (H n)) (y.1.1.1.2 : Measure ST3.Sphere) ∧
    FullLoopComparison (fun n => (x n).1) y.1 H ∧
    (∀ n, Function.Injective (η n) ∧ Set.range (η n) = H n ''
      ST1.interfaceTrace (ST1.representative (x n).1.2.1).1.val
        (ST1.representative (x n).1.2.1).2 (x n).2.1) ∧
    Tendsto (fun n => ST3.dLoop (ST3.loopOf (η n)) y.2.1) atTop (𝓝 0) ∧
    (∀ side : Bool, Tendsto (fun n =>
      (placedArea (x n).1 (H n) (S08.sideDomain (ST3.loopOf (η n)) side)).toReal)
      atTop (𝓝 (((y.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain y.2.1 side)).toReal))) ∧
    (∀ i : Fin 3, Tendsto (fun n => H n ((x n).1.2.2.val i)) atTop (𝓝 (y.1.2 i))) ∧
    (∀ flip : Bool, Tendsto (fun n => markedFillingArea (x n)
      (if flip then !(x n).2.2 else (x n).2.2)) atTop
      (𝓝 (((y.1.1.1.2 : Measure ST3.Sphere)
        (S08.sideDomain y.2.1 (if flip then !y.2.2 else y.2.2))).toReal))) ∧
    Tendsto (fun n => (markedDegree (x n) : ℝ) / S03.B (x n).1.1) atTop
      (𝓝 (intrinsicLength y.1.1.1 y.2.1))

example (x : FiniteSample) (i : SourceLoop x) :
    markedDegree ⟨x,(i,false)⟩ = S03.bluePerimeter (ST1.representative x.2.1) i := rfl

end CriticalFK.S09
