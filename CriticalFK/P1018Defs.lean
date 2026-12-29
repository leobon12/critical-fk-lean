import CriticalFK.P801Plan
import CriticalFK.P38FieldReadoutAssembly
import CriticalFK.P202Lift

/-! A fixed conditional-product experiment for the transport problem.
The common observation is a field on the punctured plane. Thus inversion
never pulls a distribution through its pole. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1018
open S10 P801

inductive Generator where
  | affine (a b : ℂ) (ha : a ≠ 0)
  | inversion

def Generator.homeo : Generator → ST3.Sphere ≃ₜ ST3.Sphere
  | .affine a b ha => P38.affineSphere a b ha
  | .inversion => Lib.SphereTopology.invertHomeo

def Generator.backCoord : Generator → ℂ → ℂ
  | .affine a b _ => fun z => a⁻¹ * (z - b)
  | .inversion => fun z => z⁻¹

def mapWall (f : ST3.Sphere ≃ₜ ST3.Sphere) (W : S10.Wall) : S10.Wall :=
  ⟨W.loop.map f, f W.leftPoint, W.level⟩

def mapSystem (f : ST3.Sphere ≃ₜ ST3.Sphere) (S : WallSystem) : WallSystem :=
  fun n => (S n).map (mapWall f)

abbrev ChartField := LocalAuxiliaryField deletedPlane
abbrev ChartSample := ChartField × WallSystem
abbrev PairSample := ChartField × (WallSystem × WallSystem)

def chartPart (J : AuxiliaryField) : ChartField := J.part deletedPlane

def chartTransport (g : Generator) (J : AuxiliaryField) : ChartField :=
  J.inChart deletedPlane g.backCoord (fun _ => 0)

def chartLaw : Measure ChartField := auxiliaryLaw.map chartPart

def leftLaw (Q : ProbabilityMeasure WallSample) : Measure ChartSample :=
  (Q : Measure WallSample).map (fun x => (chartPart x.1, x.2))

def rightLaw (Q : ProbabilityMeasure WallSample) (g : Generator) : Measure ChartSample :=
  (Q : Measure WallSample).map
    (fun x => (chartTransport g x.1, mapSystem g.homeo x.2))

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

local instance (Q : ProbabilityMeasure WallSample) : IsProbabilityMeasure (leftLaw Q) :=
  inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))

local instance (Q : ProbabilityMeasure WallSample) (g : Generator) :
    IsProbabilityMeasure (rightLaw Q g) :=
  inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))

/-- This is the actual product of the two disintegrations. It is fixed
before any comparison or small-cell event is tested. -/
def pairLaw (Q : ProbabilityMeasure WallSample) (g : Generator) : Measure PairSample :=
  chartLaw.compProd ((leftLaw Q).condKernel.prod (rightLaw Q g).condKernel)

def ChartLift (u : ChartField) (h : PlaneField) : Prop :=
  reduceField commonPeriod (restrictField deletedPlane h) = u

def ChartAligned (h k : PlaneField) (j : ℤ) : Prop :=
  restrictField deletedPlane k = P38.fieldHeightEquiv deletedPlane
    ((j : ℝ) * commonPeriod) (restrictField deletedPlane h)

theorem chart_aligned_of_lifts {u : ChartField} {h k : PlaneField}
    (hh : ChartLift u h) (hk : ChartLift u k) : ∃ j : ℤ, ChartAligned h k j := by
  exact Lib.N21_2Fin.reduce_eq_iff.mp (hh.trans hk.symm)

theorem chartField_standardBorel : StandardBorelSpace ChartField := by
  have hn : (points deletedPlane).Nonempty := by
    refine ⟨1, ?_⟩
    rw [Lib.N35_1.points_deletedPlane]
    simp
  let : Fact (points deletedPlane).Nonempty := ⟨hn⟩
  let := LQGMetric.standardBorelSpace_distOn deletedPlane
  exact P206.standardBorel_retract
    (Lib.N21_2Fin.measurable_rep commonPeriod_pos)
    (Lib.N21_2Fin.measurable_reduce _) (Lib.N21_2Fin.reduce_rep commonPeriod_pos)

/-- Exact probability and collection marginals, without any geometric
identification of the two systems. -/
def Marginals (Q : ProbabilityMeasure WallSample) (g : Generator) : Prop :=
  IsProbabilityMeasure (pairLaw Q g) ∧
  (pairLaw Q g).map (fun x => unmarked x.2.1) =
    (Q : Measure WallSample).map (fun x => unmarked x.2) ∧
  (pairLaw Q g).map (fun x => unmarked x.2.2) =
    ((Q : Measure WallSample).map (fun x => unmarked x.2)).map
      (ST3.mapCollection g.homeo) ∧
  ∀ᵐ x ∂pairLaw Q g, ValidSystem false x.2.1 ∧ ValidSystem false x.2.2

/-- The two marginal rooted forests, with lifts of the same observed
periodic field. No comparison between forests is included. -/
def RootedLifts (Q : ProbabilityMeasure WallSample) (g : Generator) : Prop :=
  ∀ᵐ x ∂pairLaw Q g, ∃ h k : PlaneField,
    ChartLift x.1 h ∧ ChartLift x.1 k ∧
    RootExhaustion pole x.2.1 ∧ RootExhaustion (g.homeo pole) x.2.2 ∧
    RootedSphereHierarchy pole h x.2.1 ∧
    RootedSphereHierarchy (g.homeo pole) k x.2.2

/-- Comparison is universal over compatible real lifts. It does not
select a different field or shift for each pair of walls. -/
def Comparisons (Q : ProbabilityMeasure WallSample) (g : Generator) : Prop :=
  ∀ᵐ x ∂pairLaw Q g, ∀ (h k : PlaneField) (j : ℤ),
    ChartLift x.1 h → ChartLift x.1 k → ChartAligned h k j →
    RootedSphereHierarchy pole h x.2.1 →
    RootedSphereHierarchy (g.homeo pole) k x.2.2 →
    RootedComparison pole (g.homeo pole) h k x.2.1 x.2.2
      ((j : ℝ) * commonPeriod) ∧
    RootedComparison (g.homeo pole) pole k h x.2.2 x.2.1
      (-((j : ℝ) * commonPeriod))

/-- STAR for a cell around one root and a cell around the other root. The field in the annulus between
them is conditioned on both records. Kept apart from `Comparisons`: it is empty for affine maps. -/
def Separators (Q : ProbabilityMeasure WallSample) (g : Generator) : Prop :=
  ∀ᵐ x ∂pairLaw Q g, ∀ (h k : PlaneField) (j : ℤ),
    ChartLift x.1 h → ChartLift x.1 k → ChartAligned h k j →
    RootedSphereHierarchy pole h x.2.1 →
    RootedSphereHierarchy (g.homeo pole) k x.2.2 →
    SeparatorComparison pole (g.homeo pole) h k x.2.1 x.2.2
      ((j : ℝ) * commonPeriod) ∧
    SeparatorComparison (g.homeo pole) pole k h x.2.2 x.2.1
      (-((j : ℝ) * commonPeriod))

theorem separators_affine (Q : ProbabilityMeasure WallSample) (a b : ℂ) (ha : a ≠ 0) :
    Separators Q (.affine a b ha) := by
  have e : (Generator.affine a b ha).homeo pole = pole := rfl
  refine Filter.Eventually.of_forall fun x h k j _ _ _ _ _ => ?_
  rw [e]
  exact ⟨separator_one_root _ _ _ _ _ _, separator_one_root _ _ _ _ _ _⟩

theorem transportPair_of_certificates {Q : ProbabilityMeasure WallSample}
    {ν : ProbabilityMeasure ST3.LoopCollection} {g : Generator}
    (hν : (Q : Measure WallSample).map (fun x => unmarked x.2) = (ν : Measure _))
    (hm : Marginals Q g) (hr : RootedLifts Q g) (hc : Comparisons Q g)
    (hA : Separators Q g)
    (hs : ∀ᵐ x ∂pairLaw Q g, SmallCommonCells univ x.2.1 x.2.2) :
    TransportPair ν g.homeo := by
  let := hm.1
  let := chartField_standardBorel
  let P := (pairLaw Q g).map Prod.snd
  refine ⟨P, inferInstanceAs (IsProbabilityMeasure ((pairLaw Q g).map Prod.snd)), ?_, ?_, ?_⟩
  · dsimp only [P]
    rw [Measure.map_map (μ := pairLaw Q g)
      (show Measurable (fun x : WallSystem × WallSystem => unmarked x.1) from
        P203.measurable_unmarked.comp measurable_fst) measurable_snd]
    exact hm.2.1.trans hν
  · dsimp only [P]
    rw [Measure.map_map (μ := pairLaw Q g)
      (show Measurable (fun x : WallSystem × WallSystem => unmarked x.2) from
        P203.measurable_unmarked.comp measurable_snd) measurable_snd]
    exact hm.2.2.1.trans (congrArg (Measure.map (ST3.mapCollection g.homeo)) hν)
  · apply P202.ae_map_of measurable_snd
    filter_upwards [hm.2.2.2, hr, hc, hA, hs] with x hv hr hc hA hs
    obtain ⟨h, k, hh, hk, ea, eb, hroot, kroot⟩ := hr
    obtain ⟨j, hj⟩ := chart_aligned_of_lifts hh hk
    obtain ⟨hcomp, kcomp⟩ := hc h k j hh hk hj hroot kroot
    obtain ⟨hA, hA'⟩ := hA h k j hh hk hj hroot kroot
    exact ⟨hv.1, hv.2, pole, g.homeo pole, h, k, j,
      ea, eb, hroot, kroot, hcomp, kcomp, hA, hA', hs⟩

end CriticalFK.P1018
