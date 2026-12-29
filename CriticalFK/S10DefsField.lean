import IGBlueprint.Lib.N22_1PlaneModel
import Mathlib.Probability.Kernel.CondDistrib

/-! S10, p. 86: one scalar distribution modulo one common period. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

def heightGap : ℝ := Real.pi / 2
def commonPeriod : ℝ := 4 * heightGap
abbrev AuxiliaryField := WPField commonPeriod
abbrev LocalAuxiliaryField (U : Window) := ModField U commonPeriod

/-- The library quotient has the final test-evaluation sigma algebra. There is
one quotient for the entire domain, even if that domain is disconnected. -/
def auxiliaryLaw : Measure AuxiliaryField := wpField commonPeriod

/-- The independent phase is uniform on [0,1]; multiply by `commonPeriod`.
The two endpoints have zero mass. -/
def phaseLaw : Measure ℝ := volume.restrict (Icc 0 1)

def addPhase (h : PlaneField) (u : ℝ) : AuxiliaryField :=
  reduceField commonPeriod (LQGMetric.addConst h (commonPeriod * u))

def phaseMixture (P : Measure PlaneField) : Measure AuxiliaryField :=
  (P.prod phaseLaw).map (fun x => addPhase x.1 x.2)

def localField (U : Window) (J : AuxiliaryField) : LocalAuxiliaryField U := J.part U

/-- Scalar pullback: the added function is identically zero. -/
def scalarPullback (U V : Window) (f : ℂ → ℂ)
    (J : LocalAuxiliaryField U) : LocalAuxiliaryField V :=
  J.inChart V f (fun _ => 0)

/-- A lift is a real distribution, and the shift is common to all its tests. -/
def IsRealLift {U : Window} (J : LocalAuxiliaryField U) (h : Fld U) : Prop :=
  reduceField commonPeriod h = J

def sideHeight (c : ℝ) (s : Side) : ℝ := c + s.sign * heightGap
def integerHeight (c : ℤ) : ℝ := (c : ℝ) * heightGap

/-- Exact joint-law definition of a disintegration, valid without a probability
or standard-Borel instance smuggled into the sample type. -/
def IsExteriorKernel (U : Window)
    (K : Kernel (LocalAuxiliaryField U) AuxiliaryField) : Prop :=
  IsMarkovKernel K ∧ auxiliaryLaw.map (fun J => (localField U J, J)) =
    (auxiliaryLaw.map (localField U)).compProd K

/-- Total selected version; existence and correctness are separate obligations. -/
def exteriorKernel (U : Window) : Kernel (LocalAuxiliaryField U) AuxiliaryField :=
  Classical.epsilon (IsExteriorKernel U)

theorem heightGap_pos : 0 < heightGap := div_pos Real.pi_pos (by norm_num)
theorem commonPeriod_pos : 0 < commonPeriod := mul_pos (by norm_num) heightGap_pos

theorem auxiliaryLaw_spec : IsWPField auxiliaryLaw :=
  Classical.epsilon_spec (IGBlueprint.Lib.N21_2.exists_isWPField commonPeriod_pos)

instance auxiliaryLaw_probability : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_spec.1
instance phaseLaw_probability : IsProbabilityMeasure phaseLaw := IGBlueprint.Lib.N25_2.isProb_unif

theorem phaseMixture_eq (P : Measure PlaneField) [IsProbabilityMeasure P]
    (hP : LQGMetric.IsWholePlaneGFF id P) : phaseMixture P = auxiliaryLaw :=
  (IGBlueprint.Lib.N25_2.wpField_eq_model hP commonPeriod_pos).symm

example : auxiliaryLaw univ = 1 := measure_univ
example (c : ℝ) : sideHeight c Side.left = c - heightGap := by
  simp [sideHeight, Side.sign, sub_eq_add_neg]
example (h : PlaneField) : IsRealLift (reduceField commonPeriod h) h := rfl
example (U V : Window) (f : ℂ → ℂ) (J : LocalAuxiliaryField U) :
    scalarPullback U V f J = J.inChart V f (fun _ => 0) := rfl

end CriticalFK.S10
