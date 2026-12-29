import CriticalFK.P1870Plane

/-! P1870: `P567.Gap1`, the Cameron--Martin formula for the reference measure of the fields, without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 ST2 MoT.S03S2 P54 P1433

/-- The auxiliary field is an independent factor and does not move. -/
theorem both_fields (ν : Measure S10.AuxiliaryField) [SFinite ν] (f : ℂ → ℝ)
    (key : planeLaw.map (fun h => h + regular ⊤ f) =
      planeLaw.withDensity fun h => S16.gaussianLikelihood (S16.shiftEnergy f) (P567.pairing f h)) :
    (planeLaw.prod ν).map (fun p : PlaneField × S10.AuxiliaryField => (p.1 + regular ⊤ f, p.2)) =
      (planeLaw.prod ν).withDensity fun F => S16.gaussianLikelihood (S16.shiftEnergy f) (P567.pairing f F.1) :=
  prod_change (α := PlaneField) (β := S10.AuxiliaryField) planeLaw ν (g := fun h => h + regular ⊤ f)
    (w := fun h => S16.gaussianLikelihood (S16.shiftEnergy f) (P567.pairing f h))
    (Lib.N25_2.measurable_add_fld _)
    ((continuous_lik (S16.shiftEnergy f)).measurable.comp (P567.pairing_measurable f)) key

theorem plane_smooth {f : ℂ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f) (h2 : HasCompactSupport f) (h3 : (0 : ℂ) ∉ tsupport f)
    (h4 : (1 : ℂ) ∉ tsupport f) : planeLaw.map (fun h => h + regular ⊤ f) =
      planeLaw.withDensity fun h => S16.gaussianLikelihood (S16.shiftEnergy f) (P567.pairing f h) := by
  let F : Test deletedPlane := ⟨f, h1, h2, fun w hw => (P50.mem_deleted w).2 fun h => h3 (h ▸ hw)⟩
  exact plane_formula (f := F) h4

theorem ref_eq : P567.refFields = planeLaw.prod S10.auxiliaryLaw := rfl

/-- **`P567.Gap1`**: a smooth shift with compact support off the marks 0 and 1 changes the reference measure of the fields
by the Gaussian density. -/
theorem Gap1_of : P567.Gap1 := by
  intro f h1 h2 h3 h4
  rw [ref_eq]
  exact both_fields S10.auxiliaryLaw f (plane_smooth h1 h2 h3 h4)

end CriticalFK.P1870
#print axioms CriticalFK.P1870.Gap1_of
