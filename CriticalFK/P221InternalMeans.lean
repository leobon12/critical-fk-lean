import CriticalFK.P221StageReaders
import CriticalFK.P221CallerLabels

/-! Internal stage-component means in two completions. A measurable field
reader supplies the common differences required by the finite-label proof. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

/-- A property of one actual caller, before comparing it with other copies. -/
def StageMeanReadable (C : UnroutedCaller) : Prop :=
  ∀ k : Fin 2, ∀ x ∈ points C.node.domain \ stageTrace C k,
    ∃ D : Window, P211.DW D ∧
      points D = connectedComponentIn (points C.node.domain \ stageTrace C k) x ∧
      P211.Reads D (stageMean C k x + C.node.mean * heightGap)
        (restrictField D C.node.field)

theorem internal_stage_mean_difference
    (C D : UnroutedCaller) (U B : Window) (hBU : B ≤ U)
    (hC : StageMeanReadable C) (hD : StageMeanReadable D)
    {J J' : AuxiliaryField} (hloc : localField U J = localField U J')
    {h h' : PlaneField} (hh : IsRealLift J h) (hh' : IsRealLift J' h')
    (hCf : C.node.field = restrictField C.node.domain h)
    (hDf : D.node.field = restrictField D.node.domain h')
    (k : Fin 2)
    (heq : (points C.node.domain \ stageTrace C k) ∩ points B =
      (points D.node.domain \ stageTrace D k) ∩ points B)
    (x y : ℂ)
    (hx : x ∈ (points C.node.domain \ stageTrace C k) ∩ points B)
    (hy : y ∈ (points C.node.domain \ stageTrace C k) ∩ points B)
    (hxc : closure (connectedComponentIn
      ((points C.node.domain \ stageTrace C k) ∩ points B) x) ⊆ points B)
    (hyc : closure (connectedComponentIn
      ((points C.node.domain \ stageTrace C k) ∩ points B) y) ⊆ points B) :
    stageMean C k x - stageMean C k y = stageMean D k x - stageMean D k y := by
  let A := (points C.node.domain \ stageTrace C k) ∩ points B
  have hAo : IsOpen A := (C.node.domain.isOpen.sdiff isClosed_closure).inter B.isOpen
  have hcx := internal_component_eq A (points C.node.domain \ stageTrace C k)
    (points B) hAo rfl hx hxc
  have hcy := internal_component_eq A (points C.node.domain \ stageTrace C k)
    (points B) hAo rfl hy hyc
  have hdx := internal_component_eq A (points D.node.domain \ stageTrace D k)
    (points B) hAo heq.symm hx hxc
  have hdy := internal_component_eq A (points D.node.domain \ stageTrace D k)
    (points B) hAo heq.symm hy hyc
  obtain ⟨X, hX, hXe, hXr⟩ := hC k x hx.1
  obtain ⟨Y, hY, hYe, hYr⟩ := hC k y hy.1
  obtain ⟨X', hX', hX'e, hX'r⟩ := hD k x (heq ▸ hx).1
  obtain ⟨Y', hY', hY'e, hY'r⟩ := hD k y (heq ▸ hy).1
  have heX : X' = X := TopologicalSpace.Opens.ext
    (hX'e.trans (hdx.trans (hcx.symm.trans hXe.symm)))
  have heY : Y' = Y := TopologicalSpace.Opens.ext
    (hY'e.trans (hdy.trans (hcy.symm.trans hYe.symm)))
  subst X'
  subst Y'
  have hXU : X ≤ U := fun z hz => hBU (hxc (subset_closure ((hXe.trans hcx) ▸ hz)))
  have hYU : Y ≤ U := fun z hz => hBU (hyc (subset_closure ((hYe.trans hcy) ▸ hz)))
  have hXC : X ≤ C.node.domain := fun z hz =>
    (connectedComponentIn_subset _ _ (hXe ▸ (show z ∈ points X from hz))).1
  have hYC : Y ≤ C.node.domain := fun z hz =>
    (connectedComponentIn_subset _ _ (hYe ▸ (show z ∈ points Y from hz))).1
  have hXD : X ≤ D.node.domain := fun z hz =>
    (connectedComponentIn_subset _ _ (hX'e ▸ (show z ∈ points X from hz))).1
  have hYD : Y ≤ D.node.domain := fun z hz =>
    (connectedComponentIn_subset _ _ (hY'e ▸ (show z ∈ points Y from hz))).1
  rw [hCf, Lib.N28_2Fin.restrict_restrict hXC le_top] at hXr
  rw [hCf, Lib.N28_2Fin.restrict_restrict hYC le_top] at hYr
  rw [hDf, Lib.N28_2Fin.restrict_restrict hXD le_top] at hX'r
  rw [hDf, Lib.N28_2Fin.restrict_restrict hYD le_top] at hY'r
  have hnX : (points X).Nonempty := ⟨x, hXe.symm ▸ mem_connectedComponentIn hx.1⟩
  have hnY : (points Y).Nonempty := ⟨y, hYe.symm ▸ mem_connectedComponentIn hy.1⟩
  have hcX : IsPreconnected (points X) := hXe.symm ▸ isPreconnected_connectedComponentIn
  have hcY : IsPreconnected (points Y) := hYe.symm ▸ isPreconnected_connectedComponentIn
  have hm := internal_read_mean_difference hXU hYU hX.2 hnX hcX
    (P202.admissible_of_dirichlet hX.1) hY.2 hnY hcY
    (P202.admissible_of_dirichlet hY.1) hloc hh hh' hXr hYr hX'r hY'r
  linarith

end CriticalFK.P221
