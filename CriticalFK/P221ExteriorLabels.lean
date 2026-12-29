import CriticalFK.P221DirichletReaders
import CriticalFK.P221ReadoutLabels

/-! Internal mean comparisons for general callers. Boundedness is supplied
by the common observation buffer, not by the full caller or stage domain. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem internal_dirichlet_mean_difference
    (C D : UnroutedCaller) (U B : Window) (hBU : B ≤ U) (hB : Bornology.IsBounded (points B))
    (hC : StageDirichletReadable C) (hD : StageDirichletReadable D)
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
  have hXb : Bornology.IsBounded (points X) := hB.subset fun z hz =>
    hxc (subset_closure ((hXe.trans hcx) ▸ hz))
  have hYb : Bornology.IsBounded (points Y) := hB.subset fun z hz =>
    hyc (subset_closure ((hYe.trans hcy) ▸ hz))
  have hm := internal_read_mean_difference hXU hYU hXb hnX hcX
    (P202.admissible_of_dirichlet hX) hYb hnY hcY
    (P202.admissible_of_dirichlet hY) hloc hh hh' hXr hYr hX'r hY'r
  linarith

theorem rawDirichletReads_first_labels (C : UnroutedCaller) (hN : RawDirichletReads C.node)
    (hne : (points C.node.domain).Nonempty) :
    ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap := by
  intro i hi
  simpa only [sweepNode, List.foldl_nil, rootNode, sub_mul, add_mul, one_mul] using
    (hN [] hne).2.1.lab i hi

theorem rawDirichletReads_second_labels (C : UnroutedCaller) (hN : RawDirichletReads C.node) :
    let A := halfLayer C.node.domain C.node.mean C.node.field
    ∀ i, CellIndex C.node.domain A i →
    let B := halfLayer (cell C.node.domain A i) (A.label i / heightGap)
      (restrictField (cell C.node.domain A i) C.node.field)
    ∀ j, CellIndex (cell C.node.domain A i) B j →
      B.label j = A.label i - heightGap ∨ B.label j = A.label i + heightGap := by
  dsimp only
  intro i hi j hj
  have hn : (points (sweepNode C.node.domain C.node.mean C.node.field [i]).domain).Nonempty :=
    ⟨rationalPoint i, P211.cell_nonempty hi⟩
  have hg := (hN [i] hn).2.1.lab j hj
  simpa only [sweepNode, List.foldl_cons, List.foldl_nil, rootNode, nextHalf,
    div_mul_cancel₀ _ heightGap_pos.ne'] using hg

theorem finite_labels_of_dirichletReaders {T : Type*}
    (C : T → UnroutedCaller) (V B U : Window)
    (hVB : V ≤ B) (hBU : B ≤ U) (hB : Bornology.IsBounded (points B))
    (J : T → AuxiliaryField) (h : T → PlaneField)
    (hlocalField : ∀ s t, localField U (J s) = localField U (J t))
    (hlift : ∀ t, IsRealLift (J t) (h t))
    (hfield : ∀ t, (C t).node.field = restrictField (C t).node.domain (h t))
    (hN : ∀ t, RawDirichletReads (C t).node)
    (hne : ∀ t, (points (C t).node.domain).Nonempty)
    (hR : ∀ t, StageDirichletReadable (C t))
    (hlocal : (range (fun t k =>
      (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite)
    (hpass : ∀ t k, let A := (points (C t).node.domain \ stageTrace (C t) k) ∩ points B
      (connectedComponentIn A ''
        {x ∈ A ∩ points V | ¬ closure (connectedComponentIn A x) ⊆ points B}).Finite) :
    (range (fun t k => (localLayer (C t) V k).label)).Finite := by
  have hl := fun t => rawDirichletReads_first_labels (C t) (hN t) (hne t)
  apply finite_labels_of_finite_local_complements C V B hVB hlocal hl
    stageAlphabet stageAlphabet_finite
    (fun t k x hx => stageMean_mem_alphabet (C t) (hl t)
      (rawDirichletReads_second_labels (C t) (hN t)) k hx.1) hpass
  intro s t k heq
  dsimp only
  intro x y hx hy hxc hyc
  exact internal_dirichlet_mean_difference (C s) (C t) U B hBU hB (hR s) (hR t)
    (hlocalField s t) (hlift s) (hlift t) (hfield s) (hfield t)
    k heq x y hx.1 hy.1 hxc hyc

end CriticalFK.P221
