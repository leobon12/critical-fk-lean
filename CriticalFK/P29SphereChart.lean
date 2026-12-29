import CriticalFK.P29Definitions
import IGBlueprint.Lib.SphereTopology
import Mathlib.Topology.OpenPartialHomeomorph.Composition

noncomputable section
open Set Topology Filter MeasureTheory IGBlueprint
open scoped NNReal ENNReal

namespace CriticalFK.P29

theorem pt_elim {p : ST2.Sphere} (hp : p ≠ pole) : pt (p.elim 0 id) = p := by
  cases p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl

theorem continuousAt_elim {p : ST2.Sphere} (hp : p ≠ pole) :
    ContinuousAt (fun q : ST2.Sphere => q.elim (0 : ℂ) id) p := by
  cases p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => exact OnePoint.continuousAt_coe.mpr continuousAt_id

/-- The standard finite chart, with the same total inverse as `planarVersion`. -/
def finiteSphereChart : OpenPartialHomeomorph ℂ ST2.Sphere where
  toFun := pt
  invFun := fun p => p.elim 0 id
  source := univ
  target := {pole}ᶜ
  map_source' := fun z _ => OnePoint.coe_ne_infty z
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun _ _ => rfl
  right_inv' := fun _ hp => pt_elim hp
  open_source := isOpen_univ
  open_target := isClosed_singleton.isOpen_compl
  continuousOn_toFun := OnePoint.continuous_coe.continuousOn
  continuousOn_invFun := fun _ hp => (continuousAt_elim hp).continuousWithinAt

/-- A sphere homeomorphism in the finite source and target charts. -/
def spherePlanarChart (g : ST2.Sphere ≃ₜ ST2.Sphere) : OpenPartialHomeomorph ℂ ℂ :=
  (finiteSphereChart.trans g.toOpenPartialHomeomorph).trans finiteSphereChart.symm

theorem spherePlanarChart_apply (g : ST2.Sphere ≃ₜ ST2.Sphere) :
    (spherePlanarChart g : ℂ → ℂ) = S16.planarVersion g := rfl

theorem spherePlanarChart_source (g : ST2.Sphere ≃ₜ ST2.Sphere) :
    (spherePlanarChart g).source = {z | g (pt z) ≠ pole} := by
  ext z
  simp [spherePlanarChart, finiteSphereChart, OpenPartialHomeomorph.trans_source]

/-- Restricting the source keeps the total function exactly equal to the planar version. -/
def windowPlanarChart (g : ST2.Sphere ≃ₜ ST2.Sphere) (U : Window) :
    OpenPartialHomeomorph ℂ ℂ := (spherePlanarChart g).restr (points U)

theorem windowPlanarChart_apply (g : ST2.Sphere ≃ₜ ST2.Sphere) (U : Window) :
    (windowPlanarChart g U : ℂ → ℂ) = S16.planarVersion g := rfl

theorem windowPlanarChart_source (g : ST2.Sphere ≃ₜ ST2.Sphere) (U : Window)
    (h : ∀ z ∈ points U, g (pt z) ≠ pole) :
    (windowPlanarChart g U).source = points U := by
  rw [windowPlanarChart, OpenPartialHomeomorph.restr_source, spherePlanarChart_source]
  rw [show interior (points U) = points U from U.isOpen.interior_eq]
  exact inter_eq_right.mpr h

end CriticalFK.P29
