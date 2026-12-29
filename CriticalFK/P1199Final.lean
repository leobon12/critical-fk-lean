import CriticalFK.P1199Disk
import CriticalFK.P1199

/-! P1199: the carpet on a bounded side is the canonical one: `Gap1_of : CriticalFK.P1140.Gap1`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1199
open S10 P202 P209 P38 P203 P801 P1086 P1139

theorem sphere_facts {p : Bool} {Q : Measure WallSample} (h : Inputs p Q) :
    ∀ᵐ x ∂Q, ∀ n, Facts n (localField (fieldBall n) x.1) x.2 := by
  have hF := h.field_layers
  refine ae_all_iff.2 fun n => ?_
  have h1 := transfer hF h.geometry h.local_limit n (Facts n) (by
    filter_upwards [eventually_ge_atTop n] with R hR
    refine ae_mixed hF p R (Φ := fun x =>
      Facts n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) fun e => ?_
    filter_upwards [ae_good hF (fieldBall_boundedDisk R) p e,
      ae_all_iff.2 fun j : ℤ => s43_ae_node_heightCompatible hF (fieldBall_boundedDisk R) (diskBoundary p e)
        ((j : ℝ) * commonPeriod),
      h.disk (fieldBall R) (Or.inl (fieldBall_boundedDisk R)) (diskBoundary p e)] with k G hc hs
    exact facts_of_good G hc hs.2 (fieldBall_mono hR))
  filter_upwards [h1] with x hx
  obtain ⟨S, hS, he, hΦ⟩ := hx
  exact hΦ.congr hS he

/-- **Gap1 of P1140.** -/
theorem Gap1_of : CriticalFK.P1140.Gap1 := by
  intro p Q h
  have hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid := by
    refine (P208.ae_wallCampbell_iff Q _).2 ?_
    filter_upwards [h.geometry.valid] with x hx W hW
    exact valid_of hx hW
  have hL : AEMeasurable (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) (wallCampbell Q) :=
    measurable_snd.aemeasurable.prodMk (P1138.lift_aem h.lift h.gaussian h.counting.1 hv)
  refine (P208.ae_wallCampbell_iff Q fun x => ∀ t, pole ∉ x.2.side t → P1140.InnerGood x t).2 ?_
  filter_upwards [ae_sph1 h hL, sphere_facts h] with x H hF W hW t ht
  exact innerGood H hF hW ht

end CriticalFK.P1199

#print axioms CriticalFK.P1199.Gap1_of
