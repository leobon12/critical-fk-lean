import CriticalFK.P1862Defs
import CriticalFK.P1889Root
import CriticalFK.P1889Blue
import CriticalFK.P201Punct
import CriticalFK.P231CallersOf
import CriticalFK.P223Transit
import CriticalFK.P783Sides
import CriticalFK.P49Sampling

/-! P1900, part 1: from the window of a caller in the plane to its region on the sphere (`region_of_window`; the only question is the pole),
and small facts about the two sides of a loop. Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1900
open S10

/-- A nonempty open set of the sphere contains a point of the plane. -/
theorem plane_point {O : Set Sph} (hO : IsOpen O) (hne : O.Nonempty) : ∃ z : ℂ, pt z ∈ O := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) x) _ hO hx
  exact ⟨z, hz⟩

/-- **A conformal disk which agrees in the plane with a side of a simple loop is this side**, also at the pole. -/
theorem region_of_window {T A B R : Set Sph} (h : P209.TwoSides T A B) (hR : pt ⁻¹' R = pt ⁻¹' A) {g : SphereMap}
    (hu : IsUniformization g disc R) : R = A := by
  obtain ⟨z, hz⟩ := plane_point h.openB h.connB.nonempty
  have agree : ∀ w : ℂ, pt w ∈ R ↔ pt w ∈ A := fun w => Set.ext_iff.1 hR w
  have hzR : pt z ∉ R := fun k => disjoint_left.1 h.disj ((agree z).1 k) hz
  have hne : Rᶜ.Nonempty := ⟨_, hzR⟩
  have hRo : IsOpen R := by
    have h1 := P201.unif_open hu hne (S := disc) (by
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball) subset_rfl
    rwa [hu.2.2.1.image_eq] at h1
  have hp : pole ∈ R ↔ pole ∈ A := by
    constructor
    · intro k
      by_contra hA
      have hcl : pole ∈ closure B := by
        by_cases hT : pole ∈ T
        · exact h.clB hT
        · exact subset_closure ((h.union.symm ▸ hT : pole ∈ A ∪ B).resolve_left hA)
      obtain ⟨w, hw, hwB⟩ := plane_point (hRo.inter h.openB) (_root_.mem_closure_iff.1 hcl R hRo k)
      exact disjoint_left.1 h.disj ((agree w).1 hw) hwB
    · intro k
      by_contra hA
      have hc := (P201.compl_conn hu hne).isPreconnected A {pole}ᶜ h.openA isOpen_compl_singleton
        (fun x _ => (em (x = pole)).elim (fun e => Or.inl (e ▸ k)) Or.inr) ⟨pole, hA, k⟩ ⟨pt z, hzR, OnePoint.coe_ne_infty z⟩
      obtain ⟨x, hx, hxA, hxp⟩ := hc
      induction x using OnePoint.rec with
      | infty => exact hxp rfl
      | coe w => exact hx ((agree w).2 hxA)
  ext x
  induction x using OnePoint.rec with
  | infty => exact hp
  | coe w => exact agree w

theorem other_unique {T A B B' : Set Sph} (h : P209.TwoSides T A B) (h' : P209.TwoSides T A B') : B = B' := by
  have e : ∀ {B}, P209.TwoSides T A B → B = Tᶜ \ A := fun {B} k => by
    rw [← k.union, union_sdiff_left]; exact k.disj.symm.sdiff_eq_left.symm
  rw [e h, e h']

/-- The two sides of the central loop in the plane chart. -/
theorem domain_two {L : ST3.Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (b : Bool) :
    P209.TwoSides L.trace (S08.sideDomain L b) (S08.sideDomain L !b) := by
  cases b
  · exact P495.sideDomains_twoSides hs hi
  · exact (P495.sideDomains_twoSides hs hi).symm

/-- The area in the chart `marks` of an image. -/
theorem area_image (s : S09.SphereSample) {X : Set Sph} (hX : IsOpen X) :
    ((K13.framed s).1.2 : Measure Sph) (K13.frame s '' X) = (s.1.1.2 : Measure Sph) X := by
  have e : ((K13.framed s).1.2 : Measure Sph) = (s.1.1.2 : Measure Sph).map (K13.frame s) := P49.resampledState_area s.1.1 s.2
  rw [e, Measure.map_apply (K13.frame s).continuous.measurable ((K13.frame s).isOpenMap _ hX).measurableSet,
    preimage_image_eq _ (K13.frame s).injective]

end CriticalFK.P1900
