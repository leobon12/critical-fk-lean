import CriticalFK.P1182Geometry
import CriticalFK.P1082Final

/-! P1182: the sample properties for the actual product, and the consequences of STAR
(`P1014.Gap1`): `P1014.Gap2`, `P801.Gap12` and the assigned `P1081.Gap3`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1182
open S10 P801 P1081

/-- The tree clause of a sample, for a given field on the sphere. -/
def TreeAt (x : PalmSample) (h : PlaneField) : Prop :=
  ∀ s, ∃ D : JordanHierarchy, SideTree h x.1.2 x.2 s D ∧
    RealizesHierarchy (diskHierarchy (sideWindow x.2 s) (x.2.datum s)
      (restrictField (sideWindow x.2 s) h)) D

theorem ae_tree {Q : Measure WallSample} (hG : FullSphereGibbs Q) :
    ∀ᵐ x ∂wallCampbell Q, TreeAt x (liftAtWall x.1.1 x.2) := by
  obtain ⟨-, L, -, hL, hD, -⟩ := hG
  have hD' : ∀ᵐ x ∂wallCampbell Q, TreeAt x (L x) := hD
  filter_upwards [hL, hD'] with x he hx
  exact he ▸ hx

theorem ae_good {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    (hG : FullSphereGibbs Q) : ∀ᵐ x ∂Q, Good p x.1 x.2 := by
  have hS : SidePalmPrescription Q := hQ.2.2.2.2.2
  have hl := P1013.ae_wallCampbell_iff
    (P := fun x : PalmSample => LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) |>.1 hS.2.1
  have ht := P1013.ae_wallCampbell_iff.1 (ae_tree hG)
  filter_upwards [hQ.2.2.1, hl, ht] with x hv hl ht
  exact Good.mk hv.1 hl ht

/-- STAR for the actual product already excludes every proper boundary component. -/
theorem ae_no_component (hs : P1014.Gap1) (hF : S43.U6_1a) (hW : S43.WholePlane)
    (hj : JointLocality) (hb : BoundaryComparison) (hw : X6.Coalesce)
    (hd : DiskStabilization) {p : Bool} {Q R : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) (hR : PreliminaryCoupling p R)
    (hgQ : FullSphereGibbs Q) (hgR : FullSphereGibbs R)
    (K L : Kernel AuxiliaryField WallSystem) [hK : IsMarkovKernel K] [hL : IsMarkovKernel L]
    (heK : auxiliaryLaw.compProd K = Q) (heL : auxiliaryLaw.compProd L = R) :
    ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L), ∀ W V s t, Occurs x.2.1 W → Occurs x.2.2 V →
      ¬ ProperBoundaryComponent (W.side s) (V.side t) ∧
      ¬ ProperBoundaryComponent (V.side s) (W.side t) := by
  have g1 := ae_good hQ hgQ
  have g2 := ae_good hR hgR
  rw [← heK] at g1
  rw [← heL] at g2
  filter_upwards [hs hF hW hj hb hw hd p Q R hQ hR hgQ hgR K L hK hL heK heL,
    P1014.product_rep_hierarchies hQ hR hgQ hgR K L heK heL,
    P206.ae_conditional_product_left (η := L) g1,
    P206.ae_conditional_product_right (κ := K) g2] with x hx hh h1 h2
  intro W V s t oW oV
  exact ⟨no_component h1 h2 (P1082.Gap3_of p _ _ _ h1.valid h2.valid hh.1 hh.2
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2) oW oV s t,
    no_component h2 h1 (P1082.Gap3_of p _ _ _ h2.valid h1.valid hh.2 hh.1
      hx.2.1 hx.1 hx.2.2.2 hx.2.2.1) oV oW s t⟩

/-- `P1014.Gap2` follows from `P1014.Gap1`; no intersection record is needed. -/
theorem gap2_of_star (hs : P1014.Gap1) : P1014.Gap2 := by
  intro hF hW hj hb hw _ hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  filter_upwards [ae_no_component hs hF hW hj hb hw hd hQ hR hgQ hgR K L heK heL] with x hx
  exact ⟨fun W V s t oW oV _ => (hx W V s t oW oV).1,
    fun V W s t oV oW _ => (hx W V s t oW oV).2⟩

/-- `P801.Gap12` follows from `P1014.Gap1` alone. -/
theorem gap12_of_star (hs : P1014.Gap1) : P801.Gap12 :=
  P1014.Gap12_plan hs (gap2_of_star hs) P1082.Gap3_of

/-- The assigned lemma, from STAR: the assumed failure is impossible. -/
theorem Gap3_of_star (hs : P1014.Gap1) : P1081.Gap3 := by
  intro hF hW hj hb hw hd p Q R hQ hR hgQ hgR K L hK hL heK heL _ _ _ hn
  refine absurd (ae_pairCampbell_iff.2 ?_) hn
  filter_upwards [ae_no_component hs hF hW hj hb hw hd hQ hR hgQ hgR K L heK heL]
    with x hx W V oW oV s t _
  exact (hx W V s t oW oV).1

end CriticalFK.P1182
