import CriticalFK.P1086Uniqueness

/-! Separate obligations for the actual direct-child layer. These refer
to a fixed geometric readout, not an existentially chosen favourable law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1086
open S10 P801

/-- Exactly the premises of P1024.Gap4, retained without strengthening. -/
structure Inputs (p : Bool) (Q : Measure WallSample) : Prop where
  field_layers : S43.U6_1a
  mobius : S43.WholePlaneMobius
  disk : S10.U6_1c_disk
  removal : S10.U6_1c_removal
  locality : JointLocality
  boundary : BoundaryComparison
  crosscut : CrosscutExclusion
  rerooting : RerootingTopology
  stabilization : DiskStabilization
  geometry : P203.SphereGeometry p Q
  local_limit : P203.LocalDiskLimit p Q
  counting : P203.CountingControl p Q
  gaussian : SideGaussian (wallCampbell Q)
  lift : ∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)

/-- Prove measurability of the actual labelled carpet readout. Generalize
P205Lift.lift_aem using only the lift, Gaussian and counting premises.
Code the carpet by rational open-ball hits using P209.hol and
P208Children.sideCarpet_closed. Select the unique direct-child side at
each active rational cell; align its real height in the retained lift.
Use P202SideWindow and P38BoundaryAlignment. -/
def Gap1 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  ∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q)

/-- Establish geometric, height and marginal clauses on conditional
wall fibres, using the supplied measurable readout. Generalize
P202SideLaw.side_law; SideGaussian supplies the field marginal. Use actual
child components (P208Children.child_component), bounded-disk layer
geometry, rerooting and P1024MomentLimit to transfer thinness and the
two aligned heights. Both pole sides are included. -/
def Gap2 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  (∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q)) →
  ∀ (E : Set S10.Wall), MeasurableSet E →
  ∀ hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞, ∀ s,
  letI := carpetJoint_finite hf s
  ∀ᵐ W ∂(carpetJoint Q E s).fst, W.Valid ∧ pole ∉ W.loop.trace ∧
    FibreGeometry (sideWindow W s) (W.datum s) (carpetFibre Q E s W)

/-- Prove the full conditional character for the actual labelled carpet,
using the supplied measurable and geometric interfaces. Use
P203SignedConditional.fibre_signedSamples_product on finite disk windows,
joint locality and rerooting to retain both side records.
Transfer through the joint local limit with counting-window uniform
integrability; then exhaust descendants. P204LocalLaw's off-character
removal and the supplied disk/removal inputs handle tests crossing the
carpet. No canonical trace equality is an input. -/
def Gap3 : Prop := ∀ (p : Bool) (Q : Measure WallSample), Inputs p Q →
  (∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q)) →
  ∀ (E : Set S10.Wall), MeasurableSet E →
  ∀ hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞, ∀ s,
  letI := carpetJoint_finite hf s
  (∀ᵐ W ∂(carpetJoint Q E s).fst, W.Valid ∧ pole ∉ W.loop.trace ∧
    FibreGeometry (sideWindow W s) (W.datum s) (carpetFibre Q E s W)) →
  ∀ᵐ W ∂(carpetJoint Q E s).fst,
    FibreCharacters (sideWindow W s) (carpetFibre Q E s W)

theorem Gap4_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P1024.Gap4 := by
  intro hF hM hD hR hj hb hx ht hs p Q hg hl hc hga hli
  let h : Inputs p Q := ⟨hF, hM, hD, hR, hj, hb, hx, ht, hs, hg, hl, hc, hga, hli⟩
  have hm := h1 p Q h
  have hgeom := h2 p Q h hm
  exact carpet_identification hF hg.valid hc.1 hm hgeom
    (fun E hE hf s => h3 p Q h hm E hE hf s (hgeom E hE hf s))

end CriticalFK.P1086
