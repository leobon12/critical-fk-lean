import CriticalFK.P1022Spatial

/-! Four independent remaining parts of P801.Gap7. The signed variation,
localized coalescence, and assembly of the spatial estimates are proved
in the imported P1022 files. -/
noncomputable section
set_option autoImplicit false
namespace CriticalFK.P1022

/-- Couple the two original fields modulo the common period on a collar
larger than the desired buffer, keeping the success flag in the exterior
record. Use `P203.eventually_signed_field_coupling` in P203FieldCoupling,
then the GFF conditional kernel to resample their common interior jointly. -/
def Gap1 : Prop := S43.U6_1a → RetainedFieldCouplings

/-- The first conformal-radius crossing plus one layer is a stopping time
for the branch's OWN exploration. Use P38.pointRest_probability in P38PointKernel,
the full-record fresh-field kernel, and a countable sum over stopping values
to prove the fair increment cylinder laws. P38PointBranch and the canonical
Jordan hierarchy give active, strictly nested cells containing zero. -/
def Gap2 : Prop := S43.U6_1a → StoppedWalks

/-- Uniform lower radius after any FIXED number of post-stop layers.
P38.root_smallPointCell_probability_conformal in P38RadiusLaw makes logarithmic
radius drops identically distributed; P38PointKernel gives their fresh
transition law, and P38.coupling_radius_ratio_tail in P38RadiusTail gives an
exponential upper tail. -/
def Gap3 : Prop := S43.U6_1a → StoppedInradius

/-- Uniform outer radius at the chosen starting cell and uniform shrinking
after M further layers. At the crossing the conformal radius is at most a;
the extra fresh child is compactly contained in its normalized chart with
high probability. Use P38's conformal transport, Jordan child containment,
and shrinking point branches, followed by Koebe distortion on compact
subdisks. -/
def Gap4 : Prop := S43.U6_1a → StoppedOutradius

theorem Gap7_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    P801.Gap7 := by
  intro hF _ hB _
  have hc := uniformCommonCells_of_stopped hF hB (h2 hF) (h3 hF) (h4 hF)
  have hs := stable_of_retained_common (h1 hF) hc
  exact ⟨hs, jointDiskCauchy_of_stable hF hs⟩

#print axioms Gap7_plan
#print axioms coalesce_localized_offsets
#print axioms jointDiskCauchy_of_stable

end CriticalFK.P1022
