import CriticalFK.P931PlanDefs

/-! Two independent conditional-probability obligations for P474.Gap5.
The family-reader and bind-law assembly are already proved in P931Readers,
P931Measure, P931Seeds and P931PlanDefs. -/
noncomputable section
namespace CriticalFK.P931

/-- Extend Q13_fresh to the joint law of the geometry and a fixed finite set
of negative raw fields. Use indicator tests, finite-pi rectangles and measure
extensionality (Mathlib's Measure.pi_eq and Measure.ext_prod). On the restriction
the constant cutConst is c. The required field measurability follows from
P474.ComponentSamples.pullAux_meas (P474AuxFields) and cutRegions
(P474TameComponents);
invalid cuts have zero restricted mass. No selected jumps or quantum disk law
is needed. -/
def Gap1 : Prop := S44.Q13_transport → S44.Q13_fresh → RawNegativeLaw

/-- Lift RawNegativeLaw to the selected seed law, retaining the actual disks.
For each marked disk, partition by the finite injective tuple of raw indices
corresponding to the selected jumps. Use P229.component_mem/component_jump,
P474TameBirths/Components/Clock, P474AuxFields and P474TameLengths for measurable versions
relative to disk and geometry; apply the raw law on each partition, then sum and
integrate over markedDiskLaw. Negative children use the same field constant.
This implication does not need Gap1's proof or Gap6's disk factorization. -/
def Gap2 : Prop := S44.Q13_transport → S44.P5_3 → RawNegativeLaw → SelectedSeedLaw

theorem Gap5_plan (ht : S44.Q13_transport) (hf : S44.Q13_fresh) (h : S44.P5_3)
    (h1 : Gap1) (h2 : Gap2) : P474.Gap5 :=
  Gap5_of_seedLaw ht h (h2 ht h (h1 ht hf))

end CriticalFK.P931
