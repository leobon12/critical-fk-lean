import CriticalFK.P1023Couplings
import CriticalFK.P801Plan
import IGBlueprint.Lib.N78_MxpCSee

/-! Four independent completion interfaces for P801.Gap8. No interface
assumes WholePlane, WholePlaneMobius, or WholePlaneLocalCoupling. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1023
open S10

/-- Use integer_local_coupling and integer_annular_bound from
P1023Couplings. Use P38ShieldApproximation, P38CauchyLaws and
P38WeakCoupling for the spherical limit. Scale the integer couplings by
P38RoundDisks; P38AllRadii supplies dilation invariance of the limit.
Transfer support, simplicity and nonemptiness as in P38LimitSupport and
P38LimitRegularity. -/
def Gap1 : Prop := S43.U6_1a → P801.StableDiskCouplings →
  ∃ ν : ProbabilityMeasure ST3.LoopCollection,
    P801.SphereCandidate ν ∧ P801.CanonicalLocalCoupling ν ∧
    ∀ᵐ Γ ∂(ν : Measure ST3.LoopCollection), P38.PlaneSupported Γ

/-- Complete each finite joint law in total variation. One route uses a
geometrically weighted dominating mixture and L1 completeness of its
Radon–Nikodym densities. P203.jointLimit_probability fixes the mass;
localLimits_consistent and localLimits_field above already identify the
restriction maps and field marginals. -/
def Gap2 : Prop := S43.U6_1a → P203.JointDiskCauchy →
  ∀ p : Bool, ∃ ρ : LocalLaws, LocalLimits p ρ

/-- Realize local counts by actual lists, then glue the compatible laws on
the countable product LocalSamples. Lift each TV limit through the local
disk-list map using domination by a mixture of the original disk laws.
Use MoT.S04J1.obs_inj (MoT/S04J1.lean) on diameter-bounded count windows
before standard Borel disintegration and Kolmogorov extension. Use
localLimits_consistent; Measure Wall is not assumed standard Borel. -/
def Gap3 : Prop := S43.U6_1a → ∀ (p : Bool) (ρ : LocalLaws),
  LocalLimits p ρ → ∃ P : Measure LocalSamples, LocalRealization p ρ P

/-- Glue fields with P203.glue_local_fields, and enumerate each wall at
its first containing integer disk, keeping its actual signed mark.
The local joint limits and canonical unsigned couplings identify the local
loop marginals with ν. Plane support of ν then gives global diameter
finiteness and the exact unmarked law; P203WallSequence/WallMeasurable
handle the total selector. -/
def Gap4 : Prop := S43.U6_1a →
  ∀ ν : ProbabilityMeasure ST3.LoopCollection,
    S43.IsWholePlaneNestedCLE4 ν → P801.CanonicalLocalCoupling ν →
    (∀ᵐ Γ ∂(ν : Measure ST3.LoopCollection), P38.PlaneSupported Γ) →
    ∀ (p : Bool) (ρ : LocalLaws), LocalLimits p ρ →
    ∀ P : Measure LocalSamples, LocalRealization p ρ P →
      ∃ F : LocalSamples → WallSample, GlobalReadout p ν P F

/-- Exact assembly, retaining both signed limits and every real radius. -/
theorem Gap8_of_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    P801.Gap8 := by
  intro hF hd
  obtain ⟨ν, hν, hc, hp⟩ := h1 hF hd.1
  refine ⟨ν, hν, hc, ?_⟩
  intro p
  obtain ⟨ρ, hρ⟩ := h2 hF hd.2 p
  obtain ⟨P, hP⟩ := h3 hF p ρ hρ
  obtain ⟨F, hread⟩ := h4 hF ν hν.1 hc hp p ρ hρ P hP
  letI : IsProbabilityMeasure P := hP.probability
  letI := localSamples_standardBorel
  letI := P206.wall_standardBorel
  letI := P206.auxiliary_standardBorel
  letI : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hread.1.aemeasurable).2 inferInstance
  have hl := globalReadout_limit hP hρ hread
  have hv : ∀ᵐ x ∂P.map F, ValidSystem p x.2 :=
    Lib.N78_MxpB.ae_map_of_ae_image P F hread.1.aemeasurable _
      (hread.2.1.mono fun _ hx => hx.1)
  have ha : ∀ᵐ x ∂P.map F, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace :=
    Lib.N78_MxpB.ae_map_of_ae_image P F hread.1.aemeasurable _
      (hread.2.1.mono fun _ hx => hx.2.1)
  have hm : (P.map F).map (fun x => unmarked x.2) = (ν : Measure _) := by
    rw [Measure.map_map P203.measurable_unmarked_sample hread.1]
    exact hread.2.2
  exact ⟨P.map F, P203.sphereGeometry_of_localLimit hF hl hv ha ⟨ν, hν.1, hm⟩,
    hl, hm⟩

#print axioms Gap8_of_plan

end CriticalFK.P1023
