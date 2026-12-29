import CriticalFK.I01DefsPrimaryExtraction

noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.I01

/-- Finite fan realization, pp.71–73,109. from: TutteRealization,
DiskEncoding, S08 exact slot peeling. The selector is tested on the actual
pair law, and every successful event retains its full incidence certificate. -/
def FiniteFanRealization : Prop :=
  ∀ P : ℝ, 0 < P →
    Measurable (palmWeight P) ∧ IsProbabilityMeasure (pairLaw P) ∧
    ∀ᵐ z ∂pairLaw P,
      (∃ pair, embeddedCut (markedLoop z) = some pair) ∧
      (∀ a, Measurable (fun y : PalmSample => finitePrimary y P (pairAreaUnit P) a)) ∧
      S12.PrefixClosed (finitePrimary z P (pairAreaUnit P)) ∧
      ∀ a c, finiteCaller z a = some c →
        Function.Injective c.disk.dart ∧
        (∀ event ∈ callerTrace z.2.1 c, Function.Injective event.child.dart)

/-- D7.1, p.109. from: CommonExtractionExists (early primary clause),
FiniteFanRealization, S08.CountableFreshCoupling, S11 canonical births.
The early clause is an explicit existence obligation, not a later estimate. -/
def D7_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : PrimaryData Ω),
    IsPrimaryExtraction x → S12.D7_1 (primaryExperiment x)

/-- L7.2 encoding, pp.109–110. from: CommonExtractionExists,
S08.CountableTargetCoupling, S10.P6_7. Positive callers only. -/
def L7_2_encoding : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : PrimaryData Ω),
    IsPrimaryExtraction x → S12.L7_2_encoding_repaired (primaryExperiment x)

/-- L7.2 mesh, pp.109–110. from: CommonExtractionExists,S10.L6_8.
Uses pairwise mesh, including all remaining siblings. -/
def L7_2_mesh : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : PrimaryData Ω),
    IsPrimaryExtraction x → S12.L7_2_mesh_exact (primaryExperiment x)

/-- L7.2 joint, pp.109–110. from: CommonExtractionExists,S09.P5_16,
S09.P5_17. Full terminal lifetimes are not convergence coordinates. -/
def L7_2_joint : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : PrimaryData Ω),
    IsPrimaryExtraction x → S12.L7_2_joint_repaired (primaryExperiment x)

/-- L7.2 actual all-target realization, pp.109–110. from:
L7_2_encoding,L7_2_mesh,L7_2_joint,PrimaryCellComparison. The physical cells
are images of full original flags, including point disks. -/
def L7_2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : PrimaryData Ω), IsPrimaryExtraction x →
    S12.L7_2_encoding_repaired (primaryExperiment x) ∧
    S12.L7_2_mesh_exact (primaryExperiment x) ∧
    S12.L7_2_joint_repaired (primaryExperiment x) ∧ PrimaryCellComparison x

theorem D7_1_of_extraction : D7_1 := fun _ _ _ h => h.2.2.1
theorem L7_2_encoding_of_extraction : L7_2_encoding := fun _ _ _ h => h.2.2.2.1
theorem L7_2_mesh_of_extraction : L7_2_mesh := fun _ _ _ h => h.2.2.2.2.1
theorem L7_2_joint_of_extraction : L7_2_joint := fun _ _ _ h => h.2.2.2.2.2.1

theorem L7_2_of (he : L7_2_encoding) (hm : L7_2_mesh) (hj : L7_2_joint) : L7_2 := by
  intro Ω m x h
  exact ⟨he Ω x h, hm Ω x h, hj Ω x h, h.2.2.2.2.2.2.1⟩

end CriticalFK.I01
