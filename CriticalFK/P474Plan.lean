import CriticalFK.P474ListIncrements

/-! Seven remaining obligations, with checked assemblies for all three targets.
The definitions are obligations, not proved facts. See P474AELengths.length_path_two_of. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474
open S07

/-- Assemble the universal branch reader from the existing coordinate proofs in
P474TameGeometry, TameLengths, TameRemaining and TameRecords. Handle invalid marks
by the empty-geometry branch, and assemble offspring on the Borel valid-cut sets.
Q13_transport is available. Estimated 350–550 new lines. -/
def Gap1 : Prop := UniversalBranchReader

/-- Induct over the explicit finite prefixes in P474Launch, retaining measurable
versions of the marked disk, field, constant and jointly evaluated ancestor chart.
The branch-reader premise supplies history measurability. For updates use
P474TameRemaining, P474AuxFields and P474TotalCharts; read inheritedConstant using
P38.measurable_cellIndexAt and the explicit revealedLayer. This does not require
Gap1's proof. -/
def Gap2 : Prop := UniversalBranchReader →
  ∀ z ∈ F04.positiveQuadrant, ∀ c R, AdmissibleProtocol R → ∀ n k,
    AEMeasurable (fun w : FieldInput × (ℕ → ℝ) =>
      let s := launchPrefix w.1.1 c w.1.2 w.2 R n k
      (stateSeed s, s.intoAncestor)) ((signedInputLaw z c).prod freshUniforms)

/-- Equal side flags for corresponding numbered children on a common target
prefix. The chart, disk, incoming access, time, perimeter and sign already agree
by P474PinchPrefixes. Recover the side from the common oriented trace: positive
tours and negative boundary cuts. P474ListIncrements then gives equal increments,
and P474ChildImages gives all boundary images. Inputs Q13_target, Q13_transport,
P5_3 and P5_3_mixed. -/
def Gap3 : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ →
    (∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) →
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ListSideAgreement c w

/-- Exclude common children at and after separation. Pull Q13_fork to random
lists with P474RandomFork; its continued trace stays in the separated component,
whereas all subsequent reference children are outside it. Use the component
disjointness and chart-image statements of P112/P114. Repeated targets use
P474Targets.noCommonChildAfter_self. Inputs Q13_fork, Q13_transport, P5_3_mixed. -/
def Gap4 : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ →
    (∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) →
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      S44.NoCommonChildAfter (listBranch c w i) (listBranch c w j)

/-- Conditional fresh-field averaging, keeping the actual quantum disks.
Extend Q13_fresh from finite raw indices and fixed field tests to measurable
selections of distinct negative jumps and path-dependent labels, using a monotone
class argument. P474AuxFields and the joint readers supply measurability; negative
children inherit exactly c. Inputs Q13_fresh, Q13_transport and P5_3, but not the
quantum-disk factorization of Gap6. -/
def Gap5 : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ (ι : Type) [Fintype ι] (m : ℕ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ), Measurable pick → Measurable lab →
    (∀ v, Function.Injective (pick v)) → (∀ v i l, 0 < lab v i l ∧ lab v i l < 1) →
    ∀ A : Set CornerPath, MeasurableSet A →
      (∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧ sideJump v (pick v i).2 (pick v i).1 < 0) →
      AEMeasurable (forkReadout c pick lab) (forkInput z c A) ∧
      (forkInput z c A).map (forkReadout c pick lab) = freshFieldForkLaw z c pick lab A

/-- Replace the actual cut disks in the intermediate law by independent K disks.
For bounded measurable family-path tests, first prove that averaging the auxiliary
GFF gives a RootInvariant test of the pinch-marked disk. Then apply FullMarkedLaw
from P5_3, extend fixed tests to path-dependent labels, and use P474Families.family_law.
The intermediate law already resamples fields, so Q13_fresh/Gap5 is not used. -/
def Gap6 : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ (ι : Type) [Fintype ι] (m : ℕ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ), Measurable pick → Measurable lab →
    (∀ v, Function.Injective (pick v)) → (∀ v i l, 0 < lab v i l ∧ lab v i l < 1) →
    ∀ A : Set CornerPath, MeasurableSet A →
      (∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧ sideJump v (pick v i).2 (pick v i).1 < 0) →
      freshFieldForkLaw z c pick lab A = freshDiskForkLaw z c pick lab A

/-- Translate the capacity-time fork into the quantum-time splice. Start from
P474RandomFork and ClockPrefix: identify the negative cut and its boundary label,
then show additivity of the intrinsic count clock in the child chart. Use
P474AELengths.length_path_of to identify the spliced cadlag path from a.e. raw
splits, restarting at the jump for its initial split. No pointwise raw recovery
at exceptional times is permitted. -/
def Gap7 : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
    let v := inputPath c w
    let v' := branchPath (S44.branchInField (freshMarked w.1.1 (S44.sideLabel z a u)) c w.2)
    ∀ t : ℝ≥0, IsJump v (t, a) → sidePath v a t < u → u < sideLeft v a t →
      (∀ r < t, u < sidePath v a r) →
      let child := S44.childPaths (m := 1) c w (t, a)
        (fun _ => S44.cutLabel a (sideLeft v a t) (sidePath v a t) u) 0
      v'.1 = t + child.1 ∧
      (∀ r < t, v'.2.val r - v'.2.val 0 = v.2.val r - v.2.val 0) ∧
      ∀ r, t ≤ r → v'.2.val r = child.2.val (r - t)

theorem R_launch_plan (h1 : Gap1) (h2 : Gap2) : S44.R_launch := by
  intro z hz c R hR
  have := signed_prob hz c
  refine ⟨(aemeasurable_launchFamily_iff z c R hR).2 ?_,
    ae_launchFamily_equations z c R hR⟩
  apply aemeasurable_pi_iff.2
  intro n
  exact state_aemeasurable h1 (fun w => prefix_shaped w.1.1 c w.1.2 w.2 R (n + 1) n)
    (h2 h1 z hz c R hR (n + 1) n)

theorem R_lists_plan (ht : S44.Q13_target) (htr : S44.Q13_transport)
    (h : S44.P5_3) (hm : S44.P5_3_mixed)
    (h3 : Gap3) (h4 : Gap4) : S44.R_lists := by
  intro z hz c μ hμ hu
  letI := hμ
  have hu' : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1 := hu
  have hs := h3 z hz c μ hμ hu'
  filter_upwards [list_trunks_closed ht htr hz c μ hu',
    list_children_closed ht htr h hm hz c μ hu',
    list_child_images ht htr h hm hz c μ hu',
    good_on_random_list htr hm hz c μ hu',
    list_increments_of_sides ht htr h hm hz c μ hu' hs,
    hs, h4 z hz c μ hμ hu']
    with w htrunk hchild himage hgood hinc horient hafter
  intro i j
  change CompatibleBranches (listBranch c w i) (listBranch c w j) ∧ _
  refine ⟨?_, hafter i j⟩
  intro _ _ H hH hU
  refine ⟨fun t htH => ⟨(htrunk i j H hH hU t htH).1,
    hinc i j H hH hU t htH⟩, ?_⟩
  intro t htH a ch hch
  obtain ⟨n, hn, htime, hside⟩ := P229.component_mem hch
  have hcH : ch.time ≤ H := htime ▸ htH
  obtain ⟨dh, hd, hdt, _, _, _, hper, hpos⟩ := hchild i j H hH hU n ch hn hcH
  have hs := horient i j H hH hU n ch dh hn hd hcH
  have hi := himage i j H hH hU n ch dh hn hd hcH hs
  have hj := jumpComponent_of_offspring (hgood j).2.2.2.2.1 hd (hs.symm.trans hside)
  refine ⟨dh, ?_, hpos.symm, hper.symm, fun q _ => hi q⟩
  simpa only [listBranch, hdt, htime] using hj

theorem R_fork_plan (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : S44.R_fork := by
  intro z hz c
  constructor
  · intro ι _ m pick lab hp hl hinj hlabel A hA hneg
    obtain ⟨hmeas, heq⟩ := h5 z hz c ι m pick lab hp hl hinj hlabel A hA hneg
    exact ⟨hmeas, heq.trans (h6 z hz c ι m pick lab hp hl hinj hlabel A hA hneg)⟩
  · exact h7 z hz c

end CriticalFK.P474
