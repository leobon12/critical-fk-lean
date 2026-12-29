import CriticalFK.P801Defs
import CriticalFK.P38CellReadout
import CriticalFK.P38NodeDomains
import CriticalFK.P38PointCells
import CriticalFK.P203SignedLabels
import CriticalFK.P39Jordan
import IGBlueprint.Lib.N46_1Band

/-! Nonvacuity checks on the genuine canonical nesting tree of EVERY disk. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

/-- A bounded disk with simple frontier is a Jordan disk, including its
prime-end extension. This converts P38's compact trace code to the chart API. -/
theorem jordanDisk_of_trace {U : Window} (hU : S43.BoundedDisk U)
    (hj : P38.JordanTrace (P38.windowBoundary U)) : JordanDisk (onSphere U) := by
  obtain ⟨hs, ht⟩ := hj.reader_spec
  have hp : pole ∉ (P38.compactJordanReader (P38.windowBoundary U)).trace := by
    rw [ht]
    change pole ∉ frontier (onSphere U)
    rw [P38.frontier_onSphere_of_bounded hU.2]
    rintro ⟨z, hz, he⟩
    exact OnePoint.coe_ne_infty z he
  have hJ := P39.planeTrace_jordan hs hp
  have he : P39.planeTrace (P38.compactJordanReader (P38.windowBoundary U)) =
      frontier (points U) := by
    ext z
    change pt z ∈ (P38.compactJordanReader (P38.windowBoundary U)).trace ↔ _
    rw [ht]
    change pt z ∈ frontier (onSphere U) ↔ _
    rw [P38.frontier_onSphere_of_bounded hU.2]
    exact OnePoint.coe_injective.mem_set_image
  rw [he] at hJ
  obtain ⟨f, hf⟩ := hU.1
  exact Lib.N46_1.jordanDisk_pt U.isOpen (P201.conn_of_unif hf) hU.2 hJ

/-- The geometry package admits the actual S43 nesting tree, rather than
only an empty or finite toy tree. Every clause holds on one GFF sample event. -/
theorem ae_diskHierarchy_realized (hF : S43.U6_1a) {U : Window}
    (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∃ D : JordanHierarchy,
      RealizesHierarchy (diskHierarchy U c h) D := by
  have hpoint := ae_all_iff.2 (fun n : ℕ =>
    P38.ae_point_child_at_every_node hF.1 hU c (rationalPoint n))
  filter_upwards [P38.ae_childClosureInside hF.1 hU c,
    P38.s43_ae_sibling_boundaries hF hU c,
    P38.s43_ae_node_boundedDisk hF hU c,
    P38.s43_ae_node_jordanTrace hF hU c,
    P203.ae_node_labelSteps hF.1 hU c,
    P38.s43_ae_nestingGeometry hF hU c,
    P38.s43_ae_finite_large_levels hF hU c,
    P38.s43_ae_branchesShrink hF hU c, hpoint]
    with h hc hs hd hj hl hg hf hb hp
  let T := P38.nestingDomainTree U c h hc
    (fun s i j hi hj hij => (hs s hi.1).2 i j hi hj hij)
  have hfinite : ∀ ε > 0, {s : Address | s ≠ [] ∧ T.active s ∧
      ε ≤ Metric.diam (frontier (T.domain s))}.Finite := by
    intro ε hε
    apply ((hg.1 (ε / 2) (by positivity)).image Subtype.val).subset
    rintro s ⟨hne, ha, he⟩
    refine ⟨⟨s, hne, ha⟩, ?_, rfl⟩
    change ε / 2 < Metric.diam (frontier (T.domain s))
    linarith
  have hdense : ∀ s, T.active s → T.domain s ⊆
      closure (⋃ i, ⋃ (_ : T.active (i :: s)), T.domain (i :: s)) := by
    intro s ha x hx
    obtain ⟨z, hz, rfl⟩ := hx
    apply mem_closure_iff.2
    intro O hO hzO
    have hopen := (hO.preimage OnePoint.continuous_coe).inter
      (P38.nodeState U c h s).1.isOpen
    obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open hopen ⟨z, hzO, hz⟩
    obtain ⟨i, hi, hni⟩ := hp n s ha hn.2
    exact ⟨pt (rationalPoint n), hn.1,
      mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, ⟨_, hni, rfl⟩⟩⟩⟩
  have hshrink : ∀ a : ℕ → Address, (∀ n, T.active (a n)) →
      (∀ n, ∃ i, a (n + 1) = i :: a n) →
      Tendsto (fun n => Metric.diam (T.domain (a n))) atTop (𝓝 0) := by
    intro a ha hstep
    have hlen : ∀ n, n ≤ (a n).length := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        obtain ⟨i, hi⟩ := hstep n
        rw [hi, List.length_cons]
        omega
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := P38.small_plane_small_spherical hU.2 hε
    have hfin := P38.finite_all_large_plane_of_branches hU.2 hf hb hδ
    obtain ⟨N, hN⟩ := (hfin.image List.length).bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    have hsmall : P38.planeNodeWeight U c h (a n) < δ := by
      by_contra hnot
      have hle := hN (mem_image_of_mem List.length ⟨ha n, le_of_not_gt hnot⟩)
      have hnlen := hlen n
      omega
    simpa only [T, P38.nestingDomainTree, Real.dist_eq, sub_zero,
      abs_of_nonneg Metric.diam_nonneg] using
      hm (P38.nodeState U c h (a n)).1 (P38.node_domain_subset_root U c h _) hsmall.le
  let D : JordanHierarchy := {
    tree := T
    height := fun s => (P38.nodeState U c h s).2
    root_active := trivial
    jordan := fun s hne ha => jordanDisk_of_trace (hd s ha) (hj ⟨s, hne, ha⟩)
    steps := fun i s ha => hl s ha.1 i ha.2
    finite_large := hfinite
    dense_children := hdense
    shrink := hshrink }
  refine ⟨D, ?_, ?_, ?_⟩
  · intro s
    simp only [D, T, P38.nestingDomainTree, diskHierarchy, Hierarchy.active,
      P38.s43_activeNode, decide_eq_true_eq]
  · intro s ha
    change points (S43.nodeState U c h s).1 = pt ⁻¹' onSphere (P38.nodeState U c h s).1
    rw [P38.s43_nodeState]
    exact (Set.preimage_image_eq _ OnePoint.coe_injective).symm
  · intro s ha
    exact (congrArg Prod.snd (P38.s43_nodeState U c h s)).symm

/-- In particular the deterministic hierarchy type is inhabited by a disk tree. -/
theorem diskHierarchy_nonempty (hF : S43.U6_1a) {U : Window}
    (hU : S43.BoundedDisk U) (c : ℝ) :
    ∃ h : Fld U, ∃ D : JordanHierarchy, RealizesHierarchy (diskHierarchy U c h) D := by
  letI := P201.gff_prob hU.2 c
  exact (ae_diskHierarchy_realized hF hU c).exists

end CriticalFK.P801
