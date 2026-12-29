import CriticalFK.P1015Clusters

/-! The exact arc-propagation target, split into boundary coverage and
marking. These are obligations, not claimed proofs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1015
open S10 P801

/-- Produce the finite-parent accumulation certificate in both directions.
Use compact containment and dense children in `JordanHierarchy`, then
`P38.finite_large_cells_of_frontiers` in a chart avoiding one common child.
Transfer the small children with `SameContainedWalls`; their side-height
classes distinguish the two parents. Use `childCluster_of_frontier` and
`two_clusters_boundary` in `P1015Clusters.lean`, and the finite-separator
tools in `P202Separate.lean`. -/
def Gap1 : Prop :=
  ∀ (p : Bool) (h k : PlaneField) (S T : WallSystem) (O : Region),
    ArcData p h k S T O →
    (∀ W, Occurs S W → ∀ x ∈ W.loop.trace ∩ O, BoundaryCertificate k T x) ∧
    (∀ V, Occurs T V → ∀ x ∈ V.loop.trace ∩ O, BoundaryCertificate h S x)

/-- Recover marks given pointwise boundary coverage in both directions.
First extend common arcs locally using `P208.curve_in_one_wall` from
`P208LocalGerms.lean`; a Curve may backtrack, so its openTrace need not
be open in its containing loop. Localize sleeves using `P206SleeveLocal.lean`,
compare the actual side traces, exclude a reversed jump, and use
the integer residue argument of `P208Labels.lean` to reduce the levels
to [0,4). -/
def Gap2 : Prop :=
  ∀ (p : Bool) (h k : PlaneField) (S T : WallSystem) (O : Region),
    ArcData p h k S T O → BoundaryCoverage O S T →
    ∀ (W V : S10.Wall) (a : Curve), Occurs S W → Occurs T V →
      a.Nontrivial → a.openTrace ⊆ O →
      a.trace ⊆ W.loop.trace → a.trace ⊆ V.loop.trace → PortionMarks O W V a

/-- Transfer one portion once coverage and its two marks have been proved. -/
theorem portion_of_coverage_marks {p : Bool} {S T : WallSystem} {O : Region}
    (hT : ValidSystem p T)
    (hcover : ∀ W, Occurs S W → ∀ x ∈ W.loop.trace ∩ O,
      ∃ V, Occurs T V ∧ x ∈ V.loop.trace)
    (hmarks : ∀ (W V : S10.Wall) (a : Curve), Occurs S W → Occurs T V →
      a.Nontrivial → a.openTrace ⊆ O → a.trace ⊆ W.loop.trace →
      a.trace ⊆ V.loop.trace → PortionMarks O W V a)
    {a : Curve} {c : ℤ} {left : Region} (ha : LocalPortion O S a c left) :
    LocalPortion O T a c left := by
  obtain ⟨hne, hO, W, hW, hat, hc, hl⟩ := ha
  obtain ⟨V, hV, hav⟩ := P208.curve_in_one_wall hT a (fun x hx =>
    hcover W hW x ⟨hat ((image_mono Ioo_subset_Icc_self) hx), hO hx⟩)
  obtain ⟨he, hside⟩ := hmarks W V a hW hV hne hO hat hav
  refine ⟨hne, hO, V, hV, hav, hc.trans he, ?_⟩
  intro x hx
  obtain ⟨M, hM, hxM, hMO, hleft⟩ := hl x hx
  obtain ⟨N, hN, hxN, hNO, hMN⟩ := hside x hx
  refine ⟨M ∩ N, hM.inter hN, ⟨hxM, hxN⟩, inter_subset_left.trans hMO, ?_⟩
  calc
    left ∩ (M ∩ N) = (left ∩ M) ∩ N := (inter_assoc _ _ _).symm
    _ = (W.left ∩ M) ∩ N := by rw [hleft]
    _ = (W.left ∩ N) ∩ M := by ext z; simp only [mem_inter_iff]; tauto
    _ = (V.left ∩ N) ∩ M := by rw [hMN]
    _ = V.left ∩ (M ∩ N) := by ext z; simp only [mem_inter_iff]; tauto

/-- Assembly has precisely the requested target, with the two remaining
closed obligations displayed rather than hidden in new axioms. -/
theorem Gap13_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P801.Gap13 := by
  intro p h k S T O hO hS hT hs ht halign hd hd' hc
  let H : ArcData p h k S T O := ⟨hO, hS, hT, hs, ht, halign, hd, hd', hc⟩
  obtain ⟨hST, hTS⟩ := h1 p h k S T O H
  have hcover : BoundaryCoverage O S T :=
    ⟨fun W hW x hx => boundaryCertificate_sound hT (hST W hW x hx),
     fun V hV x hx => boundaryCertificate_sound hS (hTS V hV x hx)⟩
  intro a c left
  constructor
  · apply portion_of_coverage_marks hT
    · exact hcover.1
    · exact h2 p h k S T O H hcover
  · apply portion_of_coverage_marks hS
    · exact hcover.2
    · intro V W a hV hW hne hO haV haW
      obtain ⟨hl, hs⟩ := h2 p h k S T O H hcover W V a hW hV hne hO haW haV
      exact ⟨hl.symm, fun x hx => by
        obtain ⟨N, hN, hxN, hNO, hside⟩ := hs x hx
        exact ⟨N, hN, hxN, hNO, hside.symm⟩⟩

end CriticalFK.P1015
