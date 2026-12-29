import CriticalFK.P1015Defs
import CriticalFK.P205Side

/-! The topological step after finite parents have been extracted.
This works in any topological space, without a metric or null-set argument. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1015
open S10 P801

variable {X : Type*} [TopologicalSpace X]

/-- Dense children with compact containment accumulate at every boundary
point, even after any finite collection of children has been removed. -/
theorem childCluster_of_frontier {T : P38.SeparatedDomainTree X}
    {a : List ℕ} {x : X}
    (hdense : T.domain a ⊆ closure
      (⋃ i, ⋃ (_ : T.active (i :: a)), T.domain (i :: a)))
    (hx : x ∈ frontier (T.domain a)) : ChildCluster T a x := by
  rw [(T.isOpen a).frontier_eq] at hx
  intro F
  let A := ⋃ i ∈ F, ⋃ (_ : T.active (i :: a)), T.domain (i :: a)
  let B := ⋃ i ∉ F, ⋃ (_ : T.active (i :: a)), T.domain (i :: a)
  have hA : closure A ⊆ T.domain a := by
    dsimp only [A]
    rw [F.closure_biUnion]
    intro y hy
    rcases mem_iUnion.1 hy with ⟨i, hy⟩
    rcases mem_iUnion.1 hy with ⟨_, hy⟩
    by_cases hi : T.active (i :: a)
    · simp only [hi, iUnion_true] at hy
      exact T.child_closure i a hi hy
    · simpa only [hi, iUnion_false, closure_empty, mem_empty_iff_false] using hy
  have hu : (⋃ i, ⋃ (_ : T.active (i :: a)), T.domain (i :: a)) = A ∪ B := by
    ext y
    simp only [A, B, mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi, hy⟩
      by_cases hf : i ∈ F
      · exact Or.inl ⟨i, hf, hi, hy⟩
      · exact Or.inr ⟨i, hf, hi, hy⟩
    · rintro (⟨i, _, hi, hy⟩ | ⟨i, _, hi, hy⟩) <;> exact ⟨i, hi, hy⟩
  have hc : x ∈ closure (A ∪ B) := by
    rw [← hu]
    simpa only [closure_closure] using closure_mono hdense hx.1
  rw [closure_union] at hc
  rcases hc with hc | hc
  · exact False.elim (hx.2 (hA hc))
  · exact hc

/-- Every accumulating child lies inside its parent. -/
theorem ChildCluster.mem_closure {T : P38.SeparatedDomainTree X}
    {a : List ℕ} {x : X} (hx : ChildCluster T a x) : x ∈ closure (T.domain a) := by
  apply closure_mono (s := ⋃ i ∉ (∅ : Finset ℕ),
    ⋃ (_ : T.active (i :: a)), T.domain (i :: a)) ?_ (hx ∅)
  intro y hy
  rcases mem_iUnion.1 hy with ⟨i, hy⟩
  rcases mem_iUnion.1 hy with ⟨_, hy⟩
  rcases mem_iUnion.1 hy with ⟨hi, hy⟩
  exact T.child_closure i a hi (subset_closure hy)

/-- Infinitely many distinct siblings cannot accumulate inside a child. -/
theorem ChildCluster.not_mem_child {T : P38.SeparatedDomainTree X}
    {a : List ℕ} {x : X} (hx : ChildCluster T a x)
    (i : ℕ) (hi : T.active (i :: a)) : x ∉ T.domain (i :: a) := by
  have hd : Disjoint (T.domain (i :: a))
      (⋃ j ∉ ({i} : Finset ℕ), ⋃ (_ : T.active (j :: a)), T.domain (j :: a)) := by
    apply disjoint_left.2
    intro y hy hy'
    rcases mem_iUnion.1 hy' with ⟨j, hy'⟩
    rcases mem_iUnion.1 hy' with ⟨hj, hy'⟩
    rcases mem_iUnion.1 hy' with ⟨ha, hy'⟩
    have hji : j ≠ i := by simpa using hj
    exact (T.siblings a i j hi ha hji.symm).le_bot
      ⟨subset_closure hy, subset_closure hy'⟩
  intro hxi
  exact (hd.closure_right (T.isOpen _)).le_bot ⟨hxi, hx {i}⟩

/-- The same exclusion holds for any strict descendant. -/
theorem ChildCluster.not_mem_descendant {T : P38.SeparatedDomainTree X}
    {a s : List ℕ} {x : X} (hx : ChildCluster T a x)
    (hs : s ≠ []) (ha : T.active (s ++ a)) : x ∉ T.domain (s ++ a) := by
  rcases List.eq_nil_or_concat' s with he | ⟨s, i, rfl⟩
  · exact (hs he).elim
  · rw [List.append_assoc] at ha ⊢
    exact fun h => hx.not_mem_child i (T.active_suffix s (i :: a) ha)
      (T.domain_suffix s (i :: a) ha h)

/-- Re-rooting at a child preserves the accumulation certificate. -/
theorem ChildCluster.shift {T : P38.SeparatedDomainTree X}
    {a : List ℕ} {i : ℕ} {x : X} (hx : ChildCluster T (a ++ [i]) x) :
    ChildCluster (T.shift i) a x := hx

/-- Two distinct parents with accumulating children force a nonroot
boundary. Siblings have disjoint closures; nested nodes reduce to the
fact that accumulation cannot occur in a fixed child's interior. -/
theorem two_clusters_boundary (T : P38.SeparatedDomainTree X)
    {a b : List ℕ} {x : X} (ha : T.active a) (hb : T.active b)
    (hne : a ≠ b) (hxa : ChildCluster T a x) (hxb : ChildCluster T b x) :
    (a ≠ [] ∧ x ∈ frontier (T.domain a)) ∨
      (b ≠ [] ∧ x ∈ frontier (T.domain b)) := by
  induction a using List.reverseRecOn generalizing T b with
  | nil =>
    right
    refine ⟨hne.symm, ?_⟩
    rw [(T.isOpen b).frontier_eq]
    exact ⟨hxb.mem_closure, by
      simpa only [List.append_nil] using
        hxa.not_mem_descendant hne.symm (by simpa only [List.append_nil] using hb)⟩
  | append_singleton a i ih =>
    rcases List.eq_nil_or_concat' b with rfl | ⟨b, j, rfl⟩
    · left
      refine ⟨hne, ?_⟩
      rw [(T.isOpen _).frontier_eq]
      exact ⟨hxa.mem_closure, by
        simpa only [List.append_nil] using
          hxb.not_mem_descendant hne (by simpa only [List.append_nil] using ha)⟩
    · by_cases hij : i = j
      · subst j
        rcases ih (T.shift i) ha hb
            (fun he => hne (congrArg (· ++ [i]) he)) hxa.shift hxb.shift with h | h
        · exact Or.inl ⟨by simp, h.2⟩
        · exact Or.inr ⟨by simp, h.2⟩
      · have hd := T.siblings [] i j (T.active_suffix a [i] ha)
          (T.active_suffix b [j] hb) hij
        exact (hd.le_bot
          ⟨closure_mono (T.domain_suffix a [i] ha) hxa.mem_closure,
           closure_mono (T.domain_suffix b [j] hb) hxb.mem_closure⟩).elim

/-- A nonroot node of a realized side tree is the boundary of a listed wall. -/
theorem boundary_mem_wall {p : Bool} {k : PlaneField} {T : WallSystem}
    (hT : ValidSystem p T) {V : S10.Wall} {t : Side} {D : JordanHierarchy}
    (hD : SideTree k T V t D) {a : List ℕ} (ha : a ≠ [])
    (haa : D.tree.active a) {x : ST3.Sphere}
    (hx : x ∈ frontier (D.tree.domain a)) :
    ∃ W, Occurs T W ∧ x ∈ W.loop.trace := by
  obtain ⟨W, s, hW, he, _⟩ := hD.2.2.1 a ha haa
  obtain ⟨B, hB⟩ := P205.side_twoSides (hT.1 W hW).1 s
  refine ⟨W, hW, ?_⟩
  rwa [← he, hB.frontierA] at hx

/-- The certificate has no hidden geometric conclusion: its cluster branch
is discharged by the separated-tree argument above. -/
theorem boundaryCertificate_sound {p : Bool} {k : PlaneField} {T : WallSystem}
    (hT : ValidSystem p T) {x : ST3.Sphere} (hx : BoundaryCertificate k T x) :
    ∃ W, Occurs T W ∧ x ∈ W.loop.trace := by
  rcases hx with hx | ⟨V, t, D, _, hD, a, b, ha, hb, hne, hxa, hxb⟩
  · exact hx
  · rcases two_clusters_boundary D.tree ha hb hne hxa hxb with h | h
    · exact boundary_mem_wall hT hD h.1 ha h.2
    · exact boundary_mem_wall hT hD h.1 hb h.2

end CriticalFK.P1015
