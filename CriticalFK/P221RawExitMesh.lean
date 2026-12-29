import CriticalFK.P221RestartMesh
import CriticalFK.P221TerminalCells
import CriticalFK.P221LargeSides
import CriticalFK.P221Barriers

/-! A bounded raw hierarchy has a vanishing mesh. The proof combines the
stopped meshes at every restart with the null family of ordinary and shifted
walls; it does not assume the conclusion for the raw hierarchy. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem rawNice_restart {R : HalfNode} (hR : RawNice R) (a : List ℕ) :
    RawNice (sweepNode R.domain R.mean R.field a) := by
  intro b hb
  have he := restarted_continuation_data R.domain R.mean R.field a b
  have hd := congrArg HalfNode.domain he
  have hn := (nice_restartData _).mpr (hR (a ++ b) (hd ▸ hb))
  exact (nice_restartData _).mp ((congrArg P211.Nice he).symm ▸ hn)

theorem window_lt_of_closure_subset {D E : Window}
    (hD : (points D).Nonempty) (hb : Bornology.IsBounded (points D))
    (hc : closure (points E) ⊆ points D) : E < D := by
  apply lt_of_le_of_ne (subset_closure.trans hc)
  intro he
  have hclosed : IsClosed (points D) := isClosed_of_closure_subset (he ▸ hc)
  have hu := (isClopen_iff.mp ⟨hclosed, D.isOpen⟩).resolve_left hD.ne_empty
  exact NormedSpace.unbounded_univ ℝ ℂ (hu ▸ hb)

/-- The wall species may vary with the raw address. Both species are
handled in one finite set of possible exit domains. -/
theorem finite_large_raw_of_present (J : AuxiliaryField)
    (hv : ∀ p, ValidSystem p (walls p J))
    (hp : ∀ p W, Occurs (walls p J) W → pole ∉ W.loop.trace)
    (R : HalfNode) (hR : RawNice R) (hb : Bornology.IsBounded (points R.domain))
    (hk : ∀ a, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
      ∃ p, P211.KE (walls p J) (sweepNode R.domain R.mean R.field a))
    (hm : ∀ a, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
      ∀ ε > 0, {b : List ℕ |
        (sweepNode (sweepNode R.domain R.mean R.field a).domain
          (sweepNode R.domain R.mean R.field a).mean
          (sweepNode R.domain R.mean R.field a).field b).present = true ∧
        ε ≤ diam (closure (points (sweepNode (sweepNode R.domain R.mean R.field a).domain
          (sweepNode R.domain R.mean R.field a).mean
          (sweepNode R.domain R.mean R.field a).field b).domain))}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    {a : List ℕ | ε ≤ diam (closure (points (sweepNode R.domain R.mean R.field a).domain))}.Finite := by
  let N (a : List ℕ) := sweepNode R.domain R.mean R.field a
  let P (E : Window) := ε ≤ diam (closure (points E))
  let F (p : Bool) := {E : Window | P211.EW (walls p J) E ∧
    closure (points E) ⊆ closure (points R.domain) ∧ P E}
  have hf (p : Bool) : (F p).Finite :=
    finite_large_wall_sides (hv p) (hp p) hb.isCompact_closure hε
  have hne (E : Window) (h : P E) : (points E).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hz : ε ≤ 0 := by simpa [P, he] using h
    exact (not_le_of_gt hε) hz
  have hmono (a b : List ℕ) (h : P (N (a ++ b)).domain) : P (N a).domain :=
    h.trans (diam_mono (closure_mono (P214.sweepNode_domain_subset _ _ _ a b))
      (hb.subset (P214.sweepNode_domain_subset_root _ _ _ a)).closure)
  refine finite_raw_of_finite_exit_domains R P (fun a => hne _) hmono ?_
    (F false ∪ F true) ((hf false).union (hf true)) ?_
  · intro a
    by_cases ha : (points (N a).domain).Nonempty
    · have hf' := hm a ha ε hε
      convert hf' using 1
      ext b
      change (_ ∧ ε ≤ diam (closure (points (sweepNode R.domain R.mean R.field (a ++ b)).domain))) ↔
        (_ ∧ ε ≤ diam (closure (points (sweepNode (N a).domain (N a).mean (N a).field b).domain)))
      rw [raw_restart_domain]
    · apply Set.finite_empty.subset
      rintro b ⟨_, hb'⟩
      exact (ha (hne _ (hmono a b hb'))).elim
  · intro a b ht hd
    have hna := hne _ (hmono a b hd)
    obtain ⟨i, hi, he⟩ := terminal_full_cell (N a) (rawNice_restart hR a) hna ht
    rw [raw_restart_domain] at he
    obtain ⟨p, hkp⟩ := hk a hna
    have hEW : P211.EW (walls p J) (N (a ++ b)).domain := he.symm ▸ hkp i hi
    have hmem : (N (a ++ b)).domain ∈ F p :=
      ⟨hEW, closure_mono (P214.sweepNode_domain_subset_root _ _ _ (a ++ b)), hd⟩
    refine ⟨by cases p <;> simp only [mem_union] <;> tauto, ?_⟩
    apply window_lt_of_closure_subset hna
      (hb.subset (P214.sweepNode_domain_subset_root _ _ _ a))
    rw [he]
    exact (hR a hna).rim i hi

theorem finite_large_raw (J : AuxiliaryField)
    (hv : ∀ p, ValidSystem p (walls p J))
    (hp : ∀ p W, Occurs (walls p J) W → pole ∉ W.loop.trace)
    (R : HalfNode) (hR : RawNice R) (hb : Bornology.IsBounded (points R.domain))
    (hk : ∀ a, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
      ∃ p, P211.KE (walls p J) (sweepNode R.domain R.mean R.field a))
    (hm : ∀ a, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
      UniformActiveMesh (sweepNode R.domain R.mean R.field a).domain
        (sweepNode R.domain R.mean R.field a).mean (sweepNode R.domain R.mean R.field a).field ∧
      StageNullFamily (sweepNode R.domain R.mean R.field a).domain
        (sweepNode R.domain R.mean R.field a).mean (sweepNode R.domain R.mean R.field a).field)
    {ε : ℝ} (hε : 0 < ε) :
    {a : List ℕ | ε ≤ diam (closure (points (sweepNode R.domain R.mean R.field a).domain))}.Finite :=
  finite_large_raw_of_present J hv hp R hR hb hk
    (fun a ha _ he => finite_large_present _ _ _
      (hb.subset (P214.sweepNode_domain_subset_root _ _ _ a)) (hm a ha).1 (hm a ha).2 he) hε

/-- Finiteness over all generations gives a single late-generation mesh. -/
theorem raw_mesh_of_finite_large (R : HalfNode)
    (hf : ∀ ε > 0,
      {a : List ℕ | ε ≤ diam (closure (points (sweepNode R.domain R.mean R.field a).domain))}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ a : List ℕ, n ≤ a.length →
      diam (closure (points (sweepNode R.domain R.mean R.field a).domain)) < ε := by
  obtain ⟨n, hn⟩ := ((hf ε hε).image List.length).bddAbove
  refine ⟨n + 1, fun a ha => lt_of_not_ge fun hd => ?_⟩
  have hle := hn ⟨a, hd, rfl⟩
  omega

/-- The mesh controls every complementary component of the raw drawing,
including thin passages which meet the smaller ball. -/
theorem raw_components_eventually_internal (R : HalfNode)
    (hb : Bornology.IsBounded (points R.domain))
    (hf : ∀ ε > 0,
      {a : List ℕ | ε ≤ diam (closure (points (sweepNode R.domain R.mean R.field a).domain))}.Finite)
    (z : ℂ) (r t : ℝ) (hrt : r < t) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ x ∈ (points R.domain \ rawDrawing R.domain R.mean R.field m) ∩ closedBall z r,
      closure (connectedComponentIn (points R.domain \ rawDrawing R.domain R.mean R.field m) x) ⊆ ball z t := by
  obtain ⟨n, hn⟩ := raw_mesh_of_finite_large R hf (sub_pos.mpr hrt)
  refine ⟨n, ?_⟩
  intro m hm x hx
  obtain ⟨a, ha, hxa⟩ := raw_complement_covered _ _ _ m x hx.1
  have hsub : connectedComponentIn (points R.domain \ rawDrawing R.domain R.mean R.field m) x ⊆
      points (sweepNode R.domain R.mean R.field a).domain := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (sweepNode R.domain R.mean R.field a).domain.isOpen
      ⟨x, mem_connectedComponentIn hx.1, hxa⟩
    rintro y ⟨hycl, hyc⟩
    obtain ⟨b, hb', hyb⟩ := raw_complement_covered _ _ _ m y
      (connectedComponentIn_subset _ _ hyc)
    by_cases he : a = b
    · exact he.symm ▸ hyb
    · have hd : Disjoint (points (sweepNode R.domain R.mean R.field b).domain)
          (points (sweepNode R.domain R.mean R.field a).domain) := by
        refine disjoint_left.mpr fun w hwb hwa => he ?_
        exact raw_address_unique _ _ _ _ _ (ha.trans hb'.symm) w hwa hwb
      exact (hd.closure_right (sweepNode R.domain R.mean R.field b).domain.isOpen).le_bot
        ⟨hyb, hycl⟩ |>.elim
  apply component_internal_of_diameter hx.1 hx.2
    ((hb.subset (P214.sweepNode_domain_subset_root _ _ _ a)).subset hsub)
  exact (diam_mono (closure_mono hsub)
    (hb.subset (P214.sweepNode_domain_subset_root _ _ _ a)).closure).trans_lt
      (hn a (ha ▸ hm))

end CriticalFK.P221
