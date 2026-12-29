import CriticalFK.P38CellReadout
import CriticalFK.P38S43Assembly

/-! P1027: the loops of a nested readout in the closure of a first cell are
its boundary and the loops of the readout of this cell. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1027
open ST3 P38

/-- The occurrences in the closed cell `n`: its boundary, once, and one
occurrence for every occurrence of the fresh readout `Δ` in the cell. -/
theorem closed_cell {U : Window} {c : ℝ} {k : Fld U}
    (hc : ChildClosureInside U c k)
    (hs : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
      Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
        (frontier (onSphere (nodeState U c k (j :: s)).1)))
    {Γ Δ : LoopCollection} (hΓ : S43.IsNestedReadout U c k Γ)
    (n : ℕ) (hn : ActiveNode U c k [n])
    (hΔ : S43.IsNestedReadout (nodeState U c k [n]).1 (nodeState U c k [n]).2
      (restrictField (nodeState U c k [n]).1 k) Δ) :
    ∃ b : Option (Occurrence Δ) ≃ {i : Occurrence Γ // (occurrenceLoop i).trace ⊆
        closure (onSphere (nodeState U c k [n]).1)},
      (∀ i, (occurrenceLoop (b (some i)).1).trace = (occurrenceLoop i).trace) ∧
      (occurrenceLoop (b none).1).trace = frontier (onSphere (nodeState U c k [n]).1) := by
  let T := nestingDomainTree U c k hc hs
  obtain ⟨⟨e, he⟩, -⟩ := s43_readout_iff.1 hΓ
  obtain ⟨⟨d, hd⟩, -⟩ := s43_readout_iff.1 hΔ
  let A := ActiveIndex (nodeState U c k [n]).1 (nodeState U c k [n]).2
    (restrictField (nodeState U c k [n]).1 k)
  let app : Option A → ActiveIndex U c k
    | none => ⟨[n], List.cons_ne_nil _ _, hn⟩
    | some s => ⟨s.val ++ [n], by simp, (activeNode_append U c k s.val [n]).2 ⟨hn, s.property.2⟩⟩
  have happ : ∀ o, closure (T.domain (app o).val) ⊆ closure (T.domain [n]) := by
    rintro (_ | s)
    · exact Subset.rfl
    · exact (T.closure_proper_suffix s.property.1 [n] (app (some s)).property.2).trans subset_closure
  let F : Option A → {i : Occurrence Γ // (occurrenceLoop i).trace ⊆
      closure (onSphere (nodeState U c k [n]).1)} := fun o => ⟨e (app o), by
    rw [he]; exact frontier_subset_closure.trans (happ o)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro o o' hh
      have h1 : (app o).val = (app o').val := congrArg Subtype.val (e.injective (congrArg Subtype.val hh))
      rcases o with _ | s <;> rcases o' with _ | s'
      · rfl
      · have h2 : [] ++ [n] = s'.val ++ [n] := h1
        exact absurd (List.append_cancel_right h2).symm s'.property.1
      · have h2 : s.val ++ [n] = [] ++ [n] := h1
        exact absurd (List.append_cancel_right h2) s.property.1
      · exact congrArg some (Subtype.ext (List.append_cancel_right h1))
    · intro i
      set v := e.symm i.val with hv
      have hev : e v = i.val := e.apply_symm_apply _
      have ht : (occurrenceLoop i.val).trace = frontier (T.domain v.val) := by
        rw [← hev]; exact he v
      have hne : (frontier (T.domain v.val)).Nonempty := by rw [← ht]; exact range_nonempty _
      have hin : frontier (T.domain v.val) ⊆ closure (T.domain [n]) := by rw [← ht]; exact i.property
      suffices h : ∃ o, app o = v by
        obtain ⟨o, ho⟩ := h
        exact ⟨o, Subtype.ext (by show e (app o) = _; rw [ho, hev])⟩
      obtain ⟨r, m, hr⟩ := (List.eq_nil_or_concat' v.val).resolve_left v.property.1
      have hra : T.active (r ++ [m]) := hr ▸ v.property.2
      have hm : m = n := by
        by_contra hmn
        obtain ⟨x, hx⟩ := hne
        have h1 : x ∈ closure (T.domain [m]) := by
          rw [hr] at hx
          exact closure_mono (T.domain_suffix r [m] hra) (frontier_subset_closure hx)
        exact disjoint_left.1 (T.siblings [] m n (T.active_suffix r [m] hra) hn hmn) h1 (hin hx)
      subst hm
      rcases eq_or_ne r [] with rfl | hr0
      · exact ⟨none, Subtype.ext hr.symm⟩
      · exact ⟨some ⟨r, hr0, ((activeNode_append U c k r [m]).1 hra).2⟩, Subtype.ext hr.symm⟩
  refine ⟨(Equiv.optionCongr d.symm).trans (Equiv.ofBijective F hF), fun i => ?_, he _⟩
  show (occurrenceLoop (e (app (some (d.symm i))))).trace = _
  rw [he]
  have h1 := hd (d.symm i)
  rw [d.apply_symm_apply] at h1
  rw [h1]
  exact congrArg (fun p : Window × ℝ => frontier (onSphere p.1)) (nodeState_append U c k (d.symm i).val [n])

/-- Almost surely, for every first cell, with the reader of the cell. -/
theorem ae_closed_cell (h : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ n, ActiveNode U c k [n] →
    ∃ b : Option (Occurrence (nestingCollectionReader (nodeState U c k [n]).1 (nodeState U c k [n]).2
        (restrictField (nodeState U c k [n]).1 k))) ≃
        {i : Occurrence (nestingCollectionReader U c k) // (occurrenceLoop i).trace ⊆
          closure (onSphere (nodeState U c k [n]).1)},
      (∀ i, (occurrenceLoop (b (some i)).1).trace = (occurrenceLoop i).trace) ∧
      (occurrenceLoop (b none).1).trace = frontier (onSphere (nodeState U c k [n]).1) := by
  filter_upwards [ae_childClosureInside h.1 hU c, s43_ae_sibling_boundaries h hU c,
    s43_ae_nestingCollectionReader h hU c, s43_ae_restrict_cell_readout h hU c] with k hc hs hr ht n hn
  refine closed_cell hc (fun s i j hi hj hij => (hs s hi.1).2 i j hi hj hij) hr.1 n hn ?_
  have h1 := ht [n] hn
  rw [s43_reader_eq_of_readout h1 (filterCollection_simpleDisjoint hr.2 _)]
  exact h1

#print axioms ae_closed_cell
end CriticalFK.P1027
