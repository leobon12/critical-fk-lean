import CriticalFK.P221ChartBounds
import CriticalFK.P221NestedPatterns

/-! A chart without an actual caller operation contributes only empty or
full domain data. Its numerical relative depth need not be bounded. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

def UsesChart (C : UnroutedCaller) (O : Set ℂ) : Prop :=
  (callerOperation C ∩ O).Nonempty ∧ (points C.node.domain ∩ O).Nonempty

theorem chart_subset_domain_of_no_operation (C : UnroutedCaller)
    {O : Set ℂ} (hO : IsPreconnected O)
    (hn : ¬ (callerOperation C ∩ O).Nonempty)
    (hi : (points C.node.domain ∩ O).Nonempty) : O ⊆ points C.node.domain := by
  apply hO.subset_of_closure_inter_subset
    (show IsOpen (points C.node.domain) from C.node.domain.isOpen)
    (by simpa only [inter_comm] using hi)
  rintro x ⟨hc, hx⟩
  by_contra hd
  apply hn
  exact ⟨x, Or.inl (Or.inl ⟨hc, fun h => hd (interior_subset h)⟩), hx⟩

theorem closure_misses_open_of_domain_misses (D O : Set ℂ) (hO : IsOpen O)
    (hn : ¬ (D ∩ O).Nonempty) : closure D ∩ O = ∅ := by
  have hs : D ⊆ Oᶜ := fun x hx ho => hn ⟨x, hx, ho⟩
  have hc : closure D ⊆ Oᶜ := closure_minimal hs hO.isClosed_compl
  exact eq_empty_iff_forall_notMem.mpr fun x hx => hc hx.1 hx.2

theorem unused_chart_geometry (C : UnroutedCaller) (G : Fin 3 → Set ℂ)
    (O : Window) (hO : IsPreconnected (points O))
    (hT : ∀ k : Fin 2, stageTrace C k = frontier (points C.node.domain) ∪
      (points C.node.domain \ G ⟨k.val + 1, by omega⟩))
    (hn : ¬ UsesChart C (points O)) :
    (points C.node.domain ∩ points O = ∅ ∨
      points C.node.domain ∩ points O = points O) ∧
      ∀ k, stageTrace C k ∩ points O = ∅ := by
  by_cases hi : (points C.node.domain ∩ points O).Nonempty
  · have hop : ¬ (callerOperation C ∩ points O).Nonempty := fun h => hn ⟨h, hi⟩
    refine ⟨Or.inr (inter_eq_right.mpr (chart_subset_domain_of_no_operation C hO hop hi)), ?_⟩
    intro k
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxO⟩
    apply hop
    refine ⟨x, ?_, hxO⟩
    have hzero : k = 0 ∨ k = 1 := by omega
    rcases hzero with rfl | rfl
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · refine ⟨Or.inl (not_nonempty_iff_eq_empty.mp hi), ?_⟩
    have hc := closure_misses_open_of_domain_misses (points C.node.domain)
      (points O) O.isOpen hi
    intro k
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxO⟩
    have hcl : x ∈ closure (points C.node.domain) := by
      rw [hT k] at hx
      exact hx.elim (fun h => frontier_subset_closure h) (fun h => subset_closure h.1)
    exact Set.notMem_empty x (hc ▸ ⟨hcl, hxO⟩)

/-- Passing to a used-chart subtype and its complement is a finite union;
the choices of callers in either part need not be countable. -/
theorem finite_range_of_cases {T A : Type*} (P : T → Prop) (f : T → A)
    (hy : (range (fun t : {t // P t} => f t.val)).Finite)
    (hn : (range (fun t : {t // ¬ P t} => f t.val)).Finite) : (range f).Finite := by
  apply (hy.union hn).subset
  rintro _ ⟨t, rfl⟩
  by_cases ht : P t
  · exact Or.inl ⟨⟨t, ht⟩, rfl⟩
  · exact Or.inr ⟨⟨t, ht⟩, rfl⟩

theorem finite_unused_chart_domains {T : Type*} (C : T → UnroutedCaller)
    (G : T → Fin 3 → Set ℂ) (B O : Window) (hBO : B ≤ O)
    (hO : IsPreconnected (points O))
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k = frontier (points (C t).node.domain) ∪
      (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hn : ∀ t, ¬ UsesChart (C t) (points O)) :
    (range (fun t => points (C t).node.domain ∩ points B)).Finite := by
  apply (Set.toFinite ({∅, points B} : Set (Set ℂ))).subset
  rintro _ ⟨t, rfl⟩
  change points (C t).node.domain ∩ points B ∈ ({∅, points B} : Set (Set ℂ))
  have he : (points (C t).node.domain ∩ points O) ∩ points B =
      points (C t).node.domain ∩ points B := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hBO h.2⟩, h.2⟩⟩
  rw [← he]
  rcases (unused_chart_geometry (C t) (G t) O hO (hT t) (hn t)).1 with h | h
  · simp [h]
  · rw [h, inter_eq_right.mpr (show points B ⊆ points O from hBO)]
    simp

theorem unused_chart_traces {T : Type*} (C : T → UnroutedCaller)
    (G : T → Fin 3 → Set ℂ) (B O : Window) (hBO : B ≤ O)
    (hO : IsPreconnected (points O))
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k = frontier (points (C t).node.domain) ∪
      (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hn : ∀ t, ¬ UsesChart (C t) (points O)) :
    ∀ t k, stageTrace (C t) k ∩ points B = ∅ := by
  intro t k
  apply subset_empty_iff.mp
  have ht := (unused_chart_geometry (C t) (G t) O hO (hT t) (hn t)).2 k
  rw [← ht]
  exact inter_subset_inter_right _ hBO

theorem finite_unused_chart_complements {T : Type*} (C : T → UnroutedCaller)
    (G : T → Fin 3 → Set ℂ) (B O : Window) (hBO : B ≤ O)
    (hO : IsPreconnected (points O))
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k = frontier (points (C t).node.domain) ∪
      (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hn : ∀ t, ¬ UsesChart (C t) (points O)) :
    (range (fun t k => (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite := by
  have hf := finite_unused_chart_domains C G B O hBO hO hT hn
  apply (hf.image (fun D : Set ℂ => fun _ : Fin 2 => D)).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨_, ⟨t, rfl⟩, funext fun k => ?_⟩
  have ht := unused_chart_traces C G B O hBO hO hT hn t k
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    exact ⟨⟨hx, fun h => Set.notMem_empty x (ht ▸ ⟨h, hxB⟩)⟩, hxB⟩
  · exact fun h => ⟨h.1.1, h.2⟩

end CriticalFK.P221
