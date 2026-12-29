import CriticalFK.P2077Class
import CriticalFK.P2006Lists

/-! P2077: a route which meets O belongs to a caller whose rim or layer meets O; and coding of finitely many classes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P2077
open S11 P227

/-! ### Classes -/

theorem code {X : Type*} (g : ℕ → X) (S : Set ℕ) (h : (g '' S).Finite) : ∃ (N : ℕ) (g' : ℕ → Fin N), ∀ s ∈ S, ∀ t ∈ S, g' s = g' t → g s = g t := by
  have hf : (insert (g 0) (g '' S)).Finite := h.insert _
  have := hf.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(insert (g 0) (g '' S))
  refine ⟨N, fun t => if ht : t ∈ S then e ⟨g t, Or.inr ⟨t, ht, rfl⟩⟩ else e ⟨g 0, Or.inl rfl⟩, fun s hs t ht hh => ?_⟩
  simp only [dite_eq_left hs, dite_eq_left ht] at hh
  exact congrArg Subtype.val (e.injective hh)

/-- Every class may be divided once more. -/
theorem refine_classes {A : Type} {R : A → A → Prop} {ω : ℕ → A} {M : ℕ} (c : ℕ → Fin M)
    (h : ∀ i, ∃ (N : ℕ) (g : ℕ → Fin N), ∀ s t, c s = i → c t = i → g s = g t → R (ω s) (ω t)) : P1552.Classes R ω := by
  choose N g hg using h
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i : Fin M, Fin (N i))
  refine ⟨K, fun t => e ⟨c t, g (c t) t⟩, fun s t hst => ?_⟩
  have h1 := e.injective hst
  have h2 : c s = c t := congrArg Sigma.fst h1
  have h3 : HEq (g (c s) s) (g (c t) t) := (Sigma.mk.inj h1).2
  refine hg (c t) s t h2 rfl ?_
  have : ∀ i, c s = i → HEq (g (c s) s) (g i t) → g i s = g i t := by rintro _ rfl hh; exact eq_of_heq hh
  exact this _ h2 h3

/-! ### Crossing -/

variable {d : DepthReader} {w : ComparisonSample} {s n : ℕ}

theorem region_preimage (H : SlotOK ∅ d w s n) : pt ⁻¹' callerRegion w s n = points (slotCaller d w.1 s n).node.domain := by
  obtain ⟨⟨R, hR, hu⟩, -, -⟩ := H.valid
  rw [show callerRegion w s n = R from P223.embed_image hu, hR]

/-- A point of a route in O shows the rim or the layer of its caller in O. -/
theorem route_crosses (H : SlotAll d w s n) (hf : frontier (points (slotCaller d w.1 s n).node.domain) ⊆ (hl (slotCaller d w.1 s n)).trace) (O : Window) (j : ℕ) {z : Sph}
    (hz : z ∈ (fanPortion d w s n (targetPoint w s n j)).trace) (hO : z ∈ onSphere O) :
    ((frontier (points (slotCaller d w.1 s n).node.domain) ∪ stageTrace (slotCaller d w.1 s n) 0 ∪ stageTrace (slotCaller d w.1 s n) 1) ∩ points O).Nonempty ∧
      (points (slotCaller d w.1 s n).node.domain ∩ points O).Nonempty := by
  have ht := slot_test H.ok j
  rw [← slot_path H.ok ht] at hz
  rcases (slot_ok H.ok).inside _ ht z hz with h | h
  · obtain ⟨g, hg, hgz⟩ := (slot_ok H.ok).onE _ ht z hz h
    have hl : z ∈ (slotFan ∅ d w s n).lay ∩ onSphere O := ⟨⟨g, hg, hgz⟩, hO⟩
    rw [H.lay O] at hl
    obtain ⟨u, ⟨h1, h2, h3⟩, -⟩ := hl
    exact ⟨⟨u, Or.inl (Or.inr (by rw [stage_zero hf]; exact h1)), h3⟩, ⟨u, h2, h3⟩⟩
  · obtain ⟨u, hu, rfl⟩ := hO
    rw [slot_region] at h
    have he : Topology.IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
    have h1 : u ∈ frontier (points (slotCaller d w.1 s n).node.domain) := by
      rw [← region_preimage H.ok, ← he.isOpenMap.preimage_frontier_eq_frontier_preimage he.continuous]; exact h
    refine ⟨⟨u, Or.inl (Or.inl h1), hu⟩, ?_⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure h1) _ O.isOpen hu
    exact ⟨y, hy2, hy1⟩

theorem route_finish (H : SlotOK ∅ d w s n) (j : ℕ) : (fanPortion d w s n (targetPoint w s n j)).finish = targetPoint w s n j := by
  rw [← slot_path H (slot_test H j)]; exact (slot_ok H).finish _ (slot_test H j)

end CriticalFK.P2077
#print axioms CriticalFK.P2077.refine_classes
#print axioms CriticalFK.P2077.route_crosses
