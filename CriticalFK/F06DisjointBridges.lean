import CriticalFK.F06ArcBridges

/-! # Simultaneous disjoint edge lifts between vertex disks -/

namespace CriticalFK.F06

open Set MoT.Top.Moore

/-- Edge paths can be trimmed independently. If different tubes overlap only in vertex
interiors, the resulting closed edge arcs are pairwise disjoint, including their endpoints.
This is the disjointness assertion needed before inserting the stars in the vertex disks. -/
theorem disjoint_arc_bridges {X V E : Type*} [TopologicalSpace X] [T2Space X]
    (D : V → Set X) (W : E → Set X) (s t : E → V) (p : V → X)
    (hD : ∀ v, IsClosed (D v)) (hp : ∀ v, p v ∈ D v)
    (hd : Pairwise (fun v w => Disjoint (D v) (D w))) (hne : ∀ e, s e ≠ t e)
    (hj : ∀ e, JoinedIn (W e) (p (s e)) (p (t e)))
    (havoid : ∀ e v, v ≠ s e → v ≠ t e → Disjoint (W e) (D v))
    (hoverlap : ∀ e f, e ≠ f → W e ∩ W f ⊆ ⋃ v, interior (D v)) :
    ∃ (A : E → Set X) (a b : E → X),
      (∀ e, IsArc (A e) (a e) (b e) ∧ A e ⊆ W e ∧
        A e ∩ D (s e) = {a e} ∧ A e ∩ D (t e) = {b e} ∧
        a e ∈ frontier (D (s e)) ∧ b e ∈ frontier (D (t e))) ∧
      (∀ e v, Disjoint (A e) (interior (D v))) ∧
      Pairwise (fun e f => Disjoint (A e) (A f)) := by
  classical
  have hex : ∀ e, ∃ A a b, IsArc A a b ∧ A ⊆ W e ∧
      A ∩ D (s e) = {a} ∧ A ∩ D (t e) = {b} ∧
      a ∈ frontier (D (s e)) ∧ b ∈ frontier (D (t e)) ∧
      A ⊆ (interior (D (s e)) ∪ interior (D (t e)))ᶜ := fun e =>
    arc_bridge (hD (s e)) (hD (t e)) (hd (hne e)) (hp (s e)) (hp (t e)) (hj e)
  choose A a b hA hAW hAs hAt has hbt hAi using hex
  have hdis : ∀ e v, Disjoint (A e) (interior (D v)) := by
    intro e v
    apply disjoint_left.2
    intro x hx hxv
    by_cases hs : v = s e
    · exact hAi e hx (Or.inl (hs ▸ hxv))
    by_cases ht : v = t e
    · exact hAi e hx (Or.inr (ht ▸ hxv))
    exact disjoint_left.1 (havoid e v hs ht) (hAW e hx) (interior_subset hxv)
  refine ⟨A, a, b, fun e => ⟨hA e, hAW e, hAs e, hAt e, has e, hbt e⟩, hdis, ?_⟩
  intro e f hef
  apply disjoint_left.2
  intro x hxe hxf
  obtain ⟨v, hxv⟩ := mem_iUnion.1 (hoverlap e f hef ⟨hAW e hxe, hAW f hxf⟩)
  exact disjoint_left.1 (hdis e v) hxe hxv

end CriticalFK.F06
