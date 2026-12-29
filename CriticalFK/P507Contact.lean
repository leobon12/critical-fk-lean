import CriticalFK.I01StatementsSegments

/-! Real contact follows from connected real portions and avoidance of the
physical disk by the remaining boundary. Cap endpoint labels are unnecessary
for this argument. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P507

theorem connected_inside {X : Type*} [TopologicalSpace X] {R U : Set X}
    (hR : IsPreconnected R) (hU : IsOpen U)
    (hi : (R ∩ U).Nonempty) (hd : Disjoint R (frontier U)) : R ⊆ U := by
  apply hR.subset_of_closure_inter_subset hU hi
  rintro z ⟨hz, hr⟩
  by_contra hn
  exact Set.disjoint_left.mp hd hr (hU.frontier_eq.symm ▸ ⟨hz, hn⟩)

/-- Two connected real boundary portions must meet if each has a point
inside the other's side, and one connected physical trajectory reaches the
sides from their common exterior. This also covers pinched disk boundaries. -/
theorem real_contact {X : Type*} [TopologicalSpace X]
    (γ : C(ℝ,X)) (P R₁ R₂ U₁ U₂ : Set X)
    (hγ : range γ ⊆ P) (hR₁ : IsPreconnected R₁) (hR₂ : IsPreconnected R₂)
    (hp₁ : R₁ ⊆ P) (hp₂ : R₂ ⊆ P)
    (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hb₁ : frontier U₁ ∩ P ⊆ R₁) (hb₂ : frontier U₂ ∩ P ⊆ R₂)
    (hs₁ : γ 0 ∉ closure U₁) (hs₂ : γ 0 ∉ closure U₂)
    (hi₁ : (R₁ ∩ U₂).Nonempty) (hi₂ : (R₂ ∩ U₁).Nonempty)
    (hv : (range γ ∩ (U₁ ∪ U₂)).Nonempty) : (R₁ ∩ R₂).Nonempty := by
  by_contra hn
  have hd : Disjoint R₁ R₂ := Set.disjoint_iff_inter_eq_empty.mpr
    (Set.not_nonempty_iff_eq_empty.mp hn)
  have ha : R₁ ⊆ U₂ := connected_inside hR₁ ho₂ hi₁ (by
    apply Set.disjoint_left.mpr
    intro z hz hf
    exact Set.disjoint_left.mp hd hz (hb₂ ⟨hf, hp₁ hz⟩))
  have hb : R₂ ⊆ U₁ := connected_inside hR₂ ho₁ hi₂ (by
    apply Set.disjoint_left.mpr
    intro z hz hf
    exact Set.disjoint_left.mp hd (hb₁ ⟨hf, hp₂ hz⟩) hz)
  have hc : range γ ⊆ U₁ ∪ U₂ := by
    apply (isPreconnected_range γ.continuous).subset_of_closure_inter_subset
      (ho₁.union ho₂) hv
    rintro z ⟨hz, hr⟩
    rw [closure_union] at hz
    rcases hz with hz | hz
    · by_cases hu : z ∈ U₁
      · exact Or.inl hu
      · exact Or.inr (ha (hb₁ ⟨ho₁.frontier_eq.symm ▸ ⟨hz, hu⟩, hγ hr⟩))
    · by_cases hu : z ∈ U₂
      · exact Or.inr hu
      · exact Or.inl (hb (hb₂ ⟨ho₂.frontier_eq.symm ▸ ⟨hz, hu⟩, hγ hr⟩))
  rcases hc (mem_range_self 0) with h | h
  · exact hs₁ (subset_closure h)
  · exact hs₂ (subset_closure h)

theorem frontier_physical {X V : Type} [TopologicalSpace X]
    {g : S19.SegmentGeometry X V} {w : S19.SeparatorData X V}
    (h : S19.ValidSeparator g w) : frontier w.side ∩ g.physical ⊆ w.realTrace := by
  rcases h with ⟨_, _, _, _, _, _, _, hr, hc, _, _, _, hf⟩
  rintro z ⟨hz, hp⟩
  rw [hf, hr] at hz
  rcases hz with hz | hz
  · exact hz
  · by_contra hn
    have : z ∈ (w.capTrace \ w.realTrace) ∩ g.physical := ⟨⟨hz, hn⟩, hp⟩
    rw [hc] at this
    exact this

theorem witness_endpoints {g : S19.SegmentGeometry ST1.Sphere ℕ}
    {e c scale T k N t j l r}
    (h : S19.GoodWitness g e c scale T k N t j)
    (hi : S19.ComponentInterval g j t l r) :
    l < t ∧ t < r ∧ g.trajectory l ∈ (g.candidates j).realTrace ∧
      g.trajectory r ∈ (g.candidates j).realTrace := by
  obtain ⟨a,b,ha,hat,htb,hb,he,_,_,_,_,hal,hbr⟩ := h.2.2.2.2
  have heq : Ioo a b = Ioo l r := he.symm.trans hi
  have ht : t ∈ Ioo l r := heq ▸ ⟨hat,htb⟩
  have h₁ := (Ioo_subset_Ioo_iff (hat.trans htb)).mp heq.subset
  have h₂ := (Ioo_subset_Ioo_iff (ht.1.trans ht.2)).mp heq.superset
  have hl : a = l := le_antisymm h₂.1 h₁.1
  have hr : b = r := le_antisymm h₁.2 h₂.2
  subst a; subst b
  exact ⟨hat,htb,hal,hbr⟩

/-- The contact argument uses real traces only. It applies equally to a
pinched physical disk and to an ordinary closed disk. -/
theorem witness_real_contact {g : S19.SegmentGeometry ST1.Sphere ℕ}
    {e c scale T k N t₁ t₂ j₁ j₂ l₁ r₁ l₂ r₂}
    (hγ : range g.trajectory ⊆ g.physical)
    (hc₁ : IsPreconnected (g.candidates j₁).realTrace)
    (hc₂ : IsPreconnected (g.candidates j₂).realTrace)
    (h₁ : S19.GoodWitness g e c scale T k N t₁ j₁)
    (h₂ : S19.GoodWitness g e c scale T k N t₂ j₂)
    (hi₁ : S19.ComponentInterval g j₁ t₁ l₁ r₁)
    (hi₂ : S19.ComponentInterval g j₂ t₂ l₂ r₂)
    (hl : l₁ < l₂) (hm : l₂ < r₁) (hr : r₁ < r₂) :
    ((g.candidates j₁).realTrace ∩ (g.candidates j₂).realTrace).Nonempty := by
  have he₁ := witness_endpoints h₁ hi₁
  have he₂ := witness_endpoints h₂ hi₂
  have hs₁ : g.trajectory l₂ ∈ (g.candidates j₁).side := by
    have : l₂ ∈ connectedComponentIn {u | u ∈ Icc 0 g.lifetime ∧
      g.trajectory u ∈ (g.candidates j₁).side} t₁ := hi₁.symm ▸ ⟨hl,hm⟩
    exact (connectedComponentIn_subset _ _ this).2
  have hs₂ : g.trajectory r₁ ∈ (g.candidates j₂).side := by
    have : r₁ ∈ connectedComponentIn {u | u ∈ Icc 0 g.lifetime ∧
      g.trajectory u ∈ (g.candidates j₂).side} t₂ := hi₂.symm ▸ ⟨hm,hr⟩
    exact (connectedComponentIn_subset _ _ this).2
  apply real_contact g.trajectory g.physical _ _ _ _ hγ hc₁ hc₂
      h₁.1.2.2.2.2.1 h₂.1.2.2.2.2.1
      h₁.1.2.2.2.2.2.2.2.2.2.2.1 h₂.1.2.2.2.2.2.2.2.2.2.2.1
      (frontier_physical h₁.1) (frontier_physical h₂.1) h₁.2.2.1 h₂.2.2.1
  · exact ⟨g.trajectory r₁, he₁.2.2.2, hs₂⟩
  · exact ⟨g.trajectory l₂, he₂.2.2.1, hs₁⟩
  · exact ⟨g.trajectory l₂, mem_range_self _, Or.inl hs₁⟩

end CriticalFK.P507
