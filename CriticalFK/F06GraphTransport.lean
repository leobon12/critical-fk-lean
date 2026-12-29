import CriticalFK.F06NetworkMatching

/-! # Transporting cycles and their common arcs through a finite graph matching -/

namespace CriticalFK.F06

open Set Function MoT.Top.Moore MoT.Pf.S01_M4

theorem match_embedded_networks {X Y V E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [Finite E] [Nonempty Y]
    (p : V → X) (q : V → Y) (s t : E → V) (A : E → Set X) (B : E → Set Y)
    (hA : ∀ e, IsArc (A e) (p (s e)) (p (t e)))
    (hB : ∀ e, IsArc (B e) (q (s e)) (q (t e)))
    (hAv : ∀ e v, p v ∈ A e ↔ v = s e ∨ v = t e)
    (hBv : ∀ e v, q v ∈ B e ↔ v = s e ∨ v = t e)
    (hAA : ∀ e f, e ≠ f → A e ∩ A f ⊆ range p)
    (hBB : ∀ e f, e ≠ f → B e ∩ B f ⊆ range q) :
    ∃ g : X → Y, ContinuousOn g (⋃ e, A e) ∧ InjOn g (⋃ e, A e) ∧
      (∀ e, g '' A e = B e) ∧ (∀ e v, p v ∈ A e → g (p v) = q v) := by
  classical
  choose f hc hb h0 h1 using fun e => match_arcs (hA e) (hB e)
  have hfix : ∀ e v, p v ∈ A e → f e (p v) = q v := by
    intro e v hv
    rcases (hAv e v).1 hv with rfl | rfl
    · exact h0 e
    · exact h1 e
  obtain ⟨g, hgc, hgi, hg⟩ := match_finite_networks A B p q f
    (fun e => isClosed_of_isArc (hA e)) hc hb hAA hBB hfix
    (fun e v hv => (hAv e v).2 ((hBv e v).1 hv))
  exact ⟨g, hgc, hgi, fun e => (hg e).2,
    fun e v hv => ((hg e).1 hv).trans (hfix e v hv)⟩

theorem isSCC_image_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Γ J : Set X} (hJ : IsSCC J) (hJΓ : J ⊆ Γ) {f : X → Y}
    (hc : ContinuousOn f Γ) (hi : InjOn f Γ) : IsSCC (f '' J) := by
  obtain ⟨γ, hγ, hiγ, hγJ⟩ := hJ
  have hmem : ∀ t, γ t ∈ Γ := fun t => hJΓ (hγJ ▸ mem_range_self t)
  refine ⟨f ∘ γ, hc.comp_continuous hγ hmem,
    fun x y he => hiγ (hi (hmem x) (hmem y) he), ?_⟩
  rw [range_comp, hγJ]

theorem isArc_image_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Γ A : Set X} {a b : X} (hA : IsArc A a b) (hAΓ : A ⊆ Γ) {f : X → Y}
    (hc : ContinuousOn f Γ) (hi : InjOn f Γ) : IsArc (f '' A) (f a) (f b) := by
  obtain ⟨γ, hγ, hiγ, h0, h1, hγA⟩ := hA
  have hmem : ∀ t, γ t ∈ Γ := fun t => hAΓ (hγA ▸ mem_range_self t)
  refine ⟨f ∘ γ, hc.comp_continuous hγ hmem,
    fun x y he => hiγ (hi (hmem x) (hmem y) he), congrArg f h0, congrArg f h1, ?_⟩
  rw [range_comp, hγA]

theorem image_inter_of_injOn {X Y : Type*} {f : X → Y} {Γ A B : Set X}
    (hi : InjOn f Γ) (hA : A ⊆ Γ) (hB : B ⊆ Γ) : f '' (A ∩ B) = f '' A ∩ f '' B := by
  apply Subset.antisymm (image_inter_subset _ _ _)
  rintro y ⟨⟨a, ha, rfl⟩, b, hb, he⟩
  have hba := hi (hB hb) (hA ha) he
  exact ⟨a, ⟨ha, hba ▸ hb⟩, rfl⟩

end CriticalFK.F06
