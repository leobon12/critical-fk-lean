import CriticalFK.P613LoopMatching

/-! P613: transporting the ring loops through the two inside charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

theorem atInfinity_image_pt (f : ℂ → ℂ) (A : Set ℂ) :
    atInfinity f '' (pt '' A) = pt '' (f '' A) := by
  rw [image_image, image_image]
  rfl

theorem matching_push {Γ Γ' Δ Δ' : LoopCollection} {U K U' K' V V' : Set ℂ}
    {p p' : ℂ} {a a' f : ℂ → ℂ}
    (ha : RingChart 0 U K p a) (ha' : RingChart 0 U' K' p' a')
    (hl : LoopsThrough a (ring 0) (pt '' U) Γ Δ)
    (hl' : LoopsThrough a' (ring 0) (pt '' U') Γ' Δ')
    (hV : V ⊆ ring 0) (hV' : V' ⊆ ring 0)
    (hm : LoopMatching Δ Δ' (pt '' V) (pt '' V') (atInfinity f)) :
    LoopMatching Γ Γ' (pt '' (a '' V)) (pt '' (a' '' V')) (atInfinity (pushMap a a' f)) := by
  have hma : MapsTo (atInfinity a) (pt '' ring 0) (pt '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨a z, ha.image ▸ mem_image_of_mem a hz, rfl⟩
  have hma' : MapsTo (atInfinity a') (pt '' ring 0) (pt '' U') := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨a' z, ha'.image ▸ mem_image_of_mem a' hz, rfl⟩
  have hleft := matching_restrict_chart hl
    (P612.atInfinity_injOn (ha.inj.mono subset_union_left)) hma (image_mono hV)
  have hright := matching_restrict_chart hl'
    (P612.atInfinity_injOn (ha'.inj.mono subset_union_left)) hma' (image_mono hV')
  have hleft' := matching_inverse (G := atInfinity (Function.invFunOn a (ring 0 ∪ S04.boundaryCircle)))
    hleft (by
      rintro _ ⟨z, hz, rfl⟩
      exact congrArg pt (ha.inj.leftInvOn_invFunOn (Or.inl (hV hz))))
  rw [atInfinity_image_pt] at hleft' hright
  have hc := matching_comp (matching_comp hleft' hm) hright
  apply matching_congr hc
  rintro _ ⟨z, hz, rfl⟩
  rfl

theorem matching_edgeChange {Γ Γ' Δ : LoopCollection} {r : ℝ} {U K U' : Set ℂ}
    {p : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart r U K p a)
    (hl : LoopsThrough a (ring r) (pt '' U) Γ Δ)
    (hl' : LoopsThrough b (ring r) (pt '' U') Γ' Δ) :
    LoopMatching Γ Γ' (pt '' U) (pt '' U') (atInfinity (edgeChange r a b)) := by
  apply matching_common hl hl'
  rintro _ ⟨z, hz, rfl⟩
  exact congrArg pt (edgeChange_apply ha.inj (Or.inl hz))

theorem matching_annularChange {Γ Γ' Δ : LoopCollection} {r : ℝ} {U K U' : Set ℂ}
    {p : ℂ} {a b : ℂ → ℂ}
    (ha : P615.FullChart r U K p a) (hi : InjOn a (P615.cring r))
    (hl : LoopsThrough a (ring r) (pt '' U) Γ Δ)
    (hl' : LoopsThrough b (ring r) (pt '' U') Γ' Δ) :
    LoopMatching Γ Γ' (pt '' U) (pt '' U') (atInfinity (annularChange r a b)) := by
  apply matching_common hl hl'
  rintro _ ⟨z, hz, rfl⟩
  exact congrArg pt (annularChange_apply hi ⟨hz.1.le, hz.2.le⟩)

#print axioms matching_push
end CriticalFK.P613
