import CriticalFK.P1315Conf
import CriticalFK.P1315Capacity

/-! P1315: the extremal length of the curves accepted in one drawing, read on another flag surface with the
same retained flags. -/
noncomputable section
open Set Topology Filter MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1315
open ST1 P266

variable {n m : ℕ+} {σ : Rotation n} {σ' : Rotation m}
  {J : Type} [Finite J] [TopologicalSpace J] [DiscreteTopology J] {τ : J → ST1.Flag n} {τ' : J → ST1.Flag m}

theorem curveRead_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {γ : S15.Curve X}
    {η : S15.Curve Y} {f : X → Y} (h : ∀ s, η s = f (γ s)) (s : ℝ) :
    S12.curveRead η s = f (S12.curveRead γ s) := by
  unfold S12.curveRead; split_ifs <;> exact h _

/-- The places of the flags of a family in a homeomorphic image. -/
def places (τ : J → ST1.Flag n) (h : FlagSphere σ ≃ₜ ST1.Sphere) : C(J × ST1.Triangle, ST1.Sphere) :=
  ⟨fun d => h (flagInclusion σ (τ d.1) d.2), h.continuous.comp
    (continuous_prod_of_discrete_left.2 fun j => P84.inclusion_continuous σ (τ j))⟩

theorem value_eq (hk : Keeps σ σ' τ τ') (hk' : Keeps σ' σ τ' τ)
    (u : FlagSphere σ ≃ₜ ST1.Sphere) (hu : IsConformalUniformization σ u)
    (u' : FlagSphere σ' ≃ₜ ST1.Sphere) (hu' : IsConformalUniformization σ' u')
    (h : FlagSphere σ ≃ₜ ST1.Sphere) (t : S12.BufferedTest ST1.Sphere) (ht : IsOpen t.confinement)
    (hcov : ∀ f : ST1.Flag n, (range (flagInclusion σ f) ∩ h ⁻¹' t.confinement).Nonempty → ∃ j, τ j = f) :
    S15.extremalLength S15.roundArea {γ : S15.Curve ST1.Sphere |
      t.Accepts fun s => h (u.symm (S12.curveRead γ s))} =
    S15.extremalLength S15.roundArea (Fam t (places τ' u') (u' '' region σ' τ') (places τ h)) := by
  set O : Set (FlagSphere σ) := h ⁻¹' t.confinement with hO'
  have hO : IsOpen O := ht.preimage h.continuous
  have hOr : O ⊆ region σ τ := fun y hy => by
    obtain ⟨f, p, rfl⟩ := exists_flag y
    obtain ⟨j, rfl⟩ := hcov f ⟨_, ⟨p, rfl⟩, hy⟩
    exact mem_iUnion.2 ⟨j, p, rfl⟩
  obtain ⟨c, hc⟩ := move_chart hk hk' u hu u' hu' hO hcov
  let g : ST1.Sphere → ST1.Sphere := fun y => u' (move σ' τ τ' (u.symm y))
  -- reading a set of points in the two surfaces
  have hread : ∀ (Y W : Set ST1.Sphere), (∀ y ∈ Y, u.symm y ∈ region σ τ) →
      (MapsTo (places τ h) (places τ' u' ⁻¹' (g '' Y)) W ↔ ∀ y ∈ Y, h (u.symm y) ∈ W) := by
    intro Y W hY
    constructor
    · intro hm y hy
      obtain ⟨j, p, hp⟩ := mem_iUnion.1 (hY y hy)
      have := hm (x := (j, p)) ⟨y, hy, by
        change u' (move σ' τ τ' (u.symm y)) = u' (flagInclusion σ' (τ' j) p)
        rw [← hp, move_apply hk]⟩
      change h (flagInclusion σ (τ j) p) ∈ W at this
      rwa [hp] at this
    · rintro hm ⟨j, p⟩ ⟨y, hy, he⟩
      have h1 : move σ' τ τ' (u.symm y) = flagInclusion σ' (τ' j) p := u'.injective he
      have h2 := congrArg (move σ τ' τ) h1
      rw [move_move hk hk' (hY y hy), move_apply hk'] at h2
      change h (flagInclusion σ (τ j) p) ∈ W
      rw [← h2]; exact hm y hy
  have hiff : ∀ γ η : S15.Curve ST1.Sphere, (∀ s, u.symm (γ s) ∈ region σ τ) → (∀ s, η s = g (γ s)) →
      (η ∈ Fam t (places τ' u') (u' '' region σ' τ') (places τ h) ↔
        t.Accepts fun s => h (u.symm (S12.curveRead γ s))) := by
    intro γ η hγ hη
    have hr := curveRead_comp hη
    have hγ' : ∀ s, u.symm (S12.curveRead γ s) ∈ region σ τ := fun s => by
      unfold S12.curveRead; split_ifs <;> exact hγ _
    have hrange : range η ⊆ u' '' region σ' τ' := by
      rintro _ ⟨s, rfl⟩; rw [hη]; exact ⟨_, move_mem hk (hγ s), rfl⟩
    have himg : ∀ T W, (MapsTo (places τ h) (places τ' u' ⁻¹' (S12.curveRead η '' T)) W ↔
        (fun s => h (u.symm (S12.curveRead γ s))) '' T ⊆ W) := by
      intro T W
      have e : S12.curveRead η '' T = g '' (S12.curveRead γ '' T) := by
        rw [← image_comp]; exact image_congr fun s _ => hr s
      rw [e, hread _ _ (by rintro _ ⟨s, -, rfl⟩; exact hγ' s), image_subset_iff, forall_mem_image]
      rfl
    have hpt : ∀ s W, (MapsTo (places τ h) (places τ' u' ⁻¹' {S12.curveRead η s}) W ↔
        h (u.symm (S12.curveRead γ s)) ∈ W) := by
      intro s W
      have := himg {s} W
      rwa [image_singleton, image_singleton, singleton_subset_iff] at this
    unfold Fam S12.BufferedTest.Accepts
    simp only [mem_ofPred_eq, himg, hpt, hrange, true_and]
  symm
  refine c.extremalLength_eq P30.exists_density_round P30.exists_density_round ?_ ?_
  · intro γ hγ
    have hin : ∀ s, u.symm (γ s) ∈ O := fun s => by
      obtain ⟨v, -, -, h2, -⟩ := hγ
      have := h2 ⟨s, s.2, rfl⟩
      change h (u.symm (S12.curveRead γ s)) ∈ t.confinement at this
      rwa [curveRead_of_mem γ s.2] at this
    have hgc : Continuous fun s => g (γ s) := u'.continuous.comp
      ((move_continuousOn hk).comp_continuous (u.symm.continuous.comp γ.continuous) fun s => hOr (hin s))
    refine ⟨⟨_, hgc⟩, (hiff γ _ (fun s => hOr (hin s)) fun _ => rfl).2 hγ, fun s _ _ => ⟨hin s, ?_⟩⟩
    exact (hc _ (hin s)).symm
  · intro η hη
    have hr : ∀ s, u'.symm (η s) ∈ region σ' τ' := fun s => by
      obtain ⟨y, hy, he⟩ := hη.1 ⟨s, rfl⟩
      rw [← he, Homeomorph.symm_apply_apply]; exact hy
    let γ : S15.Curve ST1.Sphere := ⟨fun s => u (move σ τ' τ (u'.symm (η s))), u.continuous.comp
      ((move_continuousOn hk').comp_continuous (u'.symm.continuous.comp η.continuous) hr)⟩
    have h1 : ∀ s, u.symm (γ s) = move σ τ' τ (u'.symm (η s)) := fun s => u.symm_apply_apply _
    have h2 : ∀ s, u.symm (γ s) ∈ region σ τ := fun s => by rw [h1]; exact move_mem hk' (hr s)
    have h3 : ∀ s, η s = g (γ s) := fun s => by
      change η s = u' (move σ' τ τ' (u.symm (γ s)))
      rw [h1, move_move hk' hk (hr s), Homeomorph.apply_symm_apply]
    have hγ := (hiff γ η h2 h3).1 hη
    have hin : ∀ s, u.symm (γ s) ∈ O := fun s => by
      obtain ⟨v, -, -, h2, -⟩ := hγ
      have := h2 ⟨s, s.2, rfl⟩
      change h (u.symm (S12.curveRead γ s)) ∈ t.confinement at this
      rwa [curveRead_of_mem γ s.2] at this
    exact ⟨γ, hγ, fun s _ _ => ⟨hin s, (h3 s).trans (hc _ (hin s)).symm⟩⟩

end CriticalFK.P1315
