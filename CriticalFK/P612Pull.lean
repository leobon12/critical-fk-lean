import CriticalFK.P612DiskHol
import CriticalFK.P613LoopMatching
import CriticalFK.P38CollectionAction

/-! P612: the chosen disk pullback has the advertised loop correspondence. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P612
open S49 ST3

theorem pull_spec {w : ℂ} {Γ : LoopCollection} (hw : w ∈ H)
    (hs : Γ.IsSimpleDisjoint) (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half) :
    LoopsBy (rootChart w hw) disc univ Γ (pull w Γ) := by
  let Δ := mapCollection (diskChart w hw) Γ
  obtain ⟨e, he⟩ := mapCollection_spec (diskChart w hw) Γ
  have hΔ : LoopsBy (rootChart w hw) disc univ Γ Δ := by
    let e₁ : Occurrence Γ ≃ {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ univ} :=
      ⟨fun i => ⟨i, subset_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    refine ⟨e.symm.trans e₁, fun i => ?_⟩
    have hi : occurrenceLoop i = (occurrenceLoop (e.symm i)).map (diskChart w hw) := by
      simpa using he (e.symm i)
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]
      exact P38.loop_map_simple _ (hs.1 _)
    · rw [hi, P38.loop_map_trace, ← diskChart_half hw]
      exact image_mono (hh _)
    · change (occurrenceLoop (e.symm i)).trace = _
      rw [hi, P38.loop_map_trace]
      exact ((diskChart w hw).symm_image_image _).symm
  have heq : EqOn (rootChart w hw) (atInfinity (rootH w)) disc := by
    rintro _ ⟨z, hz, rfl⟩
    exact rootChart_pt hw (by simpa [IGBlueprint.D] using hz)
  have hE : ∃ Δ, LoopsThrough (rootH w) IGBlueprint.D univ Γ Δ :=
    ⟨Δ, loopsBy_congr heq hΔ⟩
  have hp : LoopsThrough (rootH w) IGBlueprint.D univ Γ (pull w Γ) := Classical.epsilon_spec hE
  exact loopsBy_congr heq.symm hp

theorem rootChart_open_image {w : ℂ} {K : Set ℂ} {L : Loop}
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) :
    rootChart w (hs (interior_subset hw)) '' (pt '' outside pWin L) = half \ pt '' K := by
  let F := rootChart w (hs (interior_subset hw))
  have hpre : F ⁻¹' (half \ pt '' K) = pt '' outside pWin L := by
    rw [preimage_sdiff, rootChart_hole hc hs hw hL hsub h0 hfr]
    have he : F ⁻¹' half = disc := by ext z; exact rootChart_mem_half _ z
    rw [he, Set.sdiff_compl, outside_sphere hL hsub h0]
  rw [← hpre]
  exact F.surjective.image_preimage _

theorem matching_half {x y : Decor} {K K' : Set ℂ} {ξ ξ' : ℂ} {φ : ℂ → ℂ}
    (M : DMatch x y K K' ξ ξ' φ) (Hh : FineLengths x.1) (Hk : FineLengths y.1)
    (hc : IsCompact K) (hs : K ⊆ H)
    (hx : ∀ i : Occurrence x.2, (occurrenceLoop i).trace ⊆ half)
    (hy : ∀ i : Occurrence y.2, (occurrenceLoop i).trace ⊆ half) :
    P613.LoopMatching x.2 y.2 (half \ pt '' K) (half \ pt '' K') (atInfinity φ) := by
  have hi {Γ : LoopCollection} {K : Set ℂ}
      (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half) (i : Occurrence Γ) :
      flat (occurrenceLoop i).trace ⊆ S41.closedH \ K ↔ (occurrenceLoop i).trace ⊆ half \ pt '' K := by
    rw [flat_outside_iff]
    exact ⟨fun h z hz => ⟨hΓ i hz, (h hz).2⟩,
      fun h z hz => ⟨subset_closure (h hz).1, (h hz).2⟩⟩
  obtain ⟨e, he⟩ := M.loops
  let e₁ := Equiv.subtypeEquivRight (hi (K := K) hx)
  let e₂ := Equiv.subtypeEquivRight (hi (K := K') hy)
  refine ⟨e₁.symm.trans (e.trans e₂), fun i => ?_⟩
  exact cap_loop_trace M Hh Hk hc hs (e₁.symm i).2 (he (e₁.symm i))

theorem loopsBy_transport {Γ Γ' Δ : LoopCollection} {A U V : Set Sph} {a F : SphereMap}
    (h : LoopsBy a A U Γ Δ) (hm : P613.LoopMatching Γ Γ' U V F) :
    LoopsBy (F ∘ a) A V Γ' Δ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := hm
  refine ⟨e.trans d, fun i => ⟨(he i).1, (he i).2.1, ?_⟩⟩
  change (occurrenceLoop (d (e i)).1).trace = _
  rw [hd, (he i).2.2, image_comp]

end CriticalFK.P612
