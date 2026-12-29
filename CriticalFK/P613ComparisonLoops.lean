import CriticalFK.P613LoopGlue
import CriticalFK.P613LoopPush

/-! P613: the pasted comparison transports every loop outside the inner hole. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

theorem pt_flat_eq {A : Set Sph} (hp : pole ∉ A) : pt '' flat A = A := by
  apply Subset.antisymm (image_preimage_subset _ _)
  intro z hz
  cases z using OnePoint.rec with
  | infty => exact (hp hz).elim
  | coe z => exact ⟨z, hz, rfl⟩

theorem comparison_loops {W : Window} {Γ Γ' Δ Δ' : LoopCollection}
    {L L' N N' : Loop} {p p' : ℂ} {a a' f g T : ℂ → ℂ} {V V' J J' : Set ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a)
    (ha' : RingChart 0 (inside L') (flat L'.trace) p' a')
    (hl : LoopsThrough a (ring 0) (pt '' inside L) Γ Δ)
    (hl' : LoopsThrough a' (ring 0) (pt '' inside L') Γ' Δ')
    (hV : V ⊆ ring 0) (hV' : V' ⊆ ring 0)
    (S : SplitDomain (outside W N) J (outside W L) (flat L.trace) (a '' V) (flat N.trace))
    (S' : SplitDomain (outside W N') J' (outside W L') (flat L'.trace) (a' '' V') (flat N'.trace))
    (hJ : J = flat (loopInterior L)) (hJ' : J' = flat (loopInterior L'))
    (hm : LoopMatching Δ Δ' (pt '' V) (pt '' V') (atInfinity f))
    (hmg : LoopMatching Γ Γ' (pt '' outside W L) (pt '' outside W L') (atInfinity g))
    (hT : BandMap (outside W N) (flat L.trace) (flat N.trace)
      (outside W N') (flat L'.trace) (flat N'.trace) T)
    (heA : EqOn T g (outside W L)) (heB : EqOn T (pushMap a a' f) (a '' V))
    (hs : Γ.IsSimpleDisjoint) (hs' : Γ'.IsSimpleDisjoint)
    (i₀ : Occurrence Γ) (j₀ : Occurrence Γ') (hi₀ : occurrenceLoop i₀ = L) (hj₀ : occurrenceLoop j₀ = L')
    (hpL : pole ∉ L.trace) (hpL' : pole ∉ L'.trace) :
    LoopMatching Γ Γ' (pt '' outside W N) (pt '' outside W N') (atInfinity T) := by
  have hmB := matching_congr (matching_push ha ha' hl hl' hV hV' hm)
    (P612.atInfinity_eqOn heB.symm)
  have hmA := matching_congr hmg (P612.atInfinity_eqOn heA.symm)
  apply matching_glue hs hs'
    (P612.atInfinity_injOn (hT.inj.mono (subset_union_left.trans subset_union_left)))
    (image_mono (fun z hz => (S.outer_mem (Or.inl hz)).1))
    (image_mono (fun z hz => (S.outer_mem (Or.inr hz)).1))
    (image_mono (fun z hz => (S.inner_mem hz).1))
    (image_mono (fun z hz => (S'.outer_mem (Or.inl hz)).1))
    (image_mono (fun z hz => (S'.outer_mem (Or.inr hz)).1))
    (image_mono (fun z hz => (S'.inner_mem hz).1)) hmA hmB i₀ j₀
  · rw [hi₀, pt_flat_eq hpL]
  · rw [hj₀, pt_flat_eq hpL']
  · rw [atInfinity_image_pt, hT.edge]
  · exact loops_split hs i₀ hi₀ S hJ
  · exact loops_split hs' j₀ hj₀ S' hJ'

#print axioms comparison_loops
end CriticalFK.P613
