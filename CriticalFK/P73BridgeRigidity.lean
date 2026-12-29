import CriticalFK.P73CapRigidity
import CriticalFK.P182Glue

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {p q p' q' : ℕ} (D : Disk p) (E : Disk q) (D' : Disk p') (E' : Disk q')

theorem cap_invariant {k : ℕ} (C : Disk k) {β : Type} (v : CapDart C → β)
    (hv : ∀ x, v (capRotation C x) = v x) (hf : ∀ x, v (capFlip C x) = v x)
    (x y : CapDart C) : v x = v y := by
  let u : Quot (rotationRelation (capRotation C) (capFlip C)) → β :=
    Quot.lift v (by rintro a b (rfl | rfl); exact (hv a).symm; exact (hf a).symm)
  exact congrArg u (cap_connected C x y)

theorem bridge_iso_components (e : BridgeDart D E ≃ BridgeDart D' E')
    (h : P84.Iso (bridgeJoinFlip D E) (bridgeJoinFace D E) (bridgeJoinCrossed D E)
      (bridgeJoinFlip D' E') (bridgeJoinFace D' E') (bridgeJoinCrossed D' E') e)
    (hr : e (.inr (.inr ())) = .inr (.inr ())) :
    Nonempty (CapEncoding D (capRotation D') (capFlip D') (capCrossed D') (.inr ())) ∧
    Nonempty (CapEncoding E (capRotation E') (capFlip E') (capCrossed E') (.inr ())) := by
  have hL : e (.inl (.inr ())) = .inl (.inr ()) := by
    have hh := h.flip (.inr (.inr ()))
    rwa [bridgeJoinFlip_right_new, hr, bridgeJoinFlip_right_new] at hh
  have hv : Function.Semiconj e (bridgeJoinRotation D E) (bridgeJoinRotation D' E') := by
    intro x
    rw [← bridgeJoin_vrot, ← bridgeJoin_vrot]
    exact P84.rot_conj e h.flip h.face x
  have hf : Function.Semiconj e (sumCongr (capFlip D) (capFlip E))
      (sumCongr (capFlip D') (capFlip E')) := by
    intro x
    letI : DecidableEq (BridgeDart D E) := Classical.decEq _
    letI : DecidableEq (BridgeDart D' E') := Classical.decEq _
    have hh := h.flip (swap (.inl (.inr ())) (.inr (.inr ())) x)
    simp only [bridgeJoinFlip, Perm.mul_apply, swap_apply_self] at hh
    rw [e.injective.map_swap, hL, hr, swap_apply_self] at hh
    exact hh
  let side : BridgeDart D' E' → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hvs : ∀ x, side (e (bridgeJoinRotation D E x)) = side (e x) := by
    intro x
    rw [hv]
    cases e x <;> rfl
  have hfs : ∀ x, side (e (sumCongr (capFlip D) (capFlip E) x)) = side (e x) := by
    intro x
    rw [hf]
    cases e x <;> rfl
  have hl : ∀ x, ∃ y, e (.inl x) = .inl y := by
    intro x
    have hh := cap_invariant D (fun z => side (e (.inl z)))
      (fun z => hvs (.inl z)) (fun z => hfs (.inl z)) x (.inr ())
    rw [hL] at hh
    rcases he : e (.inl x) with y | y
    · exact ⟨y, rfl⟩
    · rw [he] at hh
      cases hh
  have hr' : ∀ x, ∃ y, e (.inr x) = .inr y := by
    intro x
    have hh := cap_invariant E (fun z => side (e (.inr z)))
      (fun z => hvs (.inr z)) (fun z => hfs (.inr z)) x (.inr ())
    rw [hr] at hh
    rcases he : e (.inr x) with y | y
    · rw [he] at hh
      cases hh
    · exact ⟨y, rfl⟩
  obtain ⟨u, v, hu, hw⟩ := P182.Raw.split_sum e hl hr'
  refine ⟨⟨⟨u, ?_, ?_, ?_, ?_⟩⟩, ⟨⟨v, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro x
    have hh := hv (.inl x)
    change e (.inl (capRotation D x)) = sumCongr (capRotation D') (capRotation E') (e (.inl x)) at hh
    rw [hu, hu] at hh
    exact Sum.inl.inj hh
  · intro x
    have hh := hf (.inl x)
    change e (.inl (capFlip D x)) = sumCongr (capFlip D') (capFlip E') (e (.inl x)) at hh
    rw [hu, hu] at hh
    exact Sum.inl.inj hh
  · intro x
    have hh := h.cross (.inl x)
    rw [hu, bridgeJoinCrossed_left, bridgeJoinCrossed_left] at hh
    exact hh
  · exact Sum.inl.inj ((hu _).symm.trans hL)
  · intro x
    have hh := hv (.inr x)
    change e (.inr (capRotation E x)) = sumCongr (capRotation D') (capRotation E') (e (.inr x)) at hh
    rw [hw, hw] at hh
    exact Sum.inr.inj hh
  · intro x
    have hh := hf (.inr x)
    change e (.inr (capFlip E x)) = sumCongr (capFlip D') (capFlip E') (e (.inr x)) at hh
    rw [hw, hw] at hh
    exact Sum.inr.inj hh
  · intro x
    have hh := h.cross (.inr x)
    rw [hw, bridgeJoinCrossed_right, bridgeJoinCrossed_right] at hh
    exact hh
  · exact Sum.inr.inj ((hw _).symm.trans hr)

theorem bridge_iso_unique (e : BridgeDart D E ≃ BridgeDart D' E')
    (h : P84.Iso (bridgeJoinFlip D E) (bridgeJoinFace D E) (bridgeJoinCrossed D E)
      (bridgeJoinFlip D' E') (bridgeJoinFace D' E') (bridgeJoinCrossed D' E') e)
    (hr : e (.inr (.inr ())) = .inr (.inr ())) :
    (⟨p, D⟩ : Σ k, Disk k) = ⟨p', D'⟩ ∧ (⟨q, E⟩ : Σ k, Disk k) = ⟨q', E'⟩ := by
  obtain ⟨⟨u⟩, ⟨v⟩⟩ := bridge_iso_components D E D' E' e h hr
  have hp := capEncoding_perimeter u
  have hq := capEncoding_perimeter v
  subst p'
  subst q'
  exact ⟨congrArg (Sigma.mk p) (capEncoding_eq u), congrArg (Sigma.mk q) (capEncoding_eq v)⟩

#print axioms bridge_iso_unique
end CriticalFK.P73
