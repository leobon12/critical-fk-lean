import CriticalFK.P73BridgeRigidity
import CriticalFK.P73PeelingSums

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {α : Type} {n p : ℕ} {m : ℕ+} {T : Decorated m}

theorem encIso {φ ν : Perm α} {P : α → Prop} {r : α} (e : P72.Enc T φ ν P r) :
    P84.Iso (edgeFlip m) (faceRotation T.1.val) (P84.dcr T) φ ν P e.e :=
  ⟨e.flip, e.face, e.crossed⟩

theorem enc_positive_unique (D E : PositiveDisk p) {φ ν : Perm α} {P : α → Prop} {r : α}
    (e : P72.Enc (representative D.2.val) φ ν P r)
    (f : P72.Enc (representative E.2.val) φ ν P r) : D = E := by
  refine P84.disk_ext D E (e.e.trans f.e.symm) ((encIso e).trans (encIso f).symm) ?_
  change f.e.symm (e.e (root D.1)) = root E.1
  exact f.e.symm_apply_eq.mpr (e.root.trans f.root.symm)

def IsBridgeDisk {p : ℕ} (D : PositiveDisk p) : Prop :=
  faceOf (representative D.2.val).1 (edgeFlip D.1 (root D.1)) =
    faceOf (representative D.2.val).1 (root D.1)

abbrev BridgeDisk (p : ℕ) := {D : PositiveDisk p // IsBridgeDisk D}

def BridgeRel {p : ℕ} (D : PositiveDisk p) (b : BridgeData p) : Prop :=
  Nonempty (P72.Enc (representative D.2.val) (bridgeJoinFlip b.2.1 b.2.2)
    (bridgeJoinFace b.2.1 b.2.2) (bridgeJoinCrossed b.2.1 b.2.2) (.inr (.inr ())))

theorem bridgeRel_bridge {D : PositiveDisk p} {b : BridgeData p} (h : BridgeRel D b) :
    IsBridgeDisk D := by
  obtain ⟨e⟩ := h
  apply (enc_face_iff e _ _).mpr
  rw [e.flip, e.root, bridgeJoinFlip_right_new, bridgeJoinFace_joined, Perm.sameCycle_comm,
    joinedPerm_root_left]

theorem bridgeRel_exists (D : BridgeDisk p) : ∃ b : BridgeData p, BridgeRel D.val b := by
  obtain ⟨q, r, E, F, hp, he⟩ := bridge_reconstruction D.val.2.property D.property
  have hr : r = p - 2 - q := by omega
  subst r
  let i : Fin (p - 1) := ⟨q, by omega⟩
  exact ⟨⟨i, E, F⟩, he⟩

theorem bridgeRel_right_unique {D : PositiveDisk p} {b c : BridgeData p}
    (hb : BridgeRel D b) (hc : BridgeRel D c) : b = c := by
  obtain ⟨e⟩ := hb
  obtain ⟨f⟩ := hc
  have hroot : (e.e.symm.trans f.e) (.inr (.inr ())) = .inr (.inr ()) := by
    change f.e (e.e.symm _) = _
    exact (congrArg f.e (e.e.symm_apply_eq.mpr e.root.symm)).trans f.root
  obtain ⟨hL, hR⟩ := bridge_iso_unique b.2.1 b.2.2 c.2.1 c.2.2
    (e.e.symm.trans f.e) ((encIso e).symm.trans (encIso f)) hroot
  rcases b with ⟨i, E, F⟩
  rcases c with ⟨j, G, H⟩
  have hij : i = j := Fin.ext (congrArg Sigma.fst hL)
  subst j
  have hE : E = G := eq_of_heq (Sigma.mk.inj hL).2
  have hF : F = H := eq_of_heq (Sigma.mk.inj hR).2
  subst G
  subst H
  rfl

theorem bridgeRel_left_unique {D E : PositiveDisk p} {b : BridgeData p}
    (hD : BridgeRel D b) (hE : BridgeRel E b) : D = E :=
  enc_positive_unique D E hD.some hE.some

theorem bridgeRel_surjective (b : BridgeData p) : ∃ D : BridgeDisk p, BridgeRel D.val b := by
  have hp : b.1.val + (p - 2 - b.1.val) + 2 = p := by have := b.1.isLt; omega
  obtain ⟨T, ⟨e⟩⟩ := bridgeJoin_realize b.2.1 b.2.2
  have hT : IsDisk p T := (congrArg (fun k => IsDisk k T) hp).mp
    (bridgeJoin_isDisk b.2.1 b.2.2 e)
  obtain ⟨f⟩ := P72.enc_representative e
  let D : PositiveDisk p := ⟨_, ⟨Quotient.mk _ T,
    P71.isDisk_of_isom (isom_symm (representative_mk_isom T)) hT⟩⟩
  have hD : BridgeRel D b := ⟨f⟩
  exact ⟨⟨D, bridgeRel_bridge hD⟩, hD⟩

def bridgeEquiv (p : ℕ) : BridgeDisk p ≃ BridgeData p :=
  Equiv.ofBijective (fun D => (bridgeRel_exists D).choose) ⟨by
    intro D E h
    apply Subtype.ext
    apply bridgeRel_left_unique (bridgeRel_exists D).choose_spec
    change (bridgeRel_exists D).choose = (bridgeRel_exists E).choose at h
    exact h.symm ▸ (bridgeRel_exists E).choose_spec, by
    intro b
    obtain ⟨D, hD⟩ := bridgeRel_surjective b
    exact ⟨D, bridgeRel_right_unique (bridgeRel_exists D).choose_spec hD⟩⟩

theorem bridgeEquiv_spec (D : BridgeDisk p) : BridgeRel D.val (bridgeEquiv p D) :=
  (bridgeRel_exists D).choose_spec

#print axioms bridgeEquiv
end CriticalFK.P73
