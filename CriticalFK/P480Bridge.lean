import CriticalFK.P480Reroot

/-! P480: the bridge surgery of `S48.Attach` is the bridge join of P73. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P480
open Equiv ST1 S03 P84 S48

theorem root_iff {k : ℕ} (T : PositiveDisk k) (x : Dart T.1) :
    boundaryDart (.inr T) (k - 1) = some x ↔ nu T x = root T.1 := by
  obtain ⟨c, h⟩ := disk_abs T
  have hk := h.pos
  have h1 : (nu T) ((nu T)^[k - 1] (root T.1)) = root T.1 := by
    rw [← Function.iterate_succ_apply' (f := nu T), show (k - 1).succ = k by omega]
    have := Function.iterate_minimalPeriod (f := nu T) (x := root T.1)
    rwa [h.per] at this
  constructor
  · intro hx
    rw [← Option.some.inj hx]; exact h1
  · intro hx
    exact congrArg some ((nu T).injective (h1.trans hx.symm))

theorem prep_new {α : Type} (f : Perm α) (a : α) : P73.pointPrepend f a (.inr ()) = .inl a := by
  simp [P73.pointPrepend]

theorem prep_old {α : Type} (f : Perm α) (a x : α) :
    P73.pointPrepend f a (.inl x) = if f x = a then .inr () else .inl (f x) := by
  split_ifs with h
  · simp [P73.pointPrepend, h]
  · simp only [P73.pointPrepend, Perm.mul_apply, sumCongr_apply, Sum.map_inl]
    exact swap_apply_of_ne_of_ne (fun hh => h (Sum.inl.inj hh)) Sum.inl_ne_inr

theorem cap_new {k : ℕ} (D : Disk k) :
    P73.capFace D (.inr ()) = ((boundaryDart D 0).map Sum.inl).getD (.inr ()) := by
  rcases D with u | T
  · rfl
  · rw [P73.capFace_positive]
    exact prep_new _ _

theorem cap_old {k : ℕ} (D : Disk k) (x : DiskDart D) :
    P73.capFace D (.inl x) = if boundaryDart D (k - 1) = some x then .inr () else .inl (diskNext D x) := by
  rcases D with u | T
  · exact Fin.elim0 x
  · rw [P73.capFace_positive]
    change Dart T.1 at x
    have h := root_iff T x
    refine (prep_old (nu T) (root T.1) x).trans ?_
    by_cases hx : nu T x = root T.1
    · exact (ite_eq_left hx).trans (ite_eq_left (h.mpr hx)).symm
    · exact (ite_eq_right hx).trans (ite_eq_right (fun hh => hx (h.mp hh))).symm

theorem dFlip_eq {k : ℕ} (D : Disk k) (x : DiskDart D) : P73.diskFlipPerm D x = diskFlip D x := by
  rcases D with u | T
  · exact Fin.elim0 x
  · rfl

/-- A join on one set of labels is a P72 encoding on another one. -/
theorem join_enc {p : ℕ} (T : PositiveDisk p) {α β : Type} {flip next : α → α} {crossed : α → Prop}
    {rt : α} {φ ν : Perm β} {P : β → Prop} (g : α ≃ β) (hf : ∀ a, g (flip a) = φ (g a))
    (hn : ∀ a, g (next a) = ν (g a)) (hc : ∀ a, crossed a ↔ P (g a)) :
    (∃ e, IsJoin ⟨p, .inr T⟩ flip next crossed rt e) ↔
      Nonempty (P72.Enc (representative T.2.val) φ ν P (g rt)) := by
  constructor
  · rintro ⟨e, h1, h2, h3, h4⟩
    change α ≃ Dart T.1 at e
    refine ⟨⟨e.symm.trans g, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩⟩
    · obtain ⟨a, rfl⟩ := e.surjective x
      have h : edgeFlip T.1 (e a) = e (flip a) := (h1 a).symm
      simp [h, hf]
    · obtain ⟨a, rfl⟩ := e.surjective x
      have h : nu T (e a) = e (next a) := (h2 a).symm
      simp [h, hn]
    · obtain ⟨a, rfl⟩ := e.surjective x
      have h := h3 a
      simp only [trans_apply, symm_apply_apply, ← hc]
      exact h.symm
    · have h := Option.some.inj (h4 0 T.2.property.1)
      change root T.1 = e rt at h
      simp [h]
  · rintro ⟨E⟩
    let e : α ≃ Dart T.1 := g.trans E.e.symm
    have key : ∀ a, E.e (e a) = g a := fun a => by simp [e]
    have h2 : ∀ a, e (next a) = nu T (e a) := by
      intro a
      apply E.e.injective
      rw [key, E.face, key, hn]
    refine ⟨e, fun a => ?_, h2, fun a => ?_, fun i _ => ?_⟩
    · apply E.e.injective
      exact (key _).trans ((hf a).trans (((congrArg φ (key a)).symm.trans (E.flip _).symm)))
    · rw [hc, ← key]
      exact (E.crossed _).symm
    · have hs : Function.Semiconj e next (nu T) := h2
      refine congrArg some ?_
      have h0 : root T.1 = e rt := by apply E.e.injective; rw [E.root, key]
      exact (congrArg _ h0).trans ((hs.iterate_right i).eq rt).symm

/-- `D` is the bridge join of `C` and `E₀`. -/
def BrJ (D C E₀ : S08.Filling) : Prop :=
  ∃ e, IsJoin D (I01.bridgeFlip C.2 E₀.2) (I01.bridgeNext C.2 E₀.2) (I01.bridgeCrossed C.2 E₀.2) (.inr false) e

def brMap {i j : ℕ} (C : Disk i) (E : Disk j) : I01.BridgeDart C E ≃ P73.BridgeDart C E where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr a) => .inr (.inl a)
    | .inr true => .inl (.inr ())
    | .inr false => .inr (.inr ())
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inr (.inl a) => .inl (.inr a)
    | .inl (.inr ()) => .inr true
    | .inr (.inr ()) => .inr false
  left_inv := by rintro ((a | a) | (_ | _)) <;> rfl
  right_inv := by rintro ((a | ⟨⟩) | (a | ⟨⟩)) <;> rfl

theorem brJ_iff {p i j : ℕ} (T : PositiveDisk p) (C : Disk i) (E : Disk j) :
    BrJ ⟨p, .inr T⟩ ⟨i, C⟩ ⟨j, E⟩ ↔ Nonempty (P72.Enc (representative T.2.val) (P73.bridgeJoinFlip C E)
      (P73.bridgeJoinFace C E) (P73.bridgeJoinCrossed C E) (.inr (.inr ()))) := by
  refine join_enc T (brMap C E) ?_ ?_ ?_
  · rintro ((a | a) | (_ | _))
    · exact ((P73.bridgeJoinFlip_left C E a).trans (by rw [dFlip_eq]; rfl)).symm
    · exact ((P73.bridgeJoinFlip_right C E a).trans (by rw [dFlip_eq]; rfl)).symm
    · exact (P73.bridgeJoinFlip_right_new C E).symm
    · exact (P73.bridgeJoinFlip_left_new C E).symm
  · intro a
    let : DecidableEq (P73.BridgeDart C E) := Classical.decEq _
    rw [P73.bridgeJoinFace_eq, Perm.mul_apply]
    rcases a with (a | a) | (_ | _)
    · change _ = sumCongr (P73.capFace C) (P73.capFace E) (swap _ _ (.inl (.inl a)))
      rw [swap_apply_of_ne_of_ne (by simp) (by simp), sumCongr_apply, Sum.map_inl, cap_old]
      change brMap C E (if boundaryDart C (i - 1) = some a then _ else _) = _
      split_ifs <;> rfl
    · change _ = sumCongr (P73.capFace C) (P73.capFace E) (swap _ _ (.inr (.inl a)))
      rw [swap_apply_of_ne_of_ne (by simp) (by simp), sumCongr_apply, Sum.map_inr, cap_old]
      change brMap C E (if boundaryDart E (j - 1) = some a then _ else _) = _
      split_ifs <;> rfl
    · change _ = sumCongr (P73.capFace C) (P73.capFace E) (swap _ _ (.inr (.inr ())))
      rw [swap_apply_right, sumCongr_apply, Sum.map_inl, cap_new]
      change brMap C E (((boundaryDart C 0).map (Sum.inl ∘ Sum.inl)).getD (.inr true)) = _
      cases boundaryDart C 0 <;> rfl
    · change _ = sumCongr (P73.capFace C) (P73.capFace E) (swap _ _ (.inl (.inr ())))
      rw [swap_apply_left, sumCongr_apply, Sum.map_inr, cap_new]
      change brMap C E (((boundaryDart E 0).map (Sum.inl ∘ Sum.inr)).getD (.inr false)) = _
      cases boundaryDart E 0 <;> rfl
  · rintro ((a | a) | (_ | _)) <;> exact Iff.rfl

end CriticalFK.P480
