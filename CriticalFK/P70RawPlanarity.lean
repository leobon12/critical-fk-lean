import CriticalFK.P70RawVertices

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

structure RawEncoding {n m : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (T : Decorated m) where
  darts : Dart m ≃ RawSide n
  flip : ∀ a, darts (edgeFlip m a) = rawFlip σ (darts a)
  face : ∀ a, darts (faceRotation T.1.val a) = rawNext A (darts a)

theorem RawEncoding.rotation {n m : ℕ+} {σ : Rotation n} {A : Finset (Edge n)}
    {T : Decorated m} (enc : RawEncoding σ A T) (a : Dart m) :
    enc.darts (T.1.val a) = rawRotate σ A (enc.darts a) := by
  have hs : ∀ b, enc.darts (T.1.val.symm b) = rawNext A (rawFlip σ (enc.darts b)) := by
    intro b
    have hb := enc.face (edgeFlip m b)
    rw [enc.flip] at hb
    change enc.darts (T.1.val.symm (edgeFlip m (edgeFlip m b))) = _ at hb
    simpa only [edgeFlip_apply, Bool.not_not, Prod.eta] using hb
  have he := hs (T.1.val a)
  rw [Equiv.symm_apply_apply] at he
  calc
    enc.darts (T.1.val a) = rawRotate σ A (rawNext A (rawFlip σ (enc.darts (T.1.val a)))) := by
      rw [rawRotate, rawNext_cube, rawFlip_involutive]
    _ = rawRotate σ A (enc.darts a) := congrArg (rawRotate σ A) he.symm

theorem RawEncoding.connected {n m : ℕ+} {σ : Rotation n} {A : Finset (Edge n)}
    {T : Decorated m} (enc : RawEncoding σ A T) :
    (clusterGraph σ Finset.univ).Preconnected := by
  intro d e
  have ht := T.1.property.1 (enc.darts.symm (.inl (d, false))) (enc.darts.symm (.inl (e, false)))
  have hp := reachable_map (clusterGraph T.1.val Finset.univ) (clusterGraph σ Finset.univ)
    (fun a => rawForget (enc.darts a)) (fun a b hab => ?_) ht
  · simpa only [Equiv.apply_symm_apply, rawForget] using hp
  · rcases hab.2 with (hv | hf) | (hv | hf)
    · rw [← hv, enc.rotation]; exact rawForget_rotate σ A (enc.darts a)
    · rw [← hf.2, enc.flip]; exact rawForget_flip σ (enc.darts a)
    · rw [← hv, enc.rotation]; exact (rawForget_rotate σ A (enc.darts b)).symm
    · rw [← hf.2, enc.flip]; exact (rawForget_flip σ (enc.darts b)).symm

theorem RawEncoding.edges {n m : ℕ+} {σ : Rotation n} {A : Finset (Edge n)}
    {T : Decorated m} (enc : RawEncoding σ A T) : (m : ℕ) = 3 * (n : ℕ) := by
  have hc := Nat.card_congr enc.darts
  simp only [RawSide, ST1.Flag, Dart, Nat.card_sum, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc
  omega

theorem RawEncoding.planar {n m : ℕ+} {σ : Rotation n} {A : Finset (Edge n)}
    {T : Decorated m} (enc : RawEncoding σ A T)
    (hf : Fintype.card (Face T.1.val) = 2 * (n : ℕ)) : Planar σ := by
  refine ⟨enc.connected, ?_⟩
  have hv := Nat.card_congr
    ((nextGraphIso _ _ enc.darts enc.rotation).connectedComponentEquiv.trans (rawVertexEquiv σ A))
  change Nat.card (Vertex T.1.val) = Nat.card (Vertex σ ⊕ Face σ) at hv
  rw [Nat.card_sum] at hv
  simp only [Nat.card_eq_fintype_card] at hv
  have ht := T.1.property.2
  change Fintype.card (Vertex T.1.val) + Fintype.card (Face T.1.val) = (m : ℕ) + 2 at ht
  change Fintype.card (Vertex σ) + Fintype.card (Face σ) = (n : ℕ) + 2
  have he := enc.edges
  omega

#print axioms RawEncoding.planar
end CriticalFK.P70
