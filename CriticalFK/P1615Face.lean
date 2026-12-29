import CriticalFK.P1615Dec

/-! P1615: two rings at the root correspond, with their coins. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P490 P656 P659 P1158 F14

theorem next_flip {k q : ℕ} {A : Disk k} {B : Disk q} {w : List Bool} (H : RW A B w) :
    faceNext A B w (.inl (.inr true)) = .inr (⟨0,H.pos⟩,true) := by
  obtain ⟨i, -, h1, h2⟩ := H.next_flipRoot
  have : i = ⟨0,H.pos⟩ := Fin.ext (by
    by_contra h0
    have := H.ct_pos (Nat.pos_of_ne_zero h0)
    omega)
  rw [h2, this]

theorem inner_index {k q : ℕ} {A : Disk k} {B : Disk q} {w : List Bool} (H : RW A B w) {m : ℕ} (hm : m < k) :
    ∃ i : Fin w.length, w[i] = false ∧ (k - ct w false i.val) % k = m := by
  obtain ⟨i, h1, h2⟩ := ct_surj (w := w) (b := false) (c := (k - m) % k)
    (by rw [H.inner]; exact Nat.mod_lt _ (by omega))
  refine ⟨i, h1, ?_⟩
  rw [h2]
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp
  · rw [Nat.mod_eq_of_lt (show k - m < k by omega), show k - (k - m) = m by omega, Nat.mod_eq_of_lt hm]

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}
  {T A B : ED x} {T' A' B' : ED x'}

/-- The numbers and the coins correspond. -/
def across (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) : Across x.2.1 x'.2.1 where
  rel := ρ
  names := h.names.choose
  number a b hr := h.names.choose_spec _ _ ⟨a, b, hr, rfl, rfl⟩
  coin a b hr := by
    have hl := h.link _ _ hr
    cases a with
    | inl s =>
      obtain ⟨s', rfl⟩ := hl.1 ⟨s, rfl⟩
      have e : physicalDirection x.2.1 s = physicalDirection x'.2.1 s' := by
        unfold physicalDirection loopSign; rw [ht.loops s s' hr]
      change (if physicalDirection x.2.1 s then Side.right else Side.left) =
        if physicalDirection x'.2.1 s' then Side.right else Side.left
      rw [e]
    | inr q =>
      cases b with
      | inl s' => obtain ⟨t, ht⟩ := hl.2 ⟨s', rfl⟩; cases ht
      | inr q' => rfl

theorem fc_start (h : Outside x x' D D' ρ) (gT : Good T) (gT' : Good T') (hT : Big D D' ρ T T')
    {s s' runs runs' e e'} (hb : FcDec T A B s runs e) (hb' : FcDec T' A' B' s' runs' e')
    (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) :
    ρ (T.dart (e (.inl (.inr false)))) (T'.dart (e' (.inl (.inr false)))) ∧
    ρ (T.dart (e (.inl (.inr true)))) (T'.dart (e' (.inl (.inr true)))) ∧
    ρ (T.dart (e (.inr (⟨0,(hb.rw gT).pos⟩,true)))) (T'.dart (e' (.inr (⟨0,(hb'.rw gT').pos⟩,true)))) := by
  have h0 := hT.slots 0 _ _ (slot_zero gT hb.join) (slot_zero gT' hb'.join)
  have h1 := rel_flip h gT.loc gT'.loc h0 (parts_out (hb.parts gT) hD (.inl ⟨_, rfl⟩))
  rw [← hb.join.1, ← hb'.join.1] at h1
  have h2 := rel_next h gT.loc gT'.loc h1 (hb.flip_slot gT) (hb'.flip_slot gT')
  rw [← hb.join.2.1, ← hb'.join.2.1] at h2
  change ρ (T.dart (e (faceNext _ _ _ (.inl (.inr true))))) (T'.dart (e' (faceNext _ _ _ (.inl (.inr true))))) at h2
  rw [next_flip (hb.rw gT), next_flip (hb'.rw gT')] at h2
  exact ⟨h0, h1, h2⟩

theorem fc_coin (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (gT : Good T) (gT' : Good T')
    (hT : Big D D' ρ T T') {s s' runs runs' e e'} (hb : FcDec T A B s runs e)
    (hb' : FcDec T' A' B' s' runs' e') (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) :
    rootCoin x.2.1 T = rootCoin x'.2.1 T' := by
  obtain ⟨-, -, h2⟩ := fc_start h gT gT' hT hb hb' hD
  have key : ∀ {y : PalmSample} {T A B : ED y} (gT : Good T) {s runs e} (hb : FcDec T A B s runs e),
      rootCoin y.2.1 T = sideCoin y.2.1 (T.dart (e (.inr (⟨0,(hb.rw gT).pos⟩,true)))) := by
    intro y T A B gT s runs e hb
    rw [rootCoin_join (by have := gT.two; omega) hb.join, ← hb.join.1, ← hb.join.2.1]
    change sideCoin _ (T.dart (e (faceNext _ _ _ (.inl (.inr true))))) = _
    rw [next_flip (hb.rw gT)]
  rw [key gT hb, key gT' hb']
  exact (across h ht).coin _ _ h2

theorem fc_fc (h : Outside x x' D D' ρ) (gT : Good T) (gT' : Good T') (hT : Big D D' ρ T T')
    {s runs runs' e e'} (hb : FcDec T A B s runs e) (hb' : FcDec T' A' B' s runs' e')
    (hD : rg D ⊆ rg A ∨ rg D ⊆ rg B) :
    runs = runs' ∧ DiskLift D D' ρ A A' ∧ DiskLift D D' ρ B B' := by
  obtain ⟨h0, h1, h2⟩ := fc_start h gT gT' hT hb hb' hD
  have hp := hb.parts gT
  have hX : ∀ z, T.dart (e (.inr z)) ∉ rg D := fun z => parts_out hp hD (.inr ⟨z, rfl⟩)
  have hR := ring_rel h gT.loc gT'.loc (hb.rw gT) (hb'.rw gT') hb.join hb'.join hX h2
  obtain rfl := P480.runWord_inj (ring_words h gT.inj gT'.inj gT.loc gT'.loc (hb.rw gT) (hb'.rw gT')
    hb.join hb'.join hX hR)
  have perA : A'.filling.1 = A.filling.1 := hb'.inner.trans hb.inner.symm
  have p := hb.per
  have p' := hb'.per
  have pT := hT.per
  have H := hb.rw gT
  have H' := hb'.rw gT'
  refine ⟨rfl, parts_lift' h hT hp (hb'.parts gT') ?_ ?_ perA (by omega)
    (by rw [hb.blueA, hb'.blueA, hT.blue]) (by rw [hb.blueB, hb'.blueB, hT.blue]) ?_ ?_
    (hb.vol gT) (hb'.vol gT') hD⟩
  · rintro _ (⟨_ | _, rfl⟩ | ⟨⟨i, b⟩, rfl⟩)
    · exact ⟨_, .inl ⟨_, rfl⟩, h0⟩
    · exact ⟨_, .inl ⟨_, rfl⟩, h1⟩
    · exact ⟨_, .inr ⟨_, rfl⟩, (hR i.val i.isLt i.isLt).2.1 b⟩
  · rintro _ (⟨_ | _, rfl⟩ | ⟨⟨i, b⟩, rfl⟩)
    · exact ⟨_, .inl ⟨_, rfl⟩, h0⟩
    · exact ⟨_, .inl ⟨_, rfl⟩, h1⟩
    · exact ⟨_, .inr ⟨_, rfl⟩, (hR i.val i.isLt i.isLt).2.1 b⟩
  · intro m hm b b' c c'
    rw [hb.left, hb'.left]
    obtain ⟨i, i1, i2⟩ := inner_index H hm
    have i3 : (A'.filling.1 - ct (runWord s runs) false i.val) % A'.filling.1 = m := by rw [perA]; exact i2
    refine (hR i.val i.isLt i.isLt).2.2 _ _ ?_ ?_
    · exact (ring_base_false i1).trans (by rw [i2, c]; rfl)
    · exact (ring_base_false i1).trans (by rw [i3, c']; rfl)
  · intro m hm b b' c c'
    rw [hb.right, hb'.right]
    rcases Nat.lt_or_ge (m+1) runs.length with hl | hl
    · obtain ⟨i, i1, i2⟩ := ct_surj (w := runWord s runs) (b := true) (c := m+1) (by rw [run_true]; exact hl)
      refine (hR i.val i.isLt i.isLt).2.2 _ _ ?_ ?_
      · exact (ring_base_true i1).trans (by rw [i2, ite_eq_right (by omega), Nat.add_sub_cancel, c]; rfl)
      · exact (ring_base_true i1).trans (by rw [i2, ite_eq_right (by omega), Nat.add_sub_cancel, c']; rfl)
    · exact hT.slots _ _ _ (face_slot H hb.join hb.per' hm (by rw [run_true]; exact hl) c)
        (face_slot H' hb'.join hb'.per' (by omega) (by rw [run_true]; exact hl) c')

end CriticalFK.P1615
