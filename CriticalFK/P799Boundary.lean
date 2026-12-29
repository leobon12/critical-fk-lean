import CriticalFK.P799Defs

/-! P799: exact boundary order of a detached bridge child. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P799
open I01 S03 S08 S48 P490 P656 P657

theorem oldBoundary_of_subset {n : ℕ+} {M : ST1.Decorated n}
    {D : EmbeddedDisk M} {eligible : List ℕ} (hi : Function.Injective D.dart)
    (he : ∀ t ∈ eligible, t ∈ D.boundary) : OldBoundary eligible D := by
  intro a ha
  obtain ⟨i, _, b, hb, heq⟩ := (boundary_mem D).mp (he _ ha)
  have hab : b = a := hi (sideNumber_injective heq)
  exact ⟨i, hab ▸ hb⟩

theorem oldBoundary_sub {n : ℕ+} {M : ST1.Decorated n}
    {D C : EmbeddedDisk M} {eligible : List ℕ} (h : OldBoundary eligible D)
    {f : DiskDart C.filling.2 → DiskDart D.filling.2}
    (hf : Sub D.filling ⟨C.filling, f⟩) (he : ∀ a, C.dart a = D.dart (f a)) :
    OldBoundary eligible C := by
  intro a ha
  by_contra hn
  exact (hf.next a hn).2 (h _ (by rwa [← he]))

theorem oldBoundary_after {k : ℕ} {x : FiniteSample k} {z a}
    (ha : IsPeelEvent x z a) {eligible} (h : OldBoundary eligible z.disk) :
    OldBoundary eligible a.after.disk := by
  obtain ⟨f, hf, he⟩ := (P659.event_sub ha).2
  exact oldBoundary_sub h hf he

theorem bridgeBoundaries_of : BridgeBoundaries := by
  intro k x z a ha s j hstep
  obtain ⟨E, r, hr⟩ := valid_rooted ha.1
  rcases a with ⟨step, inst, C, Z⟩
  cases hstep
  obtain ⟨hz, hZ, hs, hl, hm⟩ := ha
  cases inst with
  | face => cases hm
  | bridge s' j' paired =>
    obtain ⟨rfl, rfl, hj, hm, _⟩ := hm
    have hp : E.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
    have hq := valid_perimeter hZ
    have hh := P480.step_perimeter hl
    have hper : C.filling.1 + Z.disk.filling.1 + 2 = E.1 := by
      dsimp only at hj hq hh
      rw [← hj, hq, hp]
      omega
    dsimp only at hm hs hl hj hZ hq hh ⊢
    have hC : C.boundary.length = j := (boundary_length C).trans hj.symm
    cases s with
    | left =>
      obtain ⟨e, he, hC', hR, hCb, hRb, _⟩ := hm
      have hJ := hr.join hz.1 he
      have h := bridge_boundary (D := atRoot z.disk E r) hJ hper
        C.anchor Z.disk.anchor C.blue Z.disk.blue
      have hc := inPiece_eq (D := atRoot z.disk E r) (C := C)
        (f := fun a => (e.trans r.symm) (.inl (.inl a)))
        (fun a => by simpa [atRoot] using (hC' a).symm) rfl
      have hR' := inPiece_eq (D := atRoot z.disk E r) (C := Z.disk)
        (f := fun a => (e.trans r.symm) (.inl (.inr a)))
        (fun a => by simpa [atRoot] using (hR a).symm) rfl
      erw [hc, hR', hr.rim hz] at h
      have hle : j ≤ z.frame.left.length := by
        have h := (P487.step_left hl).1
        change j + 2 ≤ z.frame.left.length at h
        omega
      have ht := congrArg (fun xs : List ℕ => (xs.drop 1).take j) h
      simp only [frameRim, List.drop_succ_cons, List.drop_zero] at ht
      rw [List.take_append_of_le_length (by simpa using hle),
        List.take_append_of_le_length (by omega),
        List.take_of_length_le (l := C.boundary) (by omega)] at ht
      simpa [bridgeList, SlotFrame.sideList, List.take_reverse] using ht.symm
    | right =>
      obtain ⟨e, he, hR, hC', hRb, hCb, _⟩ := hm
      have hJ := hr.join hz.1 he
      have hper' : Z.disk.filling.1 + C.filling.1 + 2 = E.1 := by omega
      have h := bridge_boundary (D := atRoot z.disk E r) hJ hper'
        Z.disk.anchor C.anchor Z.disk.blue C.blue
      have hc := inPiece_eq (D := atRoot z.disk E r) (C := C)
        (f := fun a => (e.trans r.symm) (.inl (.inr a)))
        (fun a => by simpa [atRoot] using (hC' a).symm) rfl
      have hR' := inPiece_eq (D := atRoot z.disk E r) (C := Z.disk)
        (f := fun a => (e.trans r.symm) (.inl (.inl a)))
        (fun a => by simpa [atRoot] using (hR a).symm) rfl
      erw [hc, hR', hr.rim hz] at h
      have hle : j ≤ z.frame.right.length := by
        have h := (P487.step_right hl).1
        change j + 2 ≤ z.frame.right.length at h
        omega
      have ht := congrArg (fun xs : List ℕ => xs.drop (E.1 - j)) h
      have hi : E.1 - j = z.frame.left.length + 2 + (z.frame.right.length - j) := by
        dsimp [SlotFrame.lengths, SideLengths.perimeter] at hp
        omega
      have hi' : E.1 - j = Z.disk.boundary.length + 2 := by
        rw [boundary_length]
        omega
      have hleft : (frameRim z.frame).drop (E.1-j) =
          z.frame.right.drop (z.frame.right.length-j) := by
        rw [hi, show z.frame.left.length + 2 + (z.frame.right.length-j) =
          (z.frame.left.length + ((z.frame.right.length-j)+1))+1 by omega]
        simp only [frameRim, List.drop_succ_cons, List.drop_append,
          List.length_reverse, Nat.add_sub_cancel_left]
        rw [List.drop_eq_nil_of_le (by simp)]
        simp
      rw [hleft, hi'] at ht
      have hsuff : (sideNumber ((atRoot z.disk E r).dart ((e.trans r.symm) (.inr false))) ::
          (Z.disk.boundary ++ sideNumber ((atRoot z.disk E r).dart
            ((e.trans r.symm) (.inr true))) :: C.boundary)).drop
            (Z.disk.boundary.length+2) = C.boundary := by
        rw [show Z.disk.boundary.length+2 = (Z.disk.boundary.length+1)+1 by omega,
          List.drop_succ_cons, List.drop_append]
        simp
      erw [hsuff] at ht
      exact ht.symm

end CriticalFK.P799
