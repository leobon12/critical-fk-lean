import CriticalFK.P490Face
import CriticalFK.P487Join

/-! P1999: the vertices of the INNER disk of a discovered ring stay different (`P487.oLabel` is the outer disk). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1999
open S03 Function I01 S08 P160 P490

section
variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool}

theorem bv_mod {p : ℕ} (D : Disk p) {i j : ℕ} (h : i % p = j % p) : boundaryVertex D i = boundaryVertex D j := P487.bv_mod D h

variable (D E w) in
/-- The vertex of the inner disk at the start of a dart. -/
def iLabel : FaceDart D E w.length → Option (FillingVertex ⟨k, D⟩)
  | .inl (.inl (.inl a)) => some (diskVertex D a)
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr (i, false) => some (boundaryVertex D (k + 1 - ct w false i.val))
  | .inr (_, true) => none

theorem ct_le (H : RW D E w) (i : Fin w.length) : ct w false i.val ≤ k := by
  have := ct_mono w false i.isLt.le
  rw [H.inner] at this; exact this

/-- The label moves one step back along the ring. -/
theorem label_prev (H : RW D E w) (i : Fin w.length) :
    boundaryVertex D (k + 1 - (ct w false (cyclicPrev i).val + if w[cyclicPrev i] = false then 1 else 0)) =
      boundaryVertex D (k + 1 - ct w false i.val) := by
  have h := ct_succ false (cyclicPrev i)
  rw [← h]
  have hv : (cyclicPrev i).val = (i.val + w.length - 1) % w.length := rfl
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · have h1 : (cyclicPrev i).val + 1 = w.length := by
      rw [hv, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, H.inner, h0, ct_zero]
    exact bv_mod D (by rw [show k + 1 - k = 1 by omega, show k + 1 - 0 = 1 + k by omega, Nat.add_mod_right])
  · have h1 : (cyclicPrev i).val + 1 = i.val := by
      rw [hv, show i.val + w.length - 1 = (i.val - 1) + w.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1]

theorem iLabel_turn (H : RW D E w) (x : FaceDart D E w.length) : iLabel D E w (faceNext D E w (faceFlip D E x)) = iLabel D E w x := by
  rcases x with ((a | a) | (_ | _)) | ⟨i, (_ | _)⟩
  · change iLabel D E w (faceNext D E w (.inl (.inl (.inl (diskFlip D a))))) = some (diskVertex D a)
    by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inl (diskFlip D a))))
    · obtain ⟨i, hi, hn⟩ := next_base h
      rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨h2, b, _, h⟩
      · cases h
      · cases h
      · rw [ring_base_false h2] at hi
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 hi
        obtain rfl : b = diskFlip D a := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj he))
        rw [hn, h2]
        have h3 := P487.bd_next D hb
        have hk : 0 < k := P490.pos_of_dart a
        change some _ = some _
        rw [← P487.vertex_step D a, P487.bd_vertex D h3]
        congr 1
        refine bv_mod D ?_
        have := ct_le H i
        rw [show k + 1 - ct w false i.val = (k - ct w false i.val) + 1 by omega, Nat.mod_add_mod]
    · rw [next_nobase h]
      exact congrArg some (P487.vertex_step D a)
  · change iLabel D E w (faceNext D E w (.inl (.inl (.inr (diskFlip E a))))) = none
    rcases H.next_outer (diskFlip E a) with ⟨i, _, _, _, h4⟩ | ⟨_, h4⟩
    · rw [h4]; rfl
    · rw [h4]; split_ifs <;> rfl
  · change iLabel D E w (faceNext D E w (.inl (.inr true))) = none
    obtain ⟨i, _, _, h3⟩ := H.next_flipRoot
    rw [h3]; rfl
  · change iLabel D E w (faceNext D E w (.inl (.inr false))) = none
    obtain ⟨a, _, h⟩ := H.next_root
    rw [h]; rfl
  · change iLabel D E w (faceNext D E w (.inr (cyclicPrev i, true))) = some (boundaryVertex D (k + 1 - ct w false i.val))
    rw [← label_prev H i, next_ring]
    cases h2 : w[cyclicPrev i] with
    | true => simp [iLabel]
    | false =>
      rw [ite_eq_right (by simp), ring_base_false h2]
      have h1 := ct_lt h2
      rw [H.inner] at h1
      obtain ⟨a, ha⟩ := P487.bd_exists D (by omega) ((k - ct w false (cyclicPrev i).val) % k)
      rw [ha]
      change some _ = some _
      rw [P487.bd_vertex D ha]
      congr 1
      refine bv_mod D ?_
      simp only [ite_true, Nat.mod_mod]
      congr 1; omega
  · change iLabel D E w (faceNext D E w (.inr (cyclicNext i, false))) = none
    rcases H.turn_link i with ⟨h1, h2⟩ | ⟨hl, h1, h2⟩ | ⟨hl, h1, a, ha, h2⟩ <;> rw [h2] <;> rfl
end
end CriticalFK.P1999
