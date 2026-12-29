import CriticalFK.P73FaceRingShape

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

theorem conn_of_quot {A : Type} (a p : Perm A)
    (h : ∀ x y, Quot.mk (P72.conn a p) x = Quot.mk (P72.conn a p) y) : Conn a p := by
  intro x y P hP
  let Q : Quot (P72.conn a p) → Prop := Quot.lift P (by
    rintro x _ (rfl | rfl)
    · exact propext (hP x).2.symm
    · exact propext (hP x).1.symm)
  exact Iff.of_eq (congrArg Q (h x y))

variable {s l : ℕ} (D : Disk s) (E : Disk l) (k : ℕ) (hk : 0 < k) (hle : k ≤ s+1)
  (w : RingWord k l)

theorem faceRing_conn : Conn (faceRing D E k hk hle w).gFlip
    (faceRing D E k hk hle w).gNext := by
  let G := faceRing D E k hk hle w
  refine G.conn_of_base ⟨⟨0, by omega⟩⟩ ?_
  intro Q hQ hQb
  rintro (x | x)
  · obtain ⟨i, hi⟩ := (word_blue w).mpr hk
    have hb := faceRing_blue D E k hk hle w i hi
    have h := conn_of_quot _ _ (chord_planar D k hk hle).1
    exact (h _ x (fun z => Q (.inl z)) (fun z => hQ (.inl z))).mp (hb ▸ hQb i)
  · rcases disk_cases E with ⟨-, h⟩ | ⟨r, c, h, -⟩
    · exact isEmptyElim x
    · obtain ⟨i, hi⟩ := (word_red w).mpr h.pos
      obtain ⟨n, d, hd, he⟩ := faceRing_red D E k hk hle w i hi
      exact (h.conn d x (fun z => Q (.inr z)) (fun z => hQ (.inr z))).mp (he ▸ hQb i)

include hk hle in
theorem chord_euler_twice : 2 * (cyc (chordFace D k) +
    cyc (rot (chordFlip D) (chordFace D k))) = Nat.card (ChordDart D) + 4 := by
  have hv : rot (chordFlip D) (chordFace D k) = chordRotation D k := by
    ext x
    change chordFlip D ((chordFlip D).symm (chordRotation D k x)) = _
    exact apply_symm_apply _ _
  rw [hv, Nat.card_eq_fintype_card, chord_card]
  have h := chord_euler D k hk hle
  change cycleCount _ + cycleCount _ = _ at h
  change 2 * (cycleCount _ + cycleCount _) = _
  omega

theorem faceRing_euler : 2 * (cyc (faceRing D E k hk hle w).nextP +
    cyc (rot (faceRing D E k hk hle w).flipP (faceRing D E k hk hle w).nextP)) =
      Nat.card (faceRing D E k hk hle w).Y + 4 := by
  let G := faceRing D E k hk hle w
  letI : Nonempty (Fin (k+l)) := ⟨⟨0, by omega⟩⟩
  have h1 := G.euler_identity
  have h2 := chord_euler_twice D k hk hle
  have h3 := disk_euler E
  have h4 : one G.HasBlue = 1 := by
    change one (∃ i, w.val i = true) = 1
    exact one_pos ((word_blue w).mpr hk)
  have h5 : one G.HasRed = one (0 < l) := by
    change one (∃ i, w.val i = false) = _
    rw [word_red]
  have ha : G.a = faceOuterFlip D E := rfl
  have hp : G.p = faceOuterPerm D E k := rfl
  rw [h4, h5, ha, hp, faceOuterFlip, faceOuterPerm, rot_sum, cyc_sum, cyc_sum] at h1
  change 2 * (cyc G.nextP + cyc (rot G.flipP G.nextP)) = Nat.card G.Y + 4
  rw [G.card_Y, Nat.card_sum]
  rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h1 ⊢
  omega

theorem faceRing_period : Function.minimalPeriod (faceRing D E k hk hle w).nextP
    (.inl (faceRoot D E)) = s+2-k := by
  rw [ring_outer_period _ _ (faceRoot_not_base D E k hk hle w)]
  exact (P182.sum_period_inl _ _ _).trans (chordFace_periods D k hk hle).1

theorem faceRing_disk : ∃ c, ADisk (s+2-k) (faceRing D E k hk hle w).flipP
    (faceRing D E k hk hle w).nextP (Sum.elim (faceOuterCrossed D E) (fun _ => True))
      (.inl (faceRoot D E)) c := by
  let G := faceRing D E k hk hle w
  obtain ⟨c, hc, hb⟩ := faceRing_coloring D E k hk hle w
  refine ⟨c, by omega, ?_, ?_, faceRing_conn D E k hk hle w,
    faceRing_euler D E k hk hle w, hc, faceRing_period D E k hk hle w, hb, ?_, ?_⟩
  · apply G.gFlip_invol.mpr
    rintro (x | x)
    · exact congrArg Sum.inl (chordFlip_involutive D x)
    · exact congrArg Sum.inr (dA_invol E x)
  · rintro (x | ⟨i, b⟩) h
    · rcases x with x | x
      · exact chordFlip_ne D x (Sum.inl.inj (Sum.inl.inj h))
      · exact dA_ne E x (Sum.inr.inj (Sum.inl.inj h))
    · cases b <;> (injection h with h; injection h with _ h; cases h)
  · intro x hx
    obtain ⟨z, rfl, hz⟩ := (ring_outer_cycle G (faceRoot D E)
      (faceRoot_not_base D E k hk hle w) _).mp hx
    rcases z with z | z
    · exact chord_boundary_uncrossed D k hk hle z (Or.inr ((P182.sum_same_ll _ _ _ _).mp hz))
    · exact (P182.sum_same_lr _ _ _ _ hz).elim
  · intro x hx
    exact ring_tri_except G (faceRoot D E) (faceRoot_not_base D E k hk hle w)
      (Sum.elim (faceOuterCrossed D E) (fun _ => True))
      (fun _ _ => trivial) (faceRing_base_uncrossed D E k hk hle w)
      (faceOuter_tri D E k hk hle w) x hx

#print axioms faceRing_disk
end CriticalFK.P73
