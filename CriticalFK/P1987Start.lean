import CriticalFK.P1987Walk

/-! P1987: the frame of a caller at its start, the rim of a new caller and the disk which a bridge cuts off behave alike, if the numbers do. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)

variable {T : Set Pair}

theorem rim_arcs {p i : ℤ} (h0 : 0 ≤ i) (h : i < p) : upL (p - i) i ++ upL 0 (p - i) = rimView p.toNat i.toNat := by
  unfold rimView
  refine List.ext_getElem (by simp [upL]; omega) fun r h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range]
  have hr : r < p.toNat := by simpa using h2
  rcases Nat.lt_or_ge r i.toNat with h3 | h3
  · rw [List.getElem_append_left (by simpa [upL] using h3)]
    simp only [upL, List.getElem_map, List.getElem_range]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [List.getElem_append_right (by simpa [upL] using h3)]
    simp only [upL, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [show r + p.toNat - i.toNat = (r - i.toNat) + p.toNat by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The rim of a new caller.** -/
theorem rim_alike (D : Duo T) {p p' i i' : ℕ → ℕ} (hp : (fun j => (p j : ℤ), fun j => (p' j : ℤ)) ∈ T) (hi : (fun j => (i j : ℤ), fun j => (i' j : ℤ)) ∈ T)
    (h : ∀ᶠ j in atTop, i j < p j ∧ i' j < p' j) : Alike T (fun j => rimView (p j) (i j)) fun j => rimView (p' j) (i' j) := by
  have key : ∀ {p i : ℕ}, i < p → upL ((p : ℤ) - i) i ++ upL 0 ((p : ℤ) - i) = rimView p i := fun {p i} h => by
    simpa using rim_arcs (p := p) (i := i) (by omega) (by omega)
  exact ((Alike.up (D.sub _ hp _ hi) hi (h.mono fun j hj => by simp only; omega)).append
    (.up (D.const 0) (D.sub _ hp _ hi) (.of_forall fun j => ⟨le_rfl, le_rfl⟩))).congr (h.mono fun j hj => key hj.1) (h.mono fun j hj => key hj.2)

/-- **The frame at the start.** -/
theorem frame_alike (D : Duo T) {V V' : ℕ → List ℕ} (hV : Alike T V V') {s s' t t' : ℕ → ℕ} (hs : (fun j => (s j : ℤ), fun j => (s' j : ℤ)) ∈ T)
    (ht : (fun j => (t j : ℤ), fun j => (t' j : ℤ)) ∈ T) (h : ∀ᶠ j in atTop, (s j < (V j).length ∧ t j < (V j).length) ∧ s' j < (V' j).length ∧ t' j < (V' j).length) :
    Frames T (fun j => frameAt (V j) (s j) (t j)) fun j => frameAt (V' j) (s' j) (t' j) := by
  have hrot : Alike T (fun j => (V j).drop (t j) ++ (V j).take (t j)) fun j => (V' j).drop (t' j) ++ (V' j).take (t' j) := by
    simpa using (hV.drop D ht).append (hV.take D ht)
  have rot : ∀ {V : List ℕ} {t : ℕ}, t < V.length → V.drop t ++ V.take t = V.rotate (t % V.length) := fun {V t} h => by
    rw [Nat.mod_eq_of_lt h, List.rotate_eq_drop_append_take h.le]
  -- the place of the source, counted from the target
  obtain ⟨z, z', hz, hz1⟩ : ∃ z z' : ℕ → ℤ, (z, z') ∈ T ∧ ∀ᶠ j in atTop,
      z j = ((s j + (V j).length - t j % (V j).length) % (V j).length : ℕ) ∧ z' j = ((s' j + (V' j).length - t' j % (V' j).length) % (V' j).length : ℕ) := by
    rcases D.order ht hs with ho | ho
    · refine ⟨_, _, D.sub _ hs _ ht, (ho.and h).mono fun j hj => ?_⟩
      simp only at hj ⊢
      constructor
      · rw [Nat.mod_eq_of_lt hj.2.1.2, show s j + (V j).length - t j = (s j - t j) + (V j).length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt hj.2.2.2, show s' j + (V' j).length - t' j = (s' j - t' j) + (V' j).length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · refine ⟨_, _, D.sub _ (D.add hs (hV.length D)) _ ht, (ho.and h).mono fun j hj => ?_⟩
      simp only at hj ⊢
      constructor
      · rw [Nat.mod_eq_of_lt hj.2.1.2, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt hj.2.2.2, Nat.mod_eq_of_lt (by omega)]; omega
  intro sd
  cases sd with
  | left =>
    refine ((hrot.drop D (D.shift hz 1)).reverse).congr ?_ ?_
    · filter_upwards [h, hz1] with j h1 h2
      change _ = (((V j).rotate _).drop _).reverse
      rw [rot h1.1.2, h2.1]; congr 2
    · filter_upwards [h, hz1] with j h1 h2
      change _ = (((V' j).rotate _).drop _).reverse
      rw [rot h1.2.2, h2.2]; congr 2
  | right =>
    refine ((hrot.take D hz).drop D (D.const 1)).congr ?_ ?_
    · filter_upwards [h, hz1] with j h1 h2
      change _ = (((V j).rotate _).take _).drop _
      rw [rot h1.1.2, h2.1]; rfl
    · filter_upwards [h, hz1] with j h1 h2
      change _ = (((V' j).rotate _).take _).drop _
      rw [rot h1.2.2, h2.2]; rfl

/-- **The boundary of the disk which a bridge cuts off.** -/
theorem cut_alike (D : Duo T) {F F' : ℕ → SlotFrame} (hF : Frames T F F') (s : F14.Side) {n n' : ℕ → ℕ} (hn : (fun j => (n j : ℤ), fun j => (n' j : ℤ)) ∈ T) :
    Alike T (fun j => cutView (F j) s (n j)) fun j => cutView (F' j) s (n' j) := by
  cases s with
  | left =>
    exact ((hF .left).reverse.take D hn).congr (.of_forall fun j => by simp only [Int.toNat_natCast]; rfl) (.of_forall fun j => by simp only [Int.toNat_natCast]; rfl)
  | right =>
    have key : ∀ (l : List ℕ) (n : ℕ), l.drop ((l.length : ℤ) - n).toNat = l.drop (l.length - n) := fun l n => by congr 1; omega
    exact ((hF .right).drop D (D.sub _ ((hF .right).length D) _ hn)).congr (.of_forall fun j => key _ _) (.of_forall fun j => key _ _)

theorem cut_length {w : SlotFrame} {s : F14.Side} {n : ℕ} (h : n ≤ (w.sideList s).length) : (cutView w s n).length = n := by
  cases s <;> simp only [SlotFrame.sideList] at h <;> simp [cutView] <;> omega

end CriticalFK.P1987
