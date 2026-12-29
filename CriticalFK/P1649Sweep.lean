import CriticalFK.P1649Read
import CriticalFK.P1649Tops

/-! P1649: the interfaces of a sweep and of a terminal are intervals of the sides. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

section finite
variable {x : PalmSample} {n : S12.Address} {l t u : ℕ} {s : F14.Side}

theorem Reads.left {L M : List ℕ} {N : ℕ} {R : ℤ → ℕ → Prop} (H : Reads (L ++ M) 0 N R) : Reads L 0 L.length R :=
  ⟨by simp, fun k w hw => H.2 k w (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1]; exact hw)⟩

/-- A side with the active slot, without the target. -/
theorem side_reads (s : F14.Side) {z} (hz : mosaicState x n l = some z) :
    Reads (z.frame.active :: (z.frame.sideList s).reverse) 0 ((sideLen x n l s + 1 : ℕ) : ℤ) (Dep x n l s) := by
  have := (dep_reads s hz).left
  rwa [List.length_cons, List.length_reverse, ← sideLen_eq hz s] at this

/-- **What a later state has lost of a side.** -/
theorem lost_reads (H : Alive x n) (htu : t < u) (s : F14.Side) {z w} (hz : mosaicState x n t = some z) (hw : mosaicState x n u = some w)
    {T : ℕ} (hT : T = if Top x n t u s then 1 else 0) :
    Reads ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ w.disk.boundary)) (0 : ℕ)
      ((sideLen x n t s + 1 - (P965.low x n t u s + T) : ℕ) : ℤ) (Dep x n t s) := by
  refine (side_reads s hz).filter _ _ _ (Nat.zero_le _) (by omega) fun k v hk hv => ?_
  have hb : v ∈ w.disk.boundary ↔ Bd x n u v := ⟨fun h => ⟨w, hw, h⟩, fun ⟨w', h1, h2⟩ => by cases hw.symm.trans h1; exact h2⟩
  have hlow : P965.low x n t u s ≤ sideLen x n t s := low_le le_rfl htu.le s
  rw [decide_eq_true_iff, hb]
  rcases hv with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
  · refine iff_of_true (h.gone H htu) ⟨Nat.zero_le _, ?_⟩
    split at hT
    · next h1 => have := h1.low H htu; have := h1.lt; omega
    · omega
  · omega
  · obtain ⟨h1, h2⟩ := h.later H htu ⟨w, hw⟩
    rw [h1]
    split at hT
    · next h3 =>
      have h4 := h3.low H htu
      obtain ⟨v', h5, h6⟩ := h3
      constructor
      · intro h7
        refine ⟨Nat.zero_le _, ?_⟩
        by_contra h8
        have h9 : g = P965.low x n t u s := by
          by_contra h10; exact h7 (.inl (by omega))
        rw [h9, h4] at h
        exact h7 (.inr (h.val h6 ▸ h5))
      · rintro ⟨-, h7⟩ (h8 | h8)
        · omega
        · have := h2 h8; omega
    · next h3 =>
      have h4 : ¬ IsA x n u v := fun h5 => h3 ⟨v, h5, (h2 h5).1 ▸ h⟩
      simp only [h4, or_false]; omega

/-- **What is new on a side since an earlier state.** -/
theorem new_reads (H : Alive x n) (htu : t < u) (s : F14.Side) {z w} (hz : mosaicState x n t = some z) (hw : mosaicState x n u = some w)
    {T : ℕ} (hT : T = if ∃ s', Top x n t u s' then 1 else 0) :
    Reads ((w.frame.active :: (w.frame.sideList s).reverse).filter fun a => decide (a ∉ z.disk.boundary)) (T : ℕ)
      ((sideLen x n u s + 1 - P965.low x n t u s : ℕ) : ℤ) (Dep x n u s) := by
  have hlow : P965.low x n t u s ≤ sideLen x n u s := low_le htu.le le_rfl s
  refine (side_reads s hw).filter _ _ _ (by split at hT <;> omega) (by omega) fun k v hk hv => ?_
  have hb : v ∈ z.disk.boundary ↔ Bd x n t v := ⟨fun h => ⟨z, hz, h⟩, fun ⟨w', h1, h2⟩ => by cases hz.symm.trans h1; exact h2⟩
  rw [decide_eq_true_iff, hb]
  rcases hv with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
  · have h1 : Bd x n t v ↔ ∃ s', Top x n t u s' := ⟨fun h2 => (h.old H htu h2).imp fun s' h3 => ⟨v, h, h3⟩, fun ⟨s', v', h3, h4⟩ => by
      rw [h.val h3]; exact h4.bd H⟩
    rw [h1]
    split at hT
    · next h2 => exact iff_of_false (not_not.2 h2) (by omega)
    · next h2 => exact iff_of_true h2 (by omega)
  · omega
  · have := h.len
    rw [(h.old H htu.le ⟨z, hz⟩).1]
    split at hT <;> omega
end finite

variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {t u : MosaicTime}

theorem ite_const {q : ℕ → Prop} (hq : Settles q) : ∃ T : ℕ, T ≤ 1 ∧ ∀ᶠ j in atTop, T = if q j then 1 else 0 := by
  rcases hq with h | h
  · exact ⟨1, le_rfl, h.mono fun j h => by rw [ite_eq_left h]⟩
  · exact ⟨0, zero_le_one, h.mono fun j h => by rw [ite_eq_right h]⟩

/-- **The input of a sweep.** -/
theorem Good.lost (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (hu : IsCut h n u) (hlt : ∀ᶠ j in atTop, stp X P h m n t j < stp X P h m n u j)
    (s : F14.Side) {I : ℕ → List ℕ} (hI : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp X P h m n t j) = some z → mosaicState (X j) n (stp X P h m n u j) = some w →
      I j = (z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ w.disk.boundary)) : Good X P h m N I := by
  obtain ⟨T, hT1, hT⟩ := ite_const (C.tops n hn t u ht hu hlt s)
  have hs := C.side hn ht s
  have hl := C.low hn ht hu (hlt.mono fun j h => h.le) s
  have key : ∀ᶠ j in atTop, P965.low (X j) n (stp X P h m n t j) (stp X P h m n u j) s + T ≤ sideLen (X j) n (stp X P h m n t j) s := by
    filter_upwards [hT, hlt, C.state hn ht] with j h1 h2 ⟨h3, _⟩
    have h4 := low_le (x := X j) (n := n) le_rfl h2.le s
    split at h1
    · next h5 => have h5 : Top _ _ _ _ _ := h5; have := h5.low h3 h2; have := h5.lt; omega
    · omega
  refine Good.side C hn ht s (A := fun _ => ((0 : ℕ) : ℤ))
    (B := fun j => ((sideLen (X j) n (stp X P h m n t j) s + 1 - (P965.low (X j) n (stp X P h m n t j) (stp X P h m n u j) s + T) : ℕ) : ℤ))
    (hs.congr (.of_forall fun j => by simp)) ((hl.add (T - 1)).congr ?_) ?_ ?_
  · filter_upwards [key] with j h1; omega
  · exact .of_forall fun j => ⟨by simp, by omega⟩
  · filter_upwards [hT, hlt, hI, C.state hn ht, C.state hn hu] with j h1 h2 h3 ⟨h4, z, hz⟩ ⟨_, w, hw⟩
    rw [h3 z w hz hw]
    exact lost_reads h4 h2 s hz hw h1

/-- **The output of a sweep.** -/
theorem Good.fresh (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (hu : IsCut h n u) (hlt : ∀ᶠ j in atTop, stp X P h m n t j < stp X P h m n u j)
    (s : F14.Side) {I : ℕ → List ℕ} (hI : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp X P h m n t j) = some z → mosaicState (X j) n (stp X P h m n u j) = some w →
      I j = (w.frame.active :: (w.frame.sideList s).reverse).filter fun a => decide (a ∉ z.disk.boundary)) : Good X P h m N I := by
  have hq : Settles fun j => ∃ s', Top (X j) n (stp X P h m n t j) (stp X P h m n u j) s' :=
    ((C.tops n hn t u ht hu hlt .left).or (C.tops n hn t u ht hu hlt .right)).congr (.of_forall fun j => by
      constructor
      · rintro ⟨s', h⟩; cases s' with
        | left => exact .inl h
        | right => exact .inr h
      · rintro (h | h); exacts [⟨_, h⟩, ⟨_, h⟩])
  obtain ⟨T, hT1, hT⟩ := ite_const hq
  have hs := C.side hn hu s
  have hl := C.low hn ht hu (hlt.mono fun j h => h.le) s
  refine Good.side C hn hu s (A := fun _ => (T : ℤ))
    (B := fun j => ((sideLen (X j) n (stp X P h m n u j) s + 1 - P965.low (X j) n (stp X P h m n t j) (stp X P h m n u j) s : ℕ) : ℤ))
    ((hs.add (-T)).congr (.of_forall fun j => by ring)) ((hl.add (-1)).congr ?_) ?_ ?_
  · filter_upwards [hlt] with j h2
    have h4 := low_le (x := X j) (n := n) h2.le le_rfl s
    omega
  · exact .of_forall fun j => ⟨by simp, by omega⟩
  · filter_upwards [hT, hlt, hI, C.state hn ht, C.state hn hu] with j h1 h2 h3 ⟨h4, z, hz⟩ ⟨_, w, hw⟩
    rw [h3 z w hz hw]
    exact new_reads h4 h2 s hz hw h1

/-- **The two sides of a terminal.** -/
theorem Good.stop (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (s : F14.Side) (g : Bool) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp X P h m n t j) = some z →
      I j = (z.frame.active :: (z.frame.sideList s).reverse) ++ if g then [z.frame.target] else []) : Good X P h m N I := by
  have hs := C.side hn ht s
  refine Good.side C hn ht s (A := fun _ => 0) (B := fun j => ((sideLen (X j) n (stp X P h m n t j) s + (if g then 2 else 1) : ℕ) : ℤ))
    (hs.congr (.of_forall fun j => by simp)) ((Hgt.const (if g then -2 else -1)).congr (.of_forall fun j => by cases g <;> simp))
    (.of_forall fun j => ⟨le_rfl, by cases g <;> simp⟩) ?_
  filter_upwards [hI, C.state hn ht] with j h3 ⟨h4, z, hz⟩
  rw [h3 z hz]
  cases g with
  | true => exact dep_reads s hz
  | false => rw [ite_eq_right (by simp), List.append_nil]; exact side_reads s hz

/-- Labels of a filtered side. -/
theorem fst_filter (b : SlotFrame) (s : F14.Side) (L : List ℕ) : ((sideLabels b s).filter fun a => a.1 ∉ L).map Prod.fst =
    (b.active :: (b.sideList s).reverse).filter fun a => decide (a ∉ L) := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 (b.active :: (b.sideList s).reverse), List.filter_map]
  rfl

end CriticalFK.P1649
