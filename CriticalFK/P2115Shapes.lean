import CriticalFK.P2115Reads
import CriticalFK.P1649Jump

/-! P2115: the shapes of the interfaces of sweeps, terminals and jumps. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd rim_of_bd rimZ_iff)

variable {W : World} {n : W.ι → S12.Address} {t u : W.ι → ℕ} {v v' : W.ι → ℕ}

theorem ite_const {ι : Type} {F : Filter ι} {q : ι → Prop} (h : Settles F q) : ∃ T : ℕ, T ≤ 1 ∧ ∀ᶠ j in F, T = if q j then 1 else 0 := by
  rcases h with h | h
  · exact ⟨1, le_rfl, h.mono fun j h => by rw [ite_eq_left h]⟩
  · exact ⟨0, zero_le_one, h.mono fun j h => by rw [ite_eq_right h]⟩

/-- **The input of a sweep.** -/
theorem Good.lost (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (hu : W.Cut n u) (hlt : ∀ᶠ j in W.F, t j < u j)
    (s : F14.Side) {I : W.ι → List ℕ} (hI : ∀ᶠ j in W.F, ∀ z w, mosaicState (W.x j) (n j) (t j) = some z → mosaicState (W.x j) (n j) (u j) = some w →
      I j = (z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ w.disk.boundary)) : Good W I := by
  obtain ⟨T, hT1, hT⟩ := ite_const (C.tops n hn t u ht hu hlt s)
  have hs := C.hp_side hn ht s
  have hl := (C.hp_low (s := s) hn ht hu (hlt.mono fun _ h => h.le)).1
  have key : ∀ᶠ j in W.F, P965.low (W.x j) (n j) (t j) (u j) s + T ≤ sideLen (W.x j) (n j) (t j) s := by
    filter_upwards [hT, hlt, C.state hn ht] with j h1 h2 ⟨h3, _⟩
    have h4 := low_le (x := W.x j) (n := n j) le_rfl h2.le s
    split at h1
    · next h5 => have h5 : Top _ _ _ _ _ := h5; have := h5.low h3 h2; have := h5.lt; omega
    · omega
  refine Good.side C hn ht s (A := fun _ => ((0 : ℕ) : ℤ))
    (B := fun j => ((sideLen (W.x j) (n j) (t j) s + 1 - (P965.low (W.x j) (n j) (t j) (u j) s + T) : ℕ) : ℤ))
    (C.hp_congr hs (.of_forall fun j => by simp)) (C.hp_congr (C.hp_add hl (T - 1)) ?_) ?_ ?_
  · filter_upwards [key] with j h1; omega
  · exact .of_forall fun j => ⟨by simp, by omega⟩
  · filter_upwards [hT, hlt, hI, C.state hn ht, C.state hn hu] with j h1 h2 h3 ⟨h4, z, hz⟩ ⟨_, w, hw⟩
    rw [h3 z w hz hw]
    exact lost_reads h4 h2 s hz hw h1

/-- **The output of a sweep.** -/
theorem Good.fresh (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (hu : W.Cut n u) (hlt : ∀ᶠ j in W.F, t j < u j)
    (s : F14.Side) {I : W.ι → List ℕ} (hI : ∀ᶠ j in W.F, ∀ z w, mosaicState (W.x j) (n j) (t j) = some z → mosaicState (W.x j) (n j) (u j) = some w →
      I j = (w.frame.active :: (w.frame.sideList s).reverse).filter fun a => decide (a ∉ z.disk.boundary)) : Good W I := by
  have hq : Settles W.F fun j => ∃ s', Top (W.x j) (n j) (t j) (u j) s' :=
    ((C.tops n hn t u ht hu hlt .left).or (C.tops n hn t u ht hu hlt .right)).congr (.of_forall fun j => by
      constructor
      · rintro ⟨s', h⟩; cases s' with
        | left => exact .inl h
        | right => exact .inr h
      · rintro (h | h); exacts [⟨_, h⟩, ⟨_, h⟩])
  obtain ⟨T, hT1, hT⟩ := ite_const hq
  have hs := C.hp_side hn hu s
  have hl := (C.hp_low (s := s) hn ht hu (hlt.mono fun _ h => h.le)).2
  refine Good.side C hn hu s (A := fun _ => (T : ℤ))
    (B := fun j => ((sideLen (W.x j) (n j) (u j) s + 1 - P965.low (W.x j) (n j) (t j) (u j) s : ℕ) : ℤ))
    (C.hp_add hs (-T)) (C.hp_congr (C.hp_add hl (-1)) ?_) ?_ ?_
  · filter_upwards [hlt] with j h2
    have h4 := low_le (x := W.x j) (n := n j) h2.le le_rfl s
    omega
  · exact .of_forall fun j => ⟨by simp, by omega⟩
  · filter_upwards [hT, hlt, hI, C.state hn ht, C.state hn hu] with j h1 h2 h3 ⟨h4, z, hz⟩ ⟨_, w, hw⟩
    rw [h3 z w hz hw]
    exact new_reads h4 h2 s hz hw h1

/-- **The two sides of a terminal.** -/
theorem Good.stop (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (s : F14.Side) (g : Bool) {I : W.ι → List ℕ}
    (hI : ∀ᶠ j in W.F, ∀ z, mosaicState (W.x j) (n j) (t j) = some z →
      I j = (z.frame.active :: (z.frame.sideList s).reverse) ++ if g then [z.frame.target] else []) : Good W I := by
  have hs := C.hp_side hn ht s
  refine Good.side C hn ht s (A := fun _ => 0) (B := fun j => ((sideLen (W.x j) (n j) (t j) s + (if g then 2 else 1) : ℕ) : ℤ))
    (C.hp_congr hs (.of_forall fun j => by simp)) (C.hp_congr (C.hp_const hn ht (-(if g then 2 else 1))) (.of_forall fun j => by cases g <;> simp))
    (.of_forall fun j => ⟨le_rfl, by cases g <;> simp⟩) ?_
  filter_upwards [hI, C.state hn ht] with j h3 ⟨h4, z, hz⟩
  rw [h3 z hz]
  cases g with
  | true => exact dep_reads s hz
  | false => rw [ite_eq_right (by simp), List.append_nil]; exact side_reads s hz

theorem Good.active (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) {I : W.ι → List ℕ}
    (hI : ∀ᶠ j in W.F, ∀ z, mosaicState (W.x j) (n j) (t j) = some z → I j = [z.frame.active]) : Good W I := by
  refine Good.side C hn ht .left (A := fun _ => 0) (B := fun _ => 1) (C.hp_congr (C.hp_side hn ht .left) (.of_forall fun j => by simp)) (C.hp_congr (C.hp_add (C.hp_side hn ht .left) (-1)) (.of_forall fun j => by ring))
    (.of_forall fun j => ⟨le_rfl, by omega⟩) ?_
  filter_upwards [hI, C.state hn ht] with j h3 ⟨h4, z, hz⟩
  rw [h3 z hz]
  exact Reads.left (M := (z.frame.sideList .left).reverse) (side_reads .left hz)

/-- The active slot and one more slot of a side. -/
theorem Good.two (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (s : F14.Side) {y : W.ι → ℤ} (hy : W.HP n s t y) {I : W.ι → List ℕ}
    (hI : ∀ᶠ j in W.F, ∀ z, mosaicState (W.x j) (n j) (t j) = some z → ∃ (g : ℕ) (v : ℕ), (g : ℤ) = y j ∧ (z.frame.sideList s)[g]? = some v ∧
      I j = [z.frame.active, v]) : Good W I := by
  have ev : ∀ᶠ j in W.F, ∃ a v, IsA (W.x j) (n j) (t j) a ∧ (∃ g : ℕ, (g : ℤ) = y j ∧ On (W.x j) (n j) (t j) s g v) ∧ I j = [a, v] := by
    filter_upwards [hI, C.state hn ht] with j h1 ⟨_, z, hz⟩
    obtain ⟨g, v, h2, h3, h4⟩ := h1 z hz
    exact ⟨_, v, ⟨z, hz, rfl⟩, ⟨g, h2, z, hz, h3⟩, h4⟩
  obtain ⟨a, ev⟩ := ev.choice
  obtain ⟨v, ev⟩ := ev.choice
  have st := C.state hn ht
  have ta : Tame W a := ⟨n, .inl ⟨hn, Own.of_home C hn ht (.inr (.inl (ev.mono fun j h => h.1))) (by filter_upwards [ev, st] with j h1 ⟨h2, _⟩; exact h1.1.bd h2)⟩⟩
  have tv : Tame W v := ⟨n, .inl ⟨hn, Own.of_home C hn ht (.inr (.inr (.inr ⟨s, y, hy, ev.mono fun j h => h.2.1⟩)))
    (by filter_upwards [ev, st] with j h1 ⟨h2, _⟩; obtain ⟨g, _, h3⟩ := h1.2.1; exact h3.bd h2)⟩⟩
  refine (Good.pair C ta tv ?_).congr (ev.mono fun j h => h.2.2)
  filter_upwards [ev, st] with j h1 ⟨h2, _⟩ e
  obtain ⟨g, _, h3⟩ := h1.2.1
  exact h3.not_a h2 (e ▸ h1.1)

end CriticalFK.P2115
