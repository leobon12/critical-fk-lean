import CriticalFK.P1989Reads
import CriticalFK.P1649Jump

/-! P1989: the shapes of the interfaces of sweeps, terminals and jumps. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address} {t u : MosaicTime} {v v' : ℕ → ℕ}

/-- **The input of a sweep.** -/
theorem Good.lost (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (hu : IsCut c.key.requests n u) (hlt : ∀ᶠ j in atTop, stp c Q M X n t j < stp c Q M X n u j)
    (s : F14.Side) {I : ℕ → List ℕ} (hI : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp c Q M X n t j) = some z → mosaicState (X j) n (stp c Q M X n u j) = some w →
      I j = (z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ w.disk.boundary)) : Good c Q M X I := by
  obtain ⟨T, hT1, hT⟩ := ite_const (C.tops n hn t u ht hu hlt s)
  have hs := seen_side (Q := Q) (M := M) (X := X) hn ht s
  have hl := seen_low (Q := Q) (M := M) (X := X) hn ht hu s
  have key : ∀ᶠ j in atTop, P965.low (X j) n (stp c Q M X n t j) (stp c Q M X n u j) s + T ≤ sideLen (X j) n (stp c Q M X n t j) s := by
    filter_upwards [hT, hlt, C.state hn ht] with j h1 h2 ⟨h3, _⟩
    have h4 := low_le (x := X j) (n := n) le_rfl h2.le s
    split at h1
    · next h5 => have h5 : Top _ _ _ _ _ := h5; have := h5.low h3 h2; have := h5.lt; omega
    · omega
  refine Good.side C hn ht s (A := fun _ => ((0 : ℕ) : ℤ))
    (B := fun j => ((sideLen (X j) n (stp c Q M X n t j) s + 1 - (P965.low (X j) n (stp c Q M X n t j) (stp c Q M X n u j) s + T) : ℕ) : ℤ))
    (.const n _) (seen_of (seen_add (hs.sub hl) (1 - T)) ?_) ?_ ?_
  · filter_upwards [key] with j h1; omega
  · exact .of_forall fun j => ⟨by simp, by omega⟩
  · filter_upwards [hT, hlt, hI, C.state hn ht, C.state hn hu] with j h1 h2 h3 ⟨h4, z, hz⟩ ⟨_, w, hw⟩
    rw [h3 z w hz hw]
    exact lost_reads h4 h2 s hz hw h1

/-- **The output of a sweep.** -/
theorem Good.fresh (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (hu : IsCut c.key.requests n u) (hlt : ∀ᶠ j in atTop, stp c Q M X n t j < stp c Q M X n u j)
    (s : F14.Side) {I : ℕ → List ℕ} (hI : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp c Q M X n t j) = some z → mosaicState (X j) n (stp c Q M X n u j) = some w →
      I j = (w.frame.active :: (w.frame.sideList s).reverse).filter fun a => decide (a ∉ z.disk.boundary)) : Good c Q M X I := by
  have hq : Settles fun j => ∃ s', Top (X j) n (stp c Q M X n t j) (stp c Q M X n u j) s' :=
    ((C.tops n hn t u ht hu hlt .left).or (C.tops n hn t u ht hu hlt .right)).congr (.of_forall fun j => by
      constructor
      · rintro ⟨s', h⟩; cases s' with
        | left => exact .inl h
        | right => exact .inr h
      · rintro (h | h); exacts [⟨_, h⟩, ⟨_, h⟩])
  obtain ⟨T, hT1, hT⟩ := ite_const hq
  have hs := seen_side (Q := Q) (M := M) (X := X) hn hu s
  have hl := seen_low (Q := Q) (M := M) (X := X) hn ht hu s
  refine Good.side C hn hu s (A := fun _ => (T : ℤ))
    (B := fun j => ((sideLen (X j) n (stp c Q M X n u j) s + 1 - P965.low (X j) n (stp c Q M X n t j) (stp c Q M X n u j) s : ℕ) : ℤ))
    (.const n _) (seen_of (seen_add (hs.sub hl) 1) ?_) ?_ ?_
  · filter_upwards [hlt] with j h2
    have h4 := low_le (x := X j) (n := n) h2.le le_rfl s
    omega
  · exact .of_forall fun j => ⟨by simp, by omega⟩
  · filter_upwards [hT, hlt, hI, C.state hn ht, C.state hn hu] with j h1 h2 h3 ⟨h4, z, hz⟩ ⟨_, w, hw⟩
    rw [h3 z w hz hw]
    exact new_reads h4 h2 s hz hw h1

/-- **The two sides of a terminal.** -/
theorem Good.stop (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (s : F14.Side) (g : Bool) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp c Q M X n t j) = some z →
      I j = (z.frame.active :: (z.frame.sideList s).reverse) ++ if g then [z.frame.target] else []) : Good c Q M X I := by
  have hs := seen_side (Q := Q) (M := M) (X := X) hn ht s
  refine Good.side C hn ht s (A := fun _ => 0) (B := fun j => ((sideLen (X j) n (stp c Q M X n t j) s + (if g then 2 else 1) : ℕ) : ℤ))
    (.const n _) (seen_of (seen_add hs (if g then 2 else 1)) (.of_forall fun j => by cases g <;> simp))
    (.of_forall fun j => ⟨le_rfl, by cases g <;> simp⟩) ?_
  filter_upwards [hI, C.state hn ht] with j h3 ⟨h4, z, hz⟩
  rw [h3 z hz]
  cases g with
  | true => exact dep_reads s hz
  | false => rw [ite_eq_right (by simp), List.append_nil]; exact side_reads s hz

theorem Good.active (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp c Q M X n t j) = some z → I j = [z.frame.active]) : Good c Q M X I := by
  refine Good.side C hn ht .left (A := fun _ => 0) (B := fun _ => 1) (.const n _) (.const n _)
    (.of_forall fun j => ⟨le_rfl, by omega⟩) ?_
  filter_upwards [hI, C.state hn ht] with j h3 ⟨h4, z, hz⟩
  rw [h3 z hz]
  exact Reads.left (M := (z.frame.sideList .left).reverse) (side_reads .left hz)

/-- The active slot and one more slot of a side. -/
theorem Good.two (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (s : F14.Side) {y : ℕ → ℤ} (hy : Seen c Q M X n y) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp c Q M X n t j) = some z → ∃ (g : ℕ) (v : ℕ), (g : ℤ) = y j ∧ (z.frame.sideList s)[g]? = some v ∧
      I j = [z.frame.active, v]) : Good c Q M X I := by
  have ev : ∀ᶠ j in atTop, ∃ a v, IsA (X j) n (stp c Q M X n t j) a ∧ (∃ g : ℕ, (g : ℤ) = y j ∧ On (X j) n (stp c Q M X n t j) s g v) ∧ I j = [a, v] := by
    filter_upwards [hI, C.state hn ht] with j h1 ⟨_, z, hz⟩
    obtain ⟨g, v, h2, h3, h4⟩ := h1 z hz
    exact ⟨_, v, ⟨z, hz, rfl⟩, ⟨g, h2, z, hz, h3⟩, h4⟩
  obtain ⟨a, ev⟩ := ev.choice
  obtain ⟨v, ev⟩ := ev.choice
  have st := C.state hn ht
  have ta : Tame c Q M X a := ⟨n, .inl ⟨hn, Own.of_home C hn ht (.inr (.inl (ev.mono fun j h => h.1))) (by filter_upwards [ev, st] with j h1 ⟨h2, _⟩; exact h1.1.bd h2)⟩⟩
  have tv : Tame c Q M X v := ⟨n, .inl ⟨hn, Own.of_home C hn ht (.inr (.inr (.inr ⟨s, y, hy, ev.mono fun j h => h.2.1⟩)))
    (by filter_upwards [ev, st] with j h1 ⟨h2, _⟩; obtain ⟨g, _, h3⟩ := h1.2.1; exact h3.bd h2)⟩⟩
  refine (Good.pair C ta tv ?_).congr (ev.mono fun j h => h.2.2)
  filter_upwards [ev, st] with j h1 ⟨h2, _⟩ e
  obtain ⟨g, _, h3⟩ := h1.2.1
  exact h3.not_a h2 (e ▸ h1.1)

end CriticalFK.P1989
