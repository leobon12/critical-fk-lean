import CriticalFK.P1980Views
import CriticalFK.P480Run

/-! P1980: the filling of a caller with prescribed steps, built from the last step to the first, and the first state of its route. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1980
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595 P1893

theorem survivor_lengths {w : SlotFrame} {a : Step} (h : (lengthStep w.lengths a).isSome) :
    lengthStep w.lengths a = some (survivor w a).lengths := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  have hp := P480.step_perimeter hc
  rw [hc]
  obtain ⟨t, ac, l, r⟩ := w
  congr 1
  cases a with
  | bridge s j =>
    simp only [lengthStep] at hc
    split_ifs at hc
    cases hc
    dsimp only at hp
    cases s <;> simp only [SlotFrame.lengths, SideLengths.get] at hp <;>
      simp only [SlotFrame.lengths, SideLengths.get, SideLengths.set, survivor, SlotFrame.sideList, SlotFrame.replace, List.length_take,
        SideLengths.mk.injEq, true_and, and_true] <;> omega
  | face s runs =>
    simp only [lengthStep] at hc
    split_ifs at hc
    cases hc
    dsimp only at hp
    cases s <;> simp only [SlotFrame.lengths, SideLengths.get] at hp <;> simp only [survivor] <;> split_ifs with h2 <;>
      simp only [SlotFrame.lengths, SideLengths.get, SideLengths.set, SlotFrame.sideList, SlotFrame.replace, List.length_dropLast,
        List.length_append, List.length_replicate, SideLengths.mk.injEq, true_and, and_true] <;> omega

/-- Any admissible steps with any fillings of the right perimeters occur. -/
theorem frun_build (w : List Step) : ∀ (fs : List Filling) (F : ℕ → SideLengths) (Z : Filling), fs.length = w.length →
    (∀ (t : ℕ) (a : Step), w[t]? = some a → lengthStep (F t) a = some (F (t+1))) → (∀ (t : ℕ) (a : Step) (D : Filling), w[t]? = some a → fs[t]? = some D → D.1 = a.child) →
    Z.1 = (F w.length).perimeter → ∃ E : Filling, E.1 = (F 0).perimeter ∧ P480.FRun E (F 0) w (fs ++ [Z]) := by
  induction w with
  | nil =>
    intro fs F Z h1 _ _ hZ
    obtain rfl := List.eq_nil_of_length_eq_zero h1
    exact ⟨Z, hZ, .stop _ _ hZ⟩
  | cons a w ih =>
    intro fs F Z h1 h2 h3 hZ
    cases fs with
    | nil => simp at h1
    | cons D fs =>
      obtain ⟨E, g1, g2⟩ := ih fs (fun t => F (t+1)) Z (by simpa using h1) (fun t b hb => h2 (t+1) b (by simpa using hb))
        (fun t b D hb hD => h3 (t+1) b D (by simpa using hb) (by simpa using hD)) hZ
      have g3 := h2 0 a rfl
      obtain ⟨A, g4, g5⟩ := P480.fatt_exists g3 D E (h3 0 a D rfl rfl) g1
      exact ⟨A, g4, .step A _ _ a w _ D E g4 g3 g5 g2⟩

theorem frun_short {E : Filling} {b w l} (h : P480.FRun E b w l) : w.length ≤ Fintype.card (DiskDart E.2) := by
  induction h with
  | stop => simp
  | step D b c a w l C E hD hc hA hr ih => have := hA.smaller; simp only [List.length_cons]; omega

theorem frame_perimeter (l : List ℕ) {s t : ℕ} (hs : s < l.length) (ht : t < l.length) (h : s ≠ t) :
    (frameAt l s t).lengths.perimeter = l.length := by
  have h1 : t % l.length = t := Nat.mod_eq_of_lt ht
  have h2 : 0 < (s + l.length - t) % l.length ∧ (s + l.length - t) % l.length < l.length := by
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    rcases lt_or_gt_of_ne h with hh | hh
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show s + l.length - t = (s - t) + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [frameAt, SlotFrame.lengths, SideLengths.perimeter, h1, List.length_reverse, List.length_drop, List.length_take, List.length_rotate]
  omega

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The first state. -/
theorem first_valid {D : EmbeddedDisk M} (hD : Function.Injective D.dart) {s t : ℕ} (hs : s < D.boundary.length)
    (ht : t < D.boundary.length) (h : s ≠ t) : (PeelState.mk D (frameAt D.boundary s t)).Valid :=
  ⟨hD, frameAt_valid _ (boundary_nodup _ hD) hs ht h, _, frameAt_reverse _ hs ht h⟩

theorem first_rooted {D : EmbeddedDisk M} {s t : ℕ} (hs : s < D.boundary.length) {E : Filling} {r : DiskDart E.2 ≃ DiskDart D.filling.2}
    (hr : S48.IsReroot E D.filling s r) : Rooted (PeelState.mk D (frameAt D.boundary s t)) E r := by
  refine ⟨⟨s, hr⟩, ?_⟩
  change (atRoot D E r).boundary[0]? = some (frameAt D.boundary s t).active
  rw [atRoot_boundary _ hr, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hs, frameAt_active _ hs, List.getElem?_eq_getElem hs]
  rfl

theorem darts_fuel {k : ℕ} {y : ST1.Sample (ST4.size k)} {D : EmbeddedDisk (ST1.representative y.1)} (hD : Function.Injective D.dart)
    {E : Filling} (r : DiskDart E.2 ≃ DiskDart D.filling.2) : Fintype.card (DiskDart E.2) ≤ 6 * (k+1) + 1 := by
  have hc := Fintype.card_le_of_injective D.dart hD
  rw [P70.tutteSide_card (ST1.representative y.1), ← Fintype.card_congr r] at hc
  exact hc.trans (Nat.le_succ _)

end CriticalFK.P1980
