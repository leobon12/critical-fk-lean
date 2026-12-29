import CriticalFK.P480Join
import CriticalFK.P480Runs

/-! P480: one step of the peeling on fillings (without the dart injections). -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P480
open Equiv ST1 S03 P84 S48 F14

def FAttach (D : S08.Filling) (a : Step) (C E : S08.Filling) : Prop :=
  ∃ C' E' : Piece D, C'.filling = C ∧ E'.filling = E ∧ Attach D a C' E'

theorem fatt_left (D C E : S08.Filling) (j : ℕ) : FAttach D (.bridge .left j) C E ↔ C.1 = j ∧
    ∃ E₀, Rer (newRoot E₀.1 (.bridge .left j)) E E₀ ∧ C.1 + E₀.1 + 2 = D.1 ∧ BrJ D C E₀ := by
  constructor
  · rintro ⟨C', E', rfl, rfl, h1, E₀, r, e, h2, h3, h4, -⟩
    exact ⟨h1, E₀, ⟨r, h2⟩, h3, e, h4⟩
  · rintro ⟨h1, E₀, ⟨r, h2⟩, h3, e, h4⟩
    exact ⟨⟨C, fun a => e (.inl (.inl a))⟩, ⟨E, fun a => e (.inl (.inr (r a)))⟩, rfl, rfl,
      h1, E₀, r, e, h2, h3, h4, fun _ => rfl, fun _ => rfl⟩

theorem fatt_right (D C E : S08.Filling) (j : ℕ) : FAttach D (.bridge .right j) C E ↔ C.1 = j ∧
    ∃ E₀, Rer (newRoot E₀.1 (.bridge .right j)) E E₀ ∧ E₀.1 + C.1 + 2 = D.1 ∧ BrJ D E₀ C := by
  constructor
  · rintro ⟨C', E', rfl, rfl, h1, E₀, r, e, h2, h3, h4, -⟩
    exact ⟨h1, E₀, ⟨r, h2⟩, h3, e, h4⟩
  · rintro ⟨h1, E₀, ⟨r, h2⟩, h3, e, h4⟩
    exact ⟨⟨C, fun a => e (.inl (.inr a))⟩, ⟨E, fun a => e (.inl (.inl (r a)))⟩, rfl, rfl,
      h1, E₀, r, e, h2, h3, h4, fun _ => rfl, fun _ => rfl⟩

theorem fatt_face (D C E : S08.Filling) (s : Side) (runs : List ℕ) : FAttach D (.face s runs) C E ↔
    0 < runs.length ∧ C.1 = runs.sum ∧
    ∃ E₀, Rer (newRoot E₀.1 (.face s runs)) E E₀ ∧ E₀.1 + 2 = D.1 + runs.length ∧ FcJ D C E₀ (I01.runWord s runs) := by
  constructor
  · rintro ⟨C', E', rfl, rfl, h0, h1, E₀, r, e, h2, h3, h4, -⟩
    exact ⟨h0, h1, E₀, ⟨r, h2⟩, h3, e, h4⟩
  · rintro ⟨h0, h1, E₀, ⟨r, h2⟩, h3, e, h4⟩
    exact ⟨⟨C, fun a => e (.inl (.inl (.inl a)))⟩, ⟨E, fun a => e (.inl (.inl (.inr (r a))))⟩, rfl, rfl,
      h0, h1, E₀, r, e, h2, h3, h4, fun _ => rfl, fun _ => rfl⟩

theorem reads_runs (s : Side) (runs : List ℕ) (h : 0 < runs.length) (l : ℕ) (hl : l = runs.sum) :
    ∃ w : P73.BaseRing runs.length l, Reads (I01.runWord s runs) w := by
  subst hl
  obtain ⟨w, hw⟩ := ring_of_runs s runs h
  exact ⟨w, runWord_length s runs, hw⟩

theorem FAttach.child {D C E : S08.Filling} {a : Step} (h : FAttach D a C E) : C.1 = a.child := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · exact ((fatt_left D C E j).mp h).1
  · exact ((fatt_right D C E j).mp h).1
  · exact ((fatt_face D C E s runs).mp h).2.1

theorem FcJ.bound {D C E : S08.Filling} {w : List Bool} {k : ℕ} (h : FcJ D C E w) (h' : E.1 + 2 = D.1 + k) :
    k ≤ E.1 + 1 := by
  obtain ⟨T, -⟩ := h.pos
  have := T.2.property.1
  omega

/-- The side of the coin. -/
def coin (u : unitInterval) : Side := if (u : ℝ) < 1 / 2 then .left else .right

theorem coin_iff (u : unitInterval) (s : Side) : (s = .left ↔ (u : ℝ) < 1 / 2) ↔ s = coin u := by
  unfold coin
  split_ifs with h <;> cases s <;> simp only [h, iff_true, iff_false, reduceCtorEq, not_false_eq_true, not_true_eq_false]

/-- The side of a ring step is `s`. -/
def Fits (s : Side) : Step → Prop
  | .bridge _ _ => True
  | .face t _ => t = s

theorem fits_iff (u : unitInterval) (a : Step) :
    (∀ s runs, a = .face s runs → (s = .left ↔ (u : ℝ) < 1 / 2)) ↔ Fits (coin u) a := by
  rcases a with ⟨t, j⟩ | ⟨t, runs⟩
  · simp [Fits]
  · refine ⟨fun h => (coin_iff u t).mp (h t runs rfl), fun h s r he => ?_⟩
    cases he
    exact (coin_iff u t).mpr h

theorem step_perimeter {b c : S08.SideLengths} {a : Step} (hc : S08.lengthStep b a = some c) :
    match a with
    | .bridge s j => j + 2 ≤ b.get s ∧ c.perimeter + j + 2 = b.perimeter
    | .face s runs => 0 < runs.length ∧ 2 ≤ b.get s + runs.length ∧ c.perimeter + 2 = b.perimeter + runs.length := by
  rcases a with ⟨s, j⟩ | ⟨s, runs⟩
  · simp only [S08.lengthStep] at hc
    split_ifs at hc with h
    cases hc
    refine ⟨h, ?_⟩
    cases s <;> simp only [S08.SideLengths.set, S08.SideLengths.get, S08.SideLengths.perimeter] at * <;> omega
  · simp only [S08.lengthStep] at hc
    split_ifs at hc with h
    cases hc
    refine ⟨h.1, h.2, ?_⟩
    cases s <;> simp only [S08.SideLengths.set, S08.SideLengths.get, S08.SideLengths.perimeter] at * <;> omega

/-- The perimeter of the survivor. -/
theorem FAttach.survivor {D C E : S08.Filling} {a : Step} {b c : S08.SideLengths} (h : FAttach D a C E)
    (hD : D.1 = b.perimeter) (hc : S08.lengthStep b a = some c) : E.1 = c.perimeter := by
  have hp := step_perimeter hc
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨h1, E₀, h2, h3, -⟩ := (fatt_left D C E j).mp h
    have := h2.per; dsimp only at hp; omega
  · obtain ⟨h1, E₀, h2, h3, -⟩ := (fatt_right D C E j).mp h
    have := h2.per; dsimp only at hp; omega
  · obtain ⟨h0, h1, E₀, h2, h3, -⟩ := (fatt_face D C E s runs).mp h
    have := h2.per; dsimp only at hp; omega

/-- At most one step is admissible, given the coin. -/
theorem FAttach.unique {D C E C' E' : S08.Filling} {a a' : Step} {b : S08.SideLengths} {s : Side}
    (hD : D.1 = b.perimeter) (h : FAttach D a C E) (h' : FAttach D a' C' E')
    (hs : Fits s a) (hs' : Fits s a')
    (ha : S08.lengthStep b a ≠ none) (ha' : S08.lengthStep b a' ≠ none) : a = a' ∧ C = C' ∧ E = E' := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp ha'
  have hp := step_perimeter hc
  have hp' := step_perimeter hc'
  have hb : b.perimeter = b.get .left + b.get .right + 2 := rfl
  rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩ <;> rcases a' with ⟨_ | _, j'⟩ | ⟨t', runs'⟩ <;> dsimp only at hp hp'
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left D C E j).mp h
    obtain ⟨h1', E₀', h2', h3', h4'⟩ := (fatt_left D C' E' j').mp h'
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    subst h1 h1'
    exact ⟨rfl, rfl, h2.left_unique h2'⟩
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left D C E j).mp h
    obtain ⟨h1', E₀', h2', h3', h4'⟩ := (fatt_right D C' E' j').mp h'
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    omega
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left D C E j).mp h
    obtain ⟨h0', h1', E₀', h2', h3', h4'⟩ := (fatt_face D C' E' t' runs').mp h'
    obtain ⟨w, hw⟩ := reads_runs t' runs' h0' _ h1'
    exact (not_both h4 h4' h0' (h4'.bound h3') hw).elim
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_right D C E j).mp h
    obtain ⟨h1', E₀', h2', h3', h4'⟩ := (fatt_left D C' E' j').mp h'
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    omega
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_right D C E j).mp h
    obtain ⟨h1', E₀', h2', h3', h4'⟩ := (fatt_right D C' E' j').mp h'
    obtain ⟨rfl, rfl⟩ := h4.pieces_unique h4'
    subst h1 h1'
    exact ⟨rfl, rfl, h2.left_unique h2'⟩
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_right D C E j).mp h
    obtain ⟨h0', h1', E₀', h2', h3', h4'⟩ := (fatt_face D C' E' t' runs').mp h'
    obtain ⟨w, hw⟩ := reads_runs t' runs' h0' _ h1'
    exact (not_both h4 h4' h0' (h4'.bound h3') hw).elim
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left D C' E' j').mp h'
    obtain ⟨h0', h1', E₀', h2', h3', h4'⟩ := (fatt_face D C E t runs).mp h
    obtain ⟨w, hw⟩ := reads_runs t runs h0' _ h1'
    exact (not_both h4 h4' h0' (h4'.bound h3') hw).elim
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_right D C' E' j').mp h'
    obtain ⟨h0', h1', E₀', h2', h3', h4'⟩ := (fatt_face D C E t runs).mp h
    obtain ⟨w, hw⟩ := reads_runs t runs h0' _ h1'
    exact (not_both h4 h4' h0' (h4'.bound h3') hw).elim
  · obtain rfl : t = s := hs
    obtain rfl : t' = t := hs'
    obtain ⟨h0, h1, E₀, h2, h3, h4⟩ := (fatt_face D C E t' runs).mp h
    obtain ⟨h0', h1', E₀', h2', h3', h4'⟩ := (fatt_face D C' E' t' runs').mp h'
    obtain ⟨w, hw⟩ := reads_runs t' runs h0 _ h1
    obtain ⟨w', hw'⟩ := reads_runs t' runs' h0' _ h1'
    obtain ⟨h5, h6, h7⟩ := h4.pieces_unique h4' h0 (h4.bound h3) hw h0' (h4'.bound h3') hw'
    obtain rfl := runWord_inj h5
    subst h6 h7
    exact ⟨rfl, rfl, h2.left_unique h2'⟩

/-- The disk is determined by the step and its two pieces. -/
theorem FAttach.source_unique {D D' C E : S08.Filling} {a : Step} (hp : D.1 = D'.1)
    (h : FAttach D a C E) (h' : FAttach D' a C E) : D = D' := by
  rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left D C E j).mp h
    obtain ⟨h1', E₀', h2', h3', h4'⟩ := (fatt_left D' C E j).mp h'
    rw [← h2.per] at h2; rw [← h2'.per] at h2'
    obtain rfl := h2.right_unique h2'
    exact h4.source_unique h4' hp
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_right D C E j).mp h
    obtain ⟨h1', E₀', h2', h3', h4'⟩ := (fatt_right D' C E j).mp h'
    rw [← h2.per] at h2; rw [← h2'.per] at h2'
    obtain rfl := h2.right_unique h2'
    exact h4.source_unique h4' hp
  · obtain ⟨h0, h1, E₀, h2, h3, h4⟩ := (fatt_face D C E t runs).mp h
    obtain ⟨h0', h1', E₀', h2', h3', h4'⟩ := (fatt_face D' C E t runs).mp h'
    rw [← h2.per] at h2; rw [← h2'.per] at h2'
    obtain rfl := h2.right_unique h2'
    obtain ⟨w, hw⟩ := reads_runs t runs h0 _ h1
    exact h4.source_unique h4' hp h0 (h4.bound h3) hw

/-- Every choice of an admissible step and of its two pieces occurs. -/
theorem fatt_exists {a : Step} {b c : S08.SideLengths} (hc : S08.lengthStep b a = some c) (C E : S08.Filling)
    (hC : C.1 = a.child) (hE : E.1 = c.perimeter) : ∃ D : S08.Filling, D.1 = b.perimeter ∧ FAttach D a C E := by
  have hp := step_perimeter hc
  rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩ <;> dsimp only at hp <;> dsimp only [Step.child] at hC
  · obtain ⟨E₀, h⟩ := rer_source (newRoot E.1 (.bridge .left j)) E
    obtain ⟨D, h1, h2⟩ := brJ_exists C E₀
    have := h.per
    exact ⟨D, by omega, (fatt_left D C E j).mpr ⟨hC, E₀, this ▸ h, h1.symm, h2⟩⟩
  · obtain ⟨E₀, h⟩ := rer_source (newRoot E.1 (.bridge .right j)) E
    obtain ⟨D, h1, h2⟩ := brJ_exists E₀ C
    have := h.per
    exact ⟨D, by omega, (fatt_right D C E j).mpr ⟨hC, E₀, this ▸ h, h1.symm, h2⟩⟩
  · obtain ⟨E₀, h⟩ := rer_source (newRoot E.1 (.face t runs)) E
    have := h.per
    obtain ⟨w, hw⟩ := reads_runs t runs hp.1 _ hC
    have hb : b.perimeter = b.get .left + b.get .right + 2 := rfl
    obtain ⟨D, h1, h2⟩ := fcJ_exists C E₀ hp.1 (by omega) w hw
    exact ⟨D, by omega, (fatt_face D C E t runs).mpr ⟨hp.1, hC, E₀, this ▸ h, by omega, h2⟩⟩

/-- The weight of a step: the exposed triangles and the loop. -/
def stepWeight : Step → ℝ≥0∞
  | .bridge _ _ => 1
  | .face _ runs => 2 * ENNReal.ofReal X ^ (runs.length + runs.sum)

theorem FAttach.weight {D C E : S08.Filling} {a : Step} (h : FAttach D a C E) :
    fWeight D = stepWeight a * (fWeight C * fWeight E) := by
  rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left D C E j).mp h
    rw [h4.weight, h2.weight, stepWeight, one_mul]
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_right D C E j).mp h
    rw [h4.weight, h2.weight, stepWeight, one_mul, mul_comm]
  · obtain ⟨h0, h1, E₀, h2, h3, h4⟩ := (fatt_face D C E t runs).mp h
    obtain ⟨w, hw⟩ := reads_runs t runs h0 _ h1
    rw [h4.weight h0 (h4.bound h3) hw, h2.weight, stepWeight, h1]

/-- The survivor has fewer darts. -/
theorem FAttach.smaller {D C E : S08.Filling} {a : Step} (h : FAttach D a C E) :
    Fintype.card (DiskDart E.2) < Fintype.card (DiskDart D.2) := by
  rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩
  · obtain ⟨h1, E₀, ⟨r, -⟩, h3, e, -⟩ := (fatt_left D C E j).mp h
    refine Fintype.card_lt_of_injective_of_notMem (b := e (.inr false)) (fun a => e (.inl (.inr (r a)))) (fun x y hxy => ?_) ?_
    · simpa using hxy
    · rintro ⟨x, hx⟩; simp at hx
  · obtain ⟨h1, E₀, ⟨r, -⟩, h3, e, -⟩ := (fatt_right D C E j).mp h
    refine Fintype.card_lt_of_injective_of_notMem (b := e (.inr false)) (fun a => e (.inl (.inl (r a)))) (fun x y hxy => ?_) ?_
    · simpa using hxy
    · rintro ⟨x, hx⟩; simp at hx
  · obtain ⟨h0, h1, E₀, ⟨r, -⟩, h3, e, -⟩ := (fatt_face D C E t runs).mp h
    refine Fintype.card_lt_of_injective_of_notMem (b := e (.inl (.inr false))) (fun a => e (.inl (.inl (.inr (r a))))) (fun x y hxy => ?_) ?_
    · simpa using hxy
    · rintro ⟨x, hx⟩; simp at hx

end CriticalFK.P480
