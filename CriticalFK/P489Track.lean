import CriticalFK.P489Values
import CriticalFK.P489Switch
import CriticalFK.P489Only
import CriticalFK.P165Walk

/-! P489: the states of a run: survivors `E i` and side lengths `c i` (pattern of `P490Track`), and the value function on
the whole disk, glued backwards. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P489.R
open S03 Function I01 S08 S48 F14

variable {D : Filling}

structure Track (D : Filling) (T : Piece D) (b : SideLengths) (w : List Step) (l : List (Piece D))
    (c : ℕ → SideLengths) (E : ℕ → Piece D) : Prop where
  start : E 0 = T
  len0 : c 0 = b
  run : ∀ i ≤ w.length, Run D T b (w.take i) (l.take i ++ [E i])
  per : ∀ i ≤ w.length, (E i).filling.1 = (c i).perimeter
  last : l[w.length]? = some (E w.length)
  length : l.length = w.length + 1
  step : ∀ i (h : i < w.length), ∃ C E' : Piece (E i).filling, l[i]? = some ((E i).under C) ∧
    E (i+1) = (E i).under E' ∧ lengthStep (c i) w[i] = some (c (i+1)) ∧ C.filling.1 = w[i].child ∧
      Attach (E i).filling w[i] C E'

theorem exists_track {T : Piece D} {b : SideLengths} {w : List Step} {l : List (Piece D)} (h : Run D T b w l) :
    ∃ c E, Track D T b w l c E := by
  induction h with
  | stop E b h =>
    refine ⟨fun _ => b, fun _ => E, rfl, rfl, fun i hi => ?_, fun _ _ => h, rfl, rfl, fun i hi => absurd hi (by simp)⟩
    obtain rfl : i = 0 := by simpa using hi
    exact Run.stop E b h
  | step T b c a w l C E hT hc hC h hr ih =>
    obtain ⟨c', E', h'⟩ := ih
    refine ⟨fun i => i.casesOn b c', fun i => i.casesOn T E', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · simpa using Run.stop T b hT
      · have := h'.run i (by simpa using hi)
        exact Run.step T b c a _ _ C E hT hc hC h this
    · rintro (_ | i) hi
      · exact hT
      · exact h'.per i (by simpa using hi)
    · simpa using h'.last
    · simpa using h'.length
    · rintro (_ | i) hi
      · refine ⟨C, E, rfl, h'.start, ?_, hC, h⟩
        change lengthStep b a = some (c' 0)
        rw [h'.len0]; exact hc
      · exact h'.step i (by simpa using hi)

section
variable {T : Piece D} {b : SideLengths} {w : List Step} {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}

theorem Track.lens (h : Track D T b w l c E) {i : ℕ} (hi : i ≤ w.length) :
    beforeLengths b (asSequence w) i = some (c i) := by
  induction i with
  | zero => rw [h.len0]; rfl
  | succ i ih =>
    obtain ⟨C, E', -, -, h1, -⟩ := h.step i hi
    rw [P165.before_succ, ih (by omega)]
    have : asSequence w i = some w[i] := List.getElem?_eq_getElem hi
    simp only [Option.bind_some, this, h1]

theorem lens_le {i : ℕ} {c₁ : SideLengths} (h : beforeLengths b (asSequence w) i = some c₁) : i ≤ w.length := by
  by_contra hlt
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [P165.before_succ, show asSequence w j = none from List.getElem?_eq_none (by omega)] at h
  simp at h

theorem dart_cast {P Q : Piece D} (e : P = Q) (y : DiskDart P.filling.2) : ∃ y', P.dart y = Q.dart y' := by
  subst e; exact ⟨y, rfl⟩

/-- Survivors contain all later pieces. -/
theorem Track.later (h : Track D T b w l c E) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    (∀ a, ∃ x, (E j).dart a = (E i).dart x) ∧ ∀ P, l[j]? = some P → ∀ a, ∃ x, P.dart a = (E i).dart x := by
  have h1 : ∀ a, ∃ x, (E j).dart a = (E i).dart x := by
    induction j, hij using Nat.le_induction with
    | base => exact fun a => ⟨a, rfl⟩
    | succ j hij ih =>
      obtain ⟨C, E', -, h1, -⟩ := h.step j hj
      rw [h1]; exact fun a => ih (by omega) (E'.dart a)
  refine ⟨h1, fun P hP a => ?_⟩
  rcases Nat.lt_or_ge j w.length with h2 | h2
  · obtain ⟨C, E', h3, -⟩ := h.step j h2
    obtain rfl := Option.some.inj (hP.symm.trans h3)
    exact h1 (C.dart a)
  · obtain rfl : j = w.length := le_antisymm hj h2
    obtain rfl := Option.some.inj (hP.symm.trans h.last)
    exact h1 a

theorem turn_unit (T : Filling) : Turn T (fun _ : DiskDart T.2 => ()) := fun _ => rfl

/-- The survivors are pieces. -/
theorem Track.sub (h : Track D T b w l c E) (hT : Sub D T) {i : ℕ} (hi : i ≤ w.length) : Sub D (E i) := by
  induction i with
  | zero => rw [h.start]; exact hT
  | succ i ih =>
    obtain ⟨C, E', -, h1, h2, -, h3⟩ := h.step i hi
    rw [h1]
    exact (ih (by omega)).under (attach_cut (h.per i (by omega)) h2 h3 (turn_unit _)).subE

theorem Track.piece (h : Track D T b w l c E) (hT : Sub D T) {i : ℕ} {P : Piece D} (hP : l[i]? = some P) :
    i ≤ w.length ∧ Sub D P := by
  have hj : i ≤ w.length := by
    have := (List.getElem?_eq_some_iff.1 hP).1; have := h.length; omega
  refine ⟨hj, ?_⟩
  rcases Nat.lt_or_ge i w.length with h2 | h2
  · obtain ⟨C, E', h3, h4, h5, -, h6⟩ := h.step i h2
    obtain rfl := Option.some.inj (hP.symm.trans h3)
    exact (h.sub hT hj).under (attach_cut (h.per i hj) h5 h6 (turn_unit _)).subC
  · obtain rfl : i = w.length := le_antisymm hj h2
    obtain rfl := Option.some.inj (hP.symm.trans h.last)
    exact h.sub hT hj

/-- Detached pieces do not meet later survivors. -/
theorem Track.apart (h : Track D T b w l c E) (hT : Sub D T) {i j : ℕ} (hij : j < i) (hi : i ≤ w.length) {P : Piece D}
    (hP : l[j]? = some P) (a : DiskDart P.filling.2) (x : DiskDart (E i).filling.2) : P.dart a ≠ (E i).dart x := by
  obtain ⟨C, E', h1, h2, h3, -, h4⟩ := h.step j (by omega)
  obtain rfl := Option.some.inj (hP.symm.trans h1)
  obtain ⟨y, hy⟩ := (h.later (show j + 1 ≤ i from hij) hi).1 x
  obtain ⟨y, hy'⟩ := dart_cast h2 y
  rw [hy, hy']
  exact fun h5 => (attach_cut (h.per j (by omega)) h3 h4 (turn_unit _)).disj a y ((h.sub hT (by omega)).inj h5)

theorem Track.disj (h : Track D T b w l c E) (hT : Sub D T) {i j : ℕ} {P Q : Piece D} (hP : l[i]? = some P)
    (hQ : l[j]? = some Q) {a : DiskDart P.filling.2} {x : DiskDart Q.filling.2} (he : P.dart a = Q.dart x) : i = j := by
  have key : ∀ {i j : ℕ} {P Q : Piece D}, l[i]? = some P → l[j]? = some Q → ∀ (a : DiskDart P.filling.2)
      (x : DiskDart Q.filling.2), P.dart a = Q.dart x → ¬ i < j := by
    intro i j P Q hP hQ a x he hij
    have hj := (h.piece hT hQ).1
    obtain ⟨y, hy⟩ := (h.later (le_refl j) hj).2 Q hQ x
    exact h.apart hT hij hj hP a y (he.trans hy)
  have h1 := key hP hQ a x he
  have h2 := key hQ hP x a he.symm
  omega

variable {β : Type*}

/-- The values at one step. -/
def StepVal (w : List Step) (l : List (Piece D)) (c : ℕ → SideLengths) (E : ℕ → Piece D)
    (g : ℕ → (P : Piece D) → DiskDart P.filling.2 → β) (x₀ : ℕ → β) (F : DiskDart D.2 → β) (j : ℕ) (hj : j < w.length) : Prop :=
  ∀ C E' : Piece (E j).filling, l[j]? = some ((E j).under C) → E (j+1) = (E j).under E' →
    Glued (E j).filling w[j] (c j) (c (j+1)) C E' (g j ((E j).under C)) (F ∘ (E j).dart ∘ E'.dart) (x₀ j) (F ∘ (E j).dart)

theorem Track.fill (h : Track D T b w l c E) (hT : Sub D T) (g : ℕ → (P : Piece D) → DiskDart P.filling.2 → β) (x₀ : ℕ → β)
    (hg : ∀ i P, l[i]? = some P → VT P.filling.2 (g i P)) (y₀ : β) : ∀ n i, i + n = w.length →
      ∃ F : DiskDart D.2 → β, VT (E i).filling.2 (F ∘ (E i).dart) ∧
        (∀ j, i ≤ j → ∀ P, l[j]? = some P → ∀ a, F (P.dart a) = g j P a) ∧
        ∀ j, i ≤ j → ∀ hj : j < w.length, StepVal w l c E g x₀ F j hj := by
  intro n
  induction n with
  | zero =>
    rintro i hi
    obtain rfl : i = w.length := hi
    have hS := h.sub hT le_rfl
    let F : DiskDart D.2 → β := fun d => if h : ∃ x, (E w.length).dart x = d then g w.length _ h.choose else y₀
    have hF : ∀ x, F ((E w.length).dart x) = g w.length _ x := fun x => by
      have h1 : ∃ y, (E w.length).dart y = (E w.length).dart x := ⟨x, rfl⟩
      simp only [F]; rw [dite_eq_left h1, hS.inj h1.choose_spec]
    refine ⟨F, fun a => ?_, fun j hj P hP a => ?_, fun j hj hj' => by omega⟩
    · simp only [comp_apply, hF]; exact hg _ _ h.last a
    · obtain rfl : j = w.length := le_antisymm (h.piece hT hP).1 hj
      obtain rfl := Option.some.inj (hP.symm.trans h.last)
      exact hF a
  | succ n ih =>
    intro i hi
    obtain ⟨F, h1, h2, h3⟩ := ih (i+1) (by omega)
    have hi' : i < w.length := by omega
    have hS := h.sub hT hi'.le
    obtain ⟨C, E', e1, e2, e3, -, e4⟩ := h.step i hi'
    have h1' : VT E'.filling.2 (F ∘ (E i).dart ∘ E'.dart) := by
      generalize E (i+1) = E₁ at h1 e2
      subst e2; exact h1
    obtain ⟨s, hs⟩ := attach_glue (h.per i hi'.le) e3 e4 (hg i _ e1) h1' (x₀ i)
    let F' : DiskDart D.2 → β := fun d => if h : ∃ x, (E i).dart x = d then s h.choose else F d
    have hF : ∀ x, F' ((E i).dart x) = s x := fun x => by
      have h1 : ∃ y, (E i).dart y = (E i).dart x := ⟨x, rfl⟩
      simp only [F']; rw [dite_eq_left h1, hS.inj h1.choose_spec]
    have hF' : ∀ d, (∃ x, d = (E (i+1)).dart x) → F' d = F d := by
      rintro d ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := dart_cast e2 x
      rw [hy]; exact (hF _).trans (hs.2.2.1 y)
    have hFs : F' ∘ (E i).dart = s := funext hF
    refine ⟨F', by rw [hFs]; exact hs.1, fun j hj P hP a => ?_, fun j hj hj' => ?_⟩
    · rcases Nat.lt_or_ge i j with h4 | h4
      · rw [hF' _ ((h.later (show i + 1 ≤ j from h4) (h.piece hT hP).1).2 P hP a)]; exact h2 j h4 P hP a
      · obtain rfl : j = i := le_antisymm h4 hj
        obtain rfl := Option.some.inj (hP.symm.trans e1)
        exact (hF _).trans (hs.2.1 a)
    · rcases Nat.lt_or_ge i j with h4 | h4
      · have h5 : F' ∘ (E j).dart = F ∘ (E j).dart :=
          funext fun x => hF' _ ((h.later (show i + 1 ≤ j from h4) hj'.le).1 x)
        intro C₁ E₁ k1 k2
        have := h3 j h4 hj' C₁ E₁ k1 k2
        rw [← comp_assoc, h5, comp_assoc]; exact this
      · obtain rfl : j = i := le_antisymm h4 hj
        intro C₁ E₁ k1 k2
        have hC : C₁ = C ∧ E₁ = E' := by
          have m1 : (E j).under C₁ = (E j).under C := Option.some.inj (k1.symm.trans e1)
          have m2 : (E j).under E₁ = (E j).under E' := k2.symm.trans e2
          have inj : ∀ P Q : Piece (E j).filling, (E j).under P = (E j).under Q → P = Q := by
            rintro ⟨P, u⟩ ⟨Q, v⟩ h
            simp only [Piece.under, Piece.mk.injEq] at h
            obtain ⟨rfl, h⟩ := h
            rw [show u = v from funext fun a => hS.inj (congrFun (eq_of_heq h) a)]
          exact ⟨inj _ _ m1, inj _ _ m2⟩
        obtain ⟨rfl, rfl⟩ := hC
        have h6 : F' ∘ (E j).dart ∘ E₁.dart = F ∘ (E j).dart ∘ E₁.dart := by
          funext x; exact (hF _).trans (hs.2.2.1 x)
        rw [h6, hFs]; exact hs

end
end CriticalFK.P489.R
