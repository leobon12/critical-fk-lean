import CriticalFK.P1713Cut
import CriticalFK.P1302Peel
import CriticalFK.P804
import CriticalFK.P843Birth
import CriticalFK.P799Final
import CriticalFK.P659Weights

/-! P1595: a disk with its darts in the map, rooted at the active slot, and chains of peeling steps on it.
The steps determine all pieces with their darts; steps and pieces determine the disk; the masses telescope. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14 P952

/-- A disk with its darts in the map M. -/
abbrev Pict {n : ℕ+} (M : ST1.Decorated n) := Σ E : Filling, (DiskDart E.2 → TutteSide M)

variable {n : ℕ+} {M : ST1.Decorated n}

def rng (P : Pict M) : Set (TutteSide M) := range P.2
def pictOf (D : EmbeddedDisk M) : Pict M := ⟨D.filling, D.dart⟩

/-- The number of the loop behind the active slot. -/
def loopAt (P : Pict M) : ℕ :=
  ((boundaryDart P.1.2 0).map fun a => sideLoop M (P.2 (diskNext _ (diskFlip _ a)))).getD 0

/-- One admissible step: C is cut off, R is the survivor at its new active slot. -/
def Cut (P : Pict M) (a : Step) (C R : Pict M) : Prop :=
  (∃ b c, P.1.1 = b.perimeter ∧ lengthStep b a = some c) ∧
  ∃ f g, Attach P.1 a ⟨C.1, f⟩ ⟨R.1, g⟩ ∧ C.2 = P.2 ∘ f ∧ R.2 = P.2 ∘ g

theorem Cut.unique {P C R C' R' : Pict M} {a : Step} (h : Cut P a C R) (h' : Cut P a C' R') :
    C = C' ∧ R = R' := by
  obtain ⟨⟨b, c, hb, hc⟩, f, g, hA, hf, hg⟩ := h
  obtain ⟨-, f', g', hA', hf', hg'⟩ := h'
  obtain ⟨h1, h2⟩ := P489.attach_unique hb hc hA hA'
  obtain ⟨C, u⟩ := C; obtain ⟨R, v⟩ := R; obtain ⟨C', u'⟩ := C'; obtain ⟨R', v'⟩ := R'
  dsimp only at f g f' g' hf hg hf' hg' h1 h2
  obtain rfl : C = C' := congrArg Piece.filling h1
  obtain rfl : R = R' := congrArg Piece.filling h2
  obtain rfl : f = f' := by injection h1
  obtain rfl : g = g' := by injection h2
  rw [hf, hf', hg, hg']
  exact ⟨rfl, rfl⟩

theorem Cut.fatt {P C R : Pict M} {a : Step} (h : Cut P a C R) : P480.FAttach P.1 a C.1 R.1 := by
  obtain ⟨-, f, g, hA, -⟩ := h
  exact ⟨_, _, rfl, rfl, hA⟩

theorem Cut.child {P C R : Pict M} {a : Step} (h : Cut P a C R) : C.1.1 = a.child := h.fatt.child

/-- The perimeter before the step, from the one after it. -/
def before (q : ℕ) : Step → ℕ
  | .bridge _ j => q + j + 2
  | .face _ runs => q + 2 - runs.length

theorem fatt_per {D C R : Filling} {a : Step} {b c : SideLengths} (hb : D.1 = b.perimeter)
    (hc : lengthStep b a = some c) (h : P480.FAttach D a C R) :
    D.1 = before R.1 a := by
  have h1 := h.survivor hb hc
  have h2 := P480.step_perimeter hc
  rcases a with ⟨s, j⟩ | ⟨s, runs⟩ <;> dsimp only [before] at h2 ⊢ <;> omega

theorem Cut.source {n' : ℕ+} {N : ST1.Decorated n'} {P C R : Pict M} {P' C' R' : Pict N} {a : Step}
    (h : Cut P a C R) (h' : Cut P' a C' R') (hC : C.1 = C'.1) (hR : R.1 = R'.1) : P.1 = P'.1 := by
  have h1 := h.fatt
  have h2 := h'.fatt
  obtain ⟨⟨b, c, hb, hc⟩, -⟩ := h
  obtain ⟨⟨b', c', hb', hc'⟩, -⟩ := h'
  rw [← hC, ← hR] at h2
  refine P480.FAttach.source_unique ?_ h1 h2
  rw [fatt_per hb hc h1, fatt_per hb' hc' h2]

/-- Critical mass of one filling at its own perimeter. -/
def atom (D : Filling) : ℝ≥0∞ := P480.crit D.1 {D}

theorem atom_eq (D : Filling) : atom D = S13.terminalAtomMass (some D.1) D := by
  rw [atom, P480.crit_self, S13.terminalAtomMass, ite_eq_left rfl]; rfl

theorem atom_ne_top (D : Filling) : atom D ≠ ⊤ := measure_ne_top _ _

theorem atom_ne_zero (D : Filling) : atom D ≠ 0 := by
  rw [atom, P480.crit_self]
  refine ENNReal.div_ne_zero.2 ⟨?_, P480.Z_ne_top _⟩
  have hX : 0 < X := P75.X_pos
  simp only [P480.fWeight, S03.diskWeight]
  refine mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ ?_)
  simpa using hX

theorem Cut.mass {P C R : Pict M} {a : Step} (h : Cut P a C R) :
    atom P.1 * volume (P480.fitSet a) =
      ENNReal.ofReal (f R.1.1 / f P.1.1) * ENNReal.ofReal (markedWeight a) * (atom C.1 * atom R.1) := by
  have h1 := h.fatt
  obtain ⟨⟨b, c, hb, hc⟩, -⟩ := h
  have h2 := P480.step_atom hb hc h1
  have h3 := h1.survivor hb hc
  have h4 := h1.child
  rw [atom, atom, atom, hb, h2, h3, h4, peelStepMass, hc]
  dsimp only
  rw [← ENNReal.ofReal_mul (div_nonneg (P659.f_pos _).le (P659.f_pos _).le)]
  congr 2
  ring

/-- Images of the two parts. -/
theorem attach_images {D : Filling} {a : Step} {C R : Piece D} (h : Attach D a C R) :
    Function.Injective C.dart ∧ Function.Injective R.dart ∧ ∀ u v, C.dart u ≠ R.dart v := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, E₀, r, e, -, -, -, hC, hR⟩ := h
    refine ⟨fun u v he => ?_, fun u v he => ?_, fun u v he => ?_⟩
    · rw [hC, hC] at he; simpa using he
    · rw [hR, hR] at he; simpa using he
    · rw [hC, hR] at he; simp at he
  · obtain ⟨-, E₀, r, e, -, -, -, hC, hR⟩ := h
    refine ⟨fun u v he => ?_, fun u v he => ?_, fun u v he => ?_⟩
    · rw [hC, hC] at he; simpa using he
    · rw [hR, hR] at he; simpa using he
    · rw [hC, hR] at he; simp at he
  · obtain ⟨-, -, E₀, r, e, -, -, -, hC, hR⟩ := h
    refine ⟨fun u v he => ?_, fun u v he => ?_, fun u v he => ?_⟩
    · rw [hC, hC] at he; simpa using he
    · rw [hR, hR] at he; simpa using he
    · rw [hC, hR] at he; simp at he

theorem Cut.images {P C R : Pict M} {a : Step} (h : Cut P a C R) (hP : Function.Injective P.2) :
    Function.Injective R.2 ∧ rng C ⊆ rng P ∧ rng R ⊆ rng P ∧ Disjoint (rng C) (rng R) := by
  obtain ⟨-, f, g, hA, hf, hg⟩ := h
  obtain ⟨-, h2, h3⟩ := attach_images hA
  refine ⟨hg ▸ hP.comp h2, ?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩; rw [hf]; exact ⟨f u, rfl⟩
  · rintro _ ⟨u, rfl⟩; rw [hg]; exact ⟨g u, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [hf, hg] at hv
    exact h3 u v (hP hv.symm)

/-- The ring of a face step lies in neither part. -/
theorem Cut.ring {P C R : Pict M} {s : Side} {runs : List ℕ} (h : Cut P (.face s runs) C R)
    (hP : Function.Injective P.2) :
    ∃ d, loopAt P = sideLoop M (P.2 d) ∧ diskCrossed P.1.2 d ∧ P.2 d ∉ rng C ∧ P.2 d ∉ rng R := by
  obtain ⟨⟨b, c, hb, hc⟩, f, g, hA, hf, hg⟩ := h
  have hstep := P480.step_perimeter hc
  dsimp only at hstep
  obtain ⟨hk, hl, E₀, r, e, hr, hper, hJ, hC, hR⟩ := hA
  dsimp only at hk hl hr hper hJ hC hR
  have hbp : b.perimeter = b.get .left + b.get .right + 2 := rfl
  have H := P490.run_RW C.1.2 E₀.2 s hk hl (by omega)
  obtain ⟨i, -, -, hi⟩ := H.next_flipRoot
  have h0 : boundaryDart P.1.2 0 = some (e (.inl (.inr false))) := hJ.2.2.2 0 (by omega)
  have hd : diskNext P.1.2 (diskFlip P.1.2 (e (.inl (.inr false)))) = e (.inr (i, true)) := by
    rw [← hJ.1, ← hJ.2.1, ← hi]; rfl
  refine ⟨e (.inr (i, true)), ?_, (hJ.2.2.1 _).1 trivial, ?_, ?_⟩
  · simp only [loopAt, h0, Option.map_some, Option.getD_some, hd]
  · rintro ⟨u, hu⟩
    rw [hf] at hu
    have := hP hu
    rw [hC] at this
    simp at this
  · rintro ⟨u, hu⟩
    rw [hg] at hu
    have := hP hu
    rw [hR] at this
    simp at this

/-- A chain of steps: before each step the disk, and what it cuts off. -/
inductive Walk : Pict M → List Step → List (Pict M × Pict M) → Pict M → Prop
  | nil (P) : Walk P [] [] P
  | cons {P a C R w l Q} (h : Cut P a C R) (hw : Walk R w l Q) : Walk P (a :: w) ((P, C) :: l) Q

theorem Walk.unique {P Q Q' : Pict M} {w l l'} (h : Walk P w l Q) (h' : Walk P w l' Q') : l = l' ∧ Q = Q' := by
  induction h generalizing l' Q' with
  | nil P => cases h'; exact ⟨rfl, rfl⟩
  | cons h hw ih =>
    cases h' with
    | cons h₂ hw₂ =>
      obtain ⟨rfl, rfl⟩ := h.unique h₂
      obtain ⟨rfl, rfl⟩ := ih hw₂
      exact ⟨rfl, rfl⟩

theorem Walk.length {P Q : Pict M} {w l} (h : Walk P w l Q) : l.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Walk.source {n' : ℕ+} {N : ST1.Decorated n'} {P Q : Pict M} {w l} (h : Walk P w l Q)
    {P' Q' : Pict N} {l'} (h' : Walk P' w l' Q')
    (hl : l.map (fun p => p.2.1) = l'.map (fun p => p.2.1)) (hQ : Q.1 = Q'.1) : P.1 = P'.1 := by
  induction h generalizing l' P' with
  | nil => cases h'; exact hQ
  | cons h hw ih =>
    cases h' with
    | cons h₂ hw₂ =>
      simp only [List.map_cons, List.cons.injEq] at hl
      exact h.source h₂ hl.1 (ih hw₂ hl.2 hQ)

theorem Walk.mass {P Q : Pict M} {w l} (h : Walk P w l Q) :
    atom P.1 * (w.map fun a => (volume : Measure unitInterval) (P480.fitSet a)).prod =
      ENNReal.ofReal (f Q.1.1 / f P.1.1) * (w.map fun a => ENNReal.ofReal (markedWeight a)).prod *
        (l.map fun p => atom p.2.1).prod * atom Q.1 := by
  induction h with
  | nil P => simp [div_self (P659.f_pos P.1.1).ne']
  | @cons P a C R w l Q h hw ih =>
    have h1 := h.mass
    have h2 : ENNReal.ofReal (f Q.1.1 / f P.1.1) =
        ENNReal.ofReal (f R.1.1 / f P.1.1) * ENNReal.ofReal (f Q.1.1 / f R.1.1) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (P659.f_pos _).le (P659.f_pos _).le)]
      congr 1
      have := (P659.f_pos R.1.1).ne'
      field_simp
    simp only [List.map_cons, List.prod_cons]
    calc _ = (atom P.1 * volume (P480.fitSet a)) * (w.map fun a => volume (P480.fitSet a)).prod := by ring
      _ = ENNReal.ofReal (f R.1.1 / f P.1.1) * ENNReal.ofReal (markedWeight a) * atom C.1 *
          (atom R.1 * (w.map fun a => volume (P480.fitSet a)).prod) := by rw [h1]; ring
      _ = _ := by rw [ih, h2]; ring

end CriticalFK.P1595
