import CriticalFK.P487Step
import CriticalFK.P487Unique
import CriticalFK.P487Reach
import CriticalFK.P187Law
import CriticalFK.P165Coupling

/-! The survivors of one exploration, with their vertices as vertices of the whole disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function S08 S48 F14 P160

/-- A survivor, its side lengths and the place of its vertices. -/
structure Node (D : Filling) where
  E : Piece D
  c : SideLengths
  κ : FillingVertex E.filling → FillingVertex D

structure Node.Ok {D : Filling} (N : Node D) : Prop where
  per : N.E.filling.1 = N.c.perimeter
  inj : Injective N.κ
  dart : ∀ x, N.κ (diskVertex N.E.filling.2 x) = diskVertex D.2 (N.E.dart x)

/-- One step from `N` to `N'` with the detached disk `C`. -/
def NStep {D : Filling} (a : Step) (N N' : Node D) : Prop :=
  ∃ (C F : Piece N.E.filling) (ι : FillingVertex F.filling → FillingVertex N.E.filling),
    lengthStep N.c a = some N'.c ∧ Attach N.E.filling a C F ∧ StepFacts N.c a N'.c C F ι ∧
    N' = ⟨N.E.under F, N'.c, N.κ ∘ ι⟩

theorem NStep.ok {D : Filling} {a : Step} {N N' : Node D} (h : NStep a N N') (hN : N.Ok) :
    N'.Ok := by
  obtain ⟨C, F, ι, h1, h2, h3, h4⟩ := h
  rw [h4]
  refine ⟨(attach_survivor h2 hN.per h1 : F.filling.1 = N'.c.perimeter), hN.inj.comp h3.inj,
    fun x => ?_⟩
  exact (congrArg N.κ (h3.dart x)).trans (hN.dart _)

/-- A run is a sequence of survivors. -/
theorem run_nodes {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step}
    {l : List (Piece D)} (h : Run D T b w l) : ∀ κ : FillingVertex T.filling → FillingVertex D,
      (⟨T, b, κ⟩ : Node D).Ok → ∃ N : ℕ → Node D, N 0 = ⟨T, b, κ⟩ ∧
        (∀ i a, w[i]? = some a → NStep a (N i) (N (i + 1))) ∧ l.getLast? = some (N w.length).E := by
  induction h with
  | stop E b h => intro κ _; exact ⟨fun _ => ⟨E, b, κ⟩, rfl, fun i a h => by simp at h, rfl⟩
  | step T b c a w l C E hT hc hC h hr ih =>
    intro κ hk
    obtain ⟨-, ι, hι⟩ := step_facts hT hc h
    have h1 : NStep a ⟨T, b, κ⟩ ⟨T.under E, c, κ ∘ ι⟩ := ⟨C, E, ι, hc, h, hι, rfl⟩
    obtain ⟨N, n0, n1, n2⟩ := ih (κ ∘ ι) (h1.ok hk)
    refine ⟨fun i => match i with | 0 => ⟨T, b, κ⟩ | i + 1 => N i, rfl, ?_, ?_⟩
    · rintro (_ | i) a' h2
      · obtain rfl := Option.some.inj h2
        change NStep _ _ (N 0)
        rw [n0]; exact h1
      · exact n1 i a' h2
    · have h3 : l ≠ [] := by
        intro h0; rw [h0] at n2; simp at n2
      rw [List.getLast?_cons_of_ne_nil h3]
      exact n2

/-- The survivors of the exploration of the whole disk. -/
structure Path (D : Filling) (b : SideLengths) (w : List Step) (N : ℕ → Node D) : Prop where
  ok : ∀ i ≤ w.length, (N i).Ok
  start : (N 0).E = wholePiece D
  lengths : ∀ i ≤ w.length, beforeLengths b (asSequence w) i = some (N i).c
  step : ∀ i a, w[i]? = some a → NStep a (N i) (N (i + 1))

theorem whole_ok {D : Filling} {b : SideLengths} (h : D.1 = b.perimeter) :
    (⟨wholePiece D, b, id⟩ : Node D).Ok := ⟨h, injective_id, fun _ => rfl⟩

theorem run_path {D : Filling} {b : SideLengths} {w : List Step} {l : List (Piece D)}
    (h : Run D (wholePiece D) b w l) (hD : D.1 = b.perimeter) :
    ∃ N, Path D b w N ∧ l.getLast? = some (N w.length).E := by
  obtain ⟨N, n0, n1, n2⟩ := run_nodes h id (whole_ok hD)
  have hok : ∀ i ≤ w.length, (N i).Ok := by
    intro i
    induction i with
    | zero => intro _; rw [n0]; exact whole_ok hD
    | succ i ih =>
      intro hi
      exact (n1 i _ (List.getElem?_eq_getElem (by omega))).ok (ih (by omega))
  refine ⟨N, ⟨hok, by rw [n0], ?_, n1⟩, n2⟩
  intro i
  induction i with
  | zero => intro _; rw [n0]; rfl
  | succ i ih =>
    intro hi
    have h1 : w[i]? = some w[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨C, F, ι, h2, -⟩ := n1 i _ h1
    rw [P165.before_succ, ih (by omega)]
    simp only [asSequence, h1, Option.bind_some, h2]

theorem run_start {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step}
    {l : List (Piece D)} (h : Run D T b w l) : T.filling.1 = b.perimeter := by
  cases h with
  | stop _ _ h => exact h
  | step _ _ _ _ _ _ _ _ hT => exact hT

theorem under_unique {D : Filling} {X Y : Piece D} (hXY : X = Y) (hp : 2 ≤ X.filling.1) {a : Step}
    {C F : Piece X.filling} {C' F' : Piece Y.filling} (h : Attach X.filling a C F)
    (h' : Attach Y.filling a C' F') : X.under F = Y.under F' := by
  subst hXY
  rw [survivor_unique (by omega) (fun _ _ _ => hp) h h']

/-- Survivors do not depend on the run. -/
theorem path_unique {D : Filling} {b : SideLengths} {w w' : List Step} {N N' : ℕ → Node D}
    (h : Path D b w N) (h' : Path D b w' N') (i : ℕ) (hi : i ≤ w.length) (hi' : i ≤ w'.length)
    (hw : ∀ j < i, w[j]? = w'[j]?) : (N i).E = (N' i).E ∧ (N i).c = (N' i).c := by
  have hc : (N i).c = (N' i).c := by
    have h1 := h.lengths i hi
    have h2 := h'.lengths i hi'
    rw [P165.before_congr b i (w := asSequence w) (w' := asSequence w') hw, h2] at h1
    exact (Option.some.inj h1).symm
  refine ⟨?_, hc⟩
  induction i with
  | zero => rw [h.start, h'.start]
  | succ i ih =>
    have h1 : w[i]? = some w[i] := List.getElem?_eq_getElem (by omega)
    have h2 := (hw i (by omega)).symm.trans h1
    have e1 := h.lengths i (by omega)
    have e2 := h'.lengths i (by omega)
    rw [P165.before_congr b i (w := asSequence w) (w' := asSequence w')
      (fun j hj => hw j (by omega)), e2] at e1
    have ihE := ih (by omega) (by omega) (fun j hj => hw j (by omega)) (Option.some.inj e1).symm
    obtain ⟨C, F, ι, g1, g2, g3, g4⟩ := h.step i _ h1
    obtain ⟨C', F', ι', g1', g2', g3', g4'⟩ := h'.step i _ h2
    have hp := (h.ok i (by omega)).per
    rw [g4, g4']
    exact under_unique ihE (by rw [hp]; simp [SideLengths.perimeter]) g2 g2'

/-- The vertex at an occurrence, for every run. -/
theorem occAt_vertex {x : FDisk} {b : SideLengths} {w : List Step} {N : ℕ → Node x.1}
    (h : Path x.1 b w N) {i : ℕ} {o : Occurrence} {a : DiskDart x.1.2} (ho : OccAt x b w i o a) :
    i ≤ w.length ∧ o.Valid (N i).c.left (N i).c.right ∧
      dartVertex x.1 a = (N i).κ (boundaryVertex (N i).E.filling.2 (occSlot (N i).c o)) := by
  obtain ⟨c, l, E, h1, h2, h3, h4, h5⟩ := ho
  have hi : i ≤ w.length := by
    by_contra hi
    have : ∀ j, w.length < j → beforeLengths b (asSequence w) j = none := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        rw [P165.before_succ]
        rcases Nat.lt_or_ge w.length j with h9 | h9
        · rw [ih h9]; rfl
        · have h8 : asSequence w j = none := by
            simp only [asSequence]; exact List.getElem?_eq_none (by omega)
          rw [h8]
          cases beforeLengths b (asSequence w) j <;> rfl
    rw [this i (by omega)] at h1; cases h1
  obtain rfl : (N i).c = c := Option.some.inj ((h.lengths i hi).symm.trans h1)
  obtain ⟨N', hN', hl⟩ := run_path h3 (run_start h3)
  have hlen : (w.take i).length = i := by simp [hi]
  have hE := (path_unique h hN' i hi (by omega) (fun j hj => by
    rw [List.getElem?_take_of_lt hj])).1
  rw [hlen, ← hE, h4] at hl
  obtain rfl := Option.some.inj hl
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h5
  refine ⟨hi, h2, ?_⟩
  rw [← bd_vertex _ hy, (h.ok i hi).dart, dartVertex_eq]

/-- The survivor after `i` steps is reached by the word. -/
theorem path_reach {D : Filling} {b : SideLengths} {w : List Step} {N : ℕ → Node D}
    (h : Path D b w N) : ∀ i ≤ w.length, Reach D (w.take i) (N i).E.filling := by
  intro i
  induction i with
  | zero => intro _; rw [h.start]; rfl
  | succ i ih =>
    intro hi
    have h1 : w[i]? = some w[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨C, F, ι, g1, g2, g3, g4⟩ := h.step i _ h1
    rw [List.take_succ_eq_append_getElem (by omega), g4]
    exact reach_snoc (ih (by omega)) g2

#print axioms occAt_vertex
#print axioms path_reach
end CriticalFK.P487
