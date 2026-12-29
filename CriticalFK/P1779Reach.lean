import CriticalFK.P1335Tree
import CriticalFK.P1742Corner
import CriticalFK.P1587Connected

/-! P1779: what a loop `A` does not separate. Darts with the same corner, the ends of a dart which `A` does not cross, all triangles of
another loop, and all boundary darts of one disk are joined in `P1335.sideGraph x A`. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1779
open I01 S03 P84 P490

variable {x : PalmSample}

/-- The finite sphere. -/
abbrev Sp (x : PalmSample) : ST1.Decorated (ST4.size x.1) := ST1.representative x.2.1.1.1

def Rch (x : PalmSample) (A : P1335.Loop x) (a b : TutteSide (Sp x)) : Prop := (P1335.sideGraph x A).Reachable a b

variable {A : P1335.Loop x} {a b c : TutteSide (Sp x)}

theorem Rch.refl (a : TutteSide (Sp x)) : Rch x A a a := SimpleGraph.Reachable.refl _
theorem Rch.symm (h : Rch x A a b) : Rch x A b a := SimpleGraph.Reachable.symm h
theorem Rch.trans (h : Rch x A a b) (h' : Rch x A b c) : Rch x A a c := SimpleGraph.Reachable.trans h h'

/-- `A` does not cross the dart. -/
def Free (x : PalmSample) (A : P1335.Loop x) (a : TutteSide (Sp x)) : Prop := ∀ t, a = .inl t → comp (Sp x) t ≠ A

theorem rch_turn (a : TutteSide (Sp x)) : Rch x A a (tutteNext (Sp x) (tutteFlip (Sp x) a)) := by
  by_cases h : a = tutteNext (Sp x) (tutteFlip (Sp x) a)
  · rw [← h]; exact .refl a
  · exact SimpleGraph.Adj.reachable (G := P1335.sideGraph x A) ⟨h, .inl (.inl rfl)⟩

theorem rch_flip (hf : Free x A a) : Rch x A a (tutteFlip (Sp x) a) := by
  by_cases h : a = tutteFlip (Sp x) a
  · rw [← h]; exact .refl a
  · exact SimpleGraph.Adj.reachable (G := P1335.sideGraph x A) ⟨h, .inl (.inr ⟨rfl, hf⟩)⟩

theorem rch_origin (h : sideOrigin (Sp x) a = sideOrigin (Sp x) b) : Rch x A a b :=
  SimpleGraph.ConnectedComponent.exact (P1742.orbit (Sp x) (fun a => (P1335.sideGraph x A).connectedComponentMk a)
    (fun a => (SimpleGraph.ConnectedComponent.sound (rch_turn (A := A) a)).symm) h)

theorem rch_next (hf : Free x A a) : Rch x A a (tutteNext (Sp x) a) :=
  (rch_flip hf).trans (rch_origin (origin_end (Sp x) a).symm)

theorem free_inr (q) : Free x A (.inr q) := fun _ h => by cases h

/-- The triangles of another loop are joined. -/
theorem rch_loop {t u : ST1.Flag (ST4.size x.1)} (h : comp (Sp x) t = comp (Sp x) u) (hA : comp (Sp x) t ≠ A) :
    Rch x A (.inl t) (.inl u) := by
  have key : ∀ v, comp (Sp x) t = comp (Sp x) v → Free x A (.inl v) := fun v hv s hs => by
    cases hs; rw [← hv]; exact hA
  refine P952.closed_loop (Sp x) {v | comp (Sp x) t = comp (Sp x) v ∧ Rch x A (.inl t) (.inl v)} ?_ ?_ (t := t) (v := u)
    ⟨rfl, .refl _⟩ ((P659.loopKey_iff _ _ _).2 h) |>.2
  · rintro v ⟨h1, h2⟩
    exact ⟨h1.trans (P70.link_component _ v).symm, h2.trans (rch_flip (key v h1))⟩
  · rintro v ⟨h1, h2⟩
    refine ⟨h1.trans (P70.seam_component _ v).symm, h2.trans ?_⟩
    rcases next_cases (Sp x) v with ⟨h3, -⟩ | ⟨h3, h4⟩
    · rw [← h3]; exact rch_next (key v h1)
    · rw [← h4, ← h3]
      exact (rch_next (key v h1)).trans (rch_next (h3 ▸ free_inr _))

section disk
variable {D : EmbeddedDisk (Sp x)}

theorem free_of (hD : P659.Located D) {a} (h : ¬ diskCrossed D.filling.2 a) : Free x A (D.dart a) :=
  fun t ht => absurd ((hD.cross a).2 ⟨t, ht⟩) h

theorem origin_next (hD : P659.Located D) (a) :
    sideOrigin (Sp x) (D.dart (diskNext D.filling.2 a)) = sideOrigin (Sp x) (tutteFlip (Sp x) (D.dart a)) := by
  rw [← hD.flip]; exact Turn.next hD.vertex a

/-- The boundary of a disk is joined. -/
theorem rch_slot (hD : P659.Located D) {a b} (ha : Slot D.filling.2 a) (hb : Slot D.filling.2 b) :
    Rch x A (D.dart a) (D.dart b) := by
  obtain ⟨c, hc⟩ := bd_exists D.filling.2 (pos_of_dart a) 0
  have key : ∀ i b, boundaryDart D.filling.2 i = some b → Rch x A (D.dart c) (D.dart b) := by
    intro i
    induction i with
    | zero => intro b hb; cases hc.symm.trans hb; exact .refl _
    | succ i ih =>
      intro b hb
      obtain ⟨d, hd⟩ := bd_exists D.filling.2 (pos_of_dart a) i
      cases (bd_next _ hd).symm.trans hb
      have hs : Slot D.filling.2 d := ⟨i, hd⟩
      exact ((ih d hd).trans (rch_flip (free_of hD hs.uncrossed))).trans (rch_origin (origin_next hD d).symm)
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact (key i a hi).symm.trans (key j b hj)

/-- Only the loops of `S` separate the boundary of the disk from the marked flag. -/
def Near (x : PalmSample) (D : EmbeddedDisk (Sp x)) (S : Finset (P1335.Loop x)) : Prop :=
  ∀ A, A ∉ S → A ≠ P1335.center x → ∀ a, Slot D.filling.2 a → Rch x A (D.dart a) (.inl x.2.2)

theorem near_of (hD : P659.Located D) {S : Finset (P1335.Loop x)}
    (h : ∀ A, A ∉ S → A ≠ P1335.center x → ∀ a, boundaryDart D.filling.2 0 = some a → Rch x A (D.dart a) (.inl x.2.2)) :
    Near x D S := by
  intro A h1 h2 a ha
  obtain ⟨c, hc⟩ := bd_exists D.filling.2 (pos_of_dart a) 0
  exact (rch_slot hD ha ⟨0, hc⟩).trans (h A h1 h2 c hc)

theorem Near.mono {S T : Finset (P1335.Loop x)} (h : Near x D S) (hST : S ⊆ T) : Near x D T :=
  fun A h1 h2 => h A (fun h => h1 (hST h)) h2

end disk
end CriticalFK.P1779
