import CriticalFK.S48DefsFinite

/-! The pieces of a run of the peeling: their dart maps are injective, keep the
crossed darts, and have pairwise disjoint images (the final survivor included). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P713
open S48 F14

/-- The dart map is injective and keeps the crossed darts. -/
def Good {D : S08.Filling} (P : Piece D) : Prop :=
  Function.Injective P.dart ∧
    ∀ a, S03.diskCrossed P.filling.2 a ↔ S03.diskCrossed D.2 (P.dart a)

theorem good_whole (D : S08.Filling) : Good (wholePiece D) :=
  ⟨fun _ _ h => h, fun _ => Iff.rfl⟩

theorem Good.under {D : S08.Filling} {T : Piece D} (hT : Good T) {C : Piece T.filling}
    (hC : Good C) : Good (T.under C) :=
  ⟨hT.1.comp hC.1, fun a => (hC.2 a).trans (hT.2 _)⟩

theorem attach_good {D : S08.Filling} {s : Step} {C E : Piece D} (h : Attach D s C E) :
    Good C ∧ Good E ∧ ∀ a b, C.dart a ≠ E.dart b := by
  rcases s with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, E₀, r, e, hr, -, hj, hC, hE⟩ := h
    refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, ⟨fun a b hab => ?_, fun a => ?_⟩, fun a b hab => ?_⟩
    · rw [hC, hC] at hab
      exact Sum.inl.inj (Sum.inl.inj (e.injective hab))
    · rw [hC, ← hj.2.2.1]; rfl
    · rw [hE, hE] at hab
      exact r.injective (Sum.inr.inj (Sum.inl.inj (e.injective hab)))
    · rw [hE, ← hj.2.2.1]; exact hr.2.2.2.1 a
    · rw [hC, hE] at hab
      cases Sum.inl.inj (e.injective hab)
  · obtain ⟨-, E₀, r, e, hr, -, hj, hC, hE⟩ := h
    refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, ⟨fun a b hab => ?_, fun a => ?_⟩, fun a b hab => ?_⟩
    · rw [hC, hC] at hab
      exact Sum.inr.inj (Sum.inl.inj (e.injective hab))
    · rw [hC, ← hj.2.2.1]; rfl
    · rw [hE, hE] at hab
      exact r.injective (Sum.inl.inj (Sum.inl.inj (e.injective hab)))
    · rw [hE, ← hj.2.2.1]; exact hr.2.2.2.1 a
    · rw [hC, hE] at hab
      cases Sum.inl.inj (e.injective hab)
  · obtain ⟨-, -, E₀, r, e, hr, -, hj, hC, hE⟩ := h
    refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, ⟨fun a b hab => ?_, fun a => ?_⟩, fun a b hab => ?_⟩
    · rw [hC, hC] at hab
      exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (e.injective hab)))
    · rw [hC, ← hj.2.2.1]; rfl
    · rw [hE, hE] at hab
      exact r.injective (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (e.injective hab))))
    · rw [hE, ← hj.2.2.1]; exact hr.2.2.2.1 a
    · rw [hC, hE] at hab
      cases Sum.inl.inj (Sum.inl.inj (e.injective hab))

/-- No dart of `D` belongs to both pieces. -/
def Apart {D : S08.Filling} (P Q : Piece D) : Prop := ∀ a b, P.dart a ≠ Q.dart b

theorem run_good {D : S08.Filling} {T : Piece D} {b : S08.SideLengths} {w : List Step}
    {l : List (Piece D)} (h : Run D T b w l) : Good T →
    (∀ P ∈ l, Good P ∧ ∀ a, ∃ a', P.dart a = T.dart a') ∧ l.Pairwise Apart := by
  induction h with
  | stop E b h =>
    intro hE
    refine ⟨fun P hP => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hP
    exact ⟨hE, fun a => ⟨a, rfl⟩⟩
  | step T b c s w l C E hT hc hC h hr ih =>
    intro hg
    obtain ⟨gC, gE, hd⟩ := attach_good h
    obtain ⟨h1, h2⟩ := ih (hg.under gE)
    refine ⟨fun P hP => ?_, List.pairwise_cons.mpr ⟨fun P hP a a' hab => ?_, h2⟩⟩
    · rcases List.mem_cons.mp hP with rfl | hP
      · exact ⟨hg.under gC, fun a => ⟨C.dart a, rfl⟩⟩
      · refine ⟨(h1 P hP).1, fun a => ?_⟩
        obtain ⟨a', ha⟩ := (h1 P hP).2 a
        exact ⟨E.dart a', ha⟩
    · obtain ⟨a'', ha⟩ := (h1 P hP).2 a'
      rw [ha] at hab
      exact hd a a'' (hg.1 hab)

#print axioms run_good
end CriticalFK.P713
