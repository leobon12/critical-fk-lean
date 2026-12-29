import CriticalFK.P492RunDarts
import CriticalFK.P84Labels
import CriticalFK.P84Area
import CriticalFK.S48DefsNear

/-! Counting flags in a capped disk and in any embedded peeling piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P492
open S48

abbrev CrossDart (D : S08.Filling) := {a : S03.DiskDart D.2 // S03.diskCrossed D.2 a}

instance crossDart_fintype (D : S08.Filling) : Fintype (CrossDart D) := Fintype.ofFinite _

theorem crossDart_card (D : S08.Filling) : Fintype.card (CrossDart D) = 2 * S03.diskVolume D.2 := by
  rw [← Nat.card_eq_fintype_card]
  exact P84.crossed_card D.2

variable {D : S08.Filling}

theorem exists_diskFlag (F : Frame D) (a : CrossDart D) :
    ∃ t, F.cap.darts (.inl t) = .inl (.inl a.val) := by
  obtain ⟨t, ht⟩ := (F.exact.2.2.2.1 (F.cap.darts.symm (.inl (.inl a.val)))).2
    (by rw [Equiv.apply_symm_apply]; exact a.property)
  exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩

def diskFlag (F : Frame D) (a : CrossDart D) : ST1.Flag (ST4.size F.cap.index) :=
  (exists_diskFlag F a).choose

theorem diskFlag_spec (F : Frame D) (a : CrossDart D) :
    F.cap.darts (.inl (diskFlag F a)) = .inl (.inl a.val) :=
  (exists_diskFlag F a).choose_spec

theorem diskFlag_injective (F : Frame D) : Function.Injective (diskFlag F) := by
  intro a b h
  have hh := (diskFlag_spec F a).symm.trans ((congrArg (fun t => F.cap.darts (.inl t)) h).trans
    (diskFlag_spec F b))
  exact Subtype.ext (by simpa only [Sum.inl.injEq] using hh)

theorem diskFlag_cell (F : Frame D) (a : CrossDart D) :
    dartCell F.cap a.val = range (spot F.cap (diskFlag F a)) := by
  have hh := congrArg F.cap.darts.symm (diskFlag_spec F a)
  rw [Equiv.symm_apply_apply] at hh
  simp only [dartCell, ← hh]

theorem cap_flag_card (F : Frame D) :
    4 * (ST4.size F.cap.index : ℕ) = 2 * S03.diskVolume D.2 + 2 * D.1 := by
  let A := CrossDart D ⊕ (Fin (D.1 + 0) × Bool)
  have hx : ∀ y : A, ∃ t, F.cap.darts (.inl t) =
      (match y with | .inl a => .inl (.inl a.val) | .inr q => .inr q) := by
    rintro (a | q)
    · exact exists_diskFlag F a
    · obtain ⟨t, ht⟩ := (F.exact.2.2.2.1 (F.cap.darts.symm (.inr q))).2
        (by rw [Equiv.apply_symm_apply]; trivial)
      exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩
  choose f hf using hx
  have hbij : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) hab <;>
        have h := (hf _).symm.trans ((congrArg (fun t => F.cap.darts (.inl t)) hab).trans (hf _))
      · congr 1; apply Subtype.ext; simpa only [Sum.inl.injEq] using h
      · exact False.elim (by simpa using h)
      · exact False.elim (by simpa using h)
      · congr 1; simpa only [Sum.inr.injEq] using h
    · intro t
      have hcross := (F.exact.2.2.2.1 (.inl t)).1 ⟨t, rfl⟩
      cases he : F.cap.darts (.inl t) with
      | inl a =>
        cases a with
        | inl a =>
          have ha : S03.diskCrossed D.2 a := by simpa only [he, S03.ringCrossed] using hcross
          exact ⟨.inl ⟨a, ha⟩, by
            apply Sum.inl_injective
            exact F.cap.darts.injective ((hf _).trans he.symm)⟩
        | inr b => exact Fin.elim0 b
      | inr q =>
        exact ⟨.inr q, by
          apply Sum.inl_injective
          exact F.cap.darts.injective ((hf _).trans he.symm)⟩
  have h := Fintype.card_congr (Equiv.ofBijective f hbij)
  simpa [A, Fintype.card_sum, Fintype.card_prod, crossDart_card,
    P84.flag_card, mul_comm, ← mul_assoc] using h.symm

def pieceCross {P : Piece D} (hP : DartEmbedding P) (a : CrossDart P.filling) : CrossDart D :=
  ⟨P.dart a.val, (hP.2 a.val).1 a.property⟩

theorem pieceCross_injective {P : Piece D} (hP : DartEmbedding P) :
    Function.Injective (pieceCross hP) := by
  intro a b h
  exact Subtype.ext (hP.1 (congrArg Subtype.val h))

#print axioms cap_flag_card
end CriticalFK.P492
