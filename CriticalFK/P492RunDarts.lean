import CriticalFK.P492FiniteBounds

/-! Peeling pieces retain injective, disjoint dart sets and their crossing
indicators. These are the finite cells used in the area transfer. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P492
open S48

def DartEmbedding {D : S08.Filling} (P : Piece D) : Prop :=
  Function.Injective P.dart ∧ ∀ a, S03.diskCrossed P.filling.2 a ↔ S03.diskCrossed D.2 (P.dart a)

theorem whole_dartEmbedding (D : S08.Filling) : DartEmbedding (wholePiece D) :=
  ⟨Function.injective_id, fun _ => Iff.rfl⟩

theorem dartEmbedding_under {D : S08.Filling} {P : Piece D} {Q : Piece P.filling}
    (hp : DartEmbedding P) (hq : DartEmbedding Q) : DartEmbedding (P.under Q) :=
  ⟨hp.1.comp hq.1, fun a => (hq.2 a).trans (hp.2 (Q.dart a))⟩

theorem attach_dartEmbedding {D : S08.Filling} {s : F14.Step} {C E : Piece D}
    (h : Attach D s C E) : DartEmbedding C ∧ DartEmbedding E ∧
      Disjoint (range C.dart) (range E.dart) := by
  cases s with
  | bridge a j =>
    cases a with
    | left =>
      obtain ⟨-, E₀, r, e, hr, -, he, hc, hd⟩ := h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro a b hab
        simpa only [hc, Equiv.apply_eq_iff_eq, Sum.inl.injEq] using hab
      · intro a
        rw [hc]
        exact (he.2.2.1 (.inl (.inl a)))
      · intro a b hab
        simpa only [hd, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq] using hab
      · intro a
        rw [hd]
        exact (hr.2.2.2.1 a).trans (he.2.2.1 (.inl (.inr (r a))))
      · rw [disjoint_left]
        rintro z ⟨a, rfl⟩ ⟨b, hb⟩
        rw [hc, hd] at hb
        simpa only [Sum.inl.injEq, Sum.inr_ne_inl] using e.injective hb
    | right =>
      obtain ⟨-, E₀, r, e, hr, -, he, hc, hd⟩ := h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro a b hab
        simpa only [hc, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq] using hab
      · intro a
        rw [hc]
        exact he.2.2.1 (.inl (.inr a))
      · intro a b hab
        simpa only [hd, Equiv.apply_eq_iff_eq, Sum.inl.injEq] using hab
      · intro a
        rw [hd]
        exact (hr.2.2.2.1 a).trans (he.2.2.1 (.inl (.inl (r a))))
      · rw [disjoint_left]
        rintro z ⟨a, rfl⟩ ⟨b, hb⟩
        rw [hc, hd] at hb
        simpa only [Sum.inl.injEq, Sum.inl_ne_inr] using e.injective hb
  | face a rs =>
    obtain ⟨-, -, E₀, r, e, hr, -, he, hc, hd⟩ := h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      simpa only [hc, Equiv.apply_eq_iff_eq, Sum.inl.injEq] using hab
    · intro a
      rw [hc]
      exact he.2.2.1 (.inl (.inl (.inl a)))
    · intro a b hab
      simpa only [hd, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq] using hab
    · intro a
      rw [hd]
      exact (hr.2.2.2.1 a).trans (he.2.2.1 (.inl (.inl (.inr (r a)))))
    · rw [disjoint_left]
      rintro z ⟨a, rfl⟩ ⟨b, hb⟩
      rw [hc, hd] at hb
      simpa only [Sum.inl.injEq, Sum.inr_ne_inl] using e.injective hb

theorem run_dartEmbedding {D : S08.Filling} {P : Piece D} {b w l}
    (h : Run D P b w l) (hp : DartEmbedding P) :
    ∀ Q ∈ l, DartEmbedding Q ∧ range Q.dart ⊆ range P.dart := by
  induction h with
  | stop P b hb => simpa using And.intro hp (Subset.refl (range P.dart))
  | step P b c a w l C E hP hc hC ha hr ih =>
    obtain ⟨heC, heE, -⟩ := attach_dartEmbedding ha
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ⟨dartEmbedding_under hp heC, by rintro z ⟨a, rfl⟩; exact ⟨C.dart a, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := ih (dartEmbedding_under hp heE) Q hQ
      exact ⟨h1, h2.trans (by rintro z ⟨a, rfl⟩; exact ⟨E.dart a, rfl⟩)⟩

theorem run_disjoint {D : S08.Filling} {P : Piece D} {b w l}
    (h : Run D P b w l) (hp : DartEmbedding P) :
    ∀ (i j : ℕ) (Q R : Piece D), l[i]? = some Q → l[j]? = some R → i ≠ j →
      Disjoint (range Q.dart) (range R.dart) := by
  induction h with
  | stop P b hb =>
    intro i j Q R hi hj hij
    have hi0 : i = 0 := by cases i <;> simp_all
    have hj0 : j = 0 := by cases j <;> simp_all
    exact (hij (hi0.trans hj0.symm)).elim
  | step P b c a w l C E hP hc hC ha hr ih =>
    obtain ⟨heC, heE, hCE⟩ := attach_dartEmbedding ha
    have hdis : Disjoint (range (P.under C).dart) (range (P.under E).dart) := by
      rw [disjoint_left]
      rintro z ⟨a, rfl⟩ ⟨b, hb⟩
      exact Set.disjoint_left.1 hCE ⟨a, rfl⟩ ⟨b, hp.1 hb⟩
    intro i j Q R hi hj hij
    cases i with
    | zero =>
      have hQ : P.under C = Q := by simpa using hi
      subst Q
      cases j with
      | zero => exact (hij rfl).elim
      | succ j =>
        have hm : R ∈ l := List.mem_of_getElem? (by simpa using hj)
        exact hdis.mono_right ((run_dartEmbedding hr (dartEmbedding_under hp heE) R hm).2)
    | succ i =>
      cases j with
      | zero =>
        have hR : P.under C = R := by simpa using hj
        subst R
        have hm : Q ∈ l := List.mem_of_getElem? (by simpa using hi)
        exact (hdis.mono_right ((run_dartEmbedding hr (dartEmbedding_under hp heE) Q hm).2)).symm
      | succ j =>
        exact ih (dartEmbedding_under hp heE) i j Q R
          (by simpa using hi) (by simpa using hj) (fun he => hij (congrArg Nat.succ he))

#print axioms run_disjoint
#print axioms run_dartEmbedding
end CriticalFK.P492
