import CriticalFK.P1335Plan
import CriticalFK.P84RingCut
import CriticalFK.P660MixedLaw

/-! P1778: the loops of the finite sphere form a tree seen from the marked loop (`P1335.Gap2`).

The two sides of a loop are not needed. Write `Near A y` if `y` is joined to the marked flag without crossing `A`. The set of all darts is
connected under the two Tutte permutations (`conn`), and a loop `B ≠ A` lies on one side of `A` (`near_loop`). If `A` separates `B`, a path
without `A` from the root never meets `B`, so `Near A ⊆ Near B` (`near_mono`): transitivity. A nonempty set of darts which contains the root and
is closed is everything: this gives asymmetry (`Near A = Near B` meets neither loop) and comparability (`Near A ∪ Near B`). -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P1778
open I01 P1335 ST1 S03

variable {x : PalmSample}

def Near (A : Loop x) (y : TutteSide (P1177.sphere x)) : Prop :=
  (sideGraph x A).Reachable y (.inl x.2.2)

theorem near_adj {A : Loop x} {a b : TutteSide (P1177.sphere x)}
    (h : tutteNext _ (tutteFlip _ a) = b ∨ (tutteFlip _ a = b ∧ ∀ t, a = .inl t → loopAt x t ≠ A)) :
    Near A b ↔ Near A a := by
  by_cases e : a = b
  · rw [e]
  · have h1 : (sideGraph x A).Adj a b := ⟨e, .inl h⟩
    exact ⟨fun h => h1.reachable.trans h, fun h => h1.symm.reachable.trans h⟩

theorem near_base (A : Loop x) (a : TutteSide (P1177.sphere x)) :
    Near A (tutteNext _ (tutteFlip _ a)) ↔ Near A a := near_adj (.inl rfl)

theorem near_flip {A : Loop x} {a : TutteSide (P1177.sphere x)} (h : ∀ t, a = .inl t → loopAt x t ≠ A) :
    Near A (tutteFlip _ a) ↔ Near A a := near_adj (.inr ⟨rfl, h⟩)

theorem near_next {A : Loop x} {a : TutteSide (P1177.sphere x)} (h : ∀ t, a = .inl t → loopAt x t ≠ A) :
    Near A (tutteNext _ a) ↔ Near A a := by
  have := near_base A (tutteFlip _ a)
  rw [P70.tutteFlip_involutive] at this
  exact this.trans (near_flip h)

/-- A set of darts which contains the marked one and is closed under both permutations is everything. -/
theorem conn (U : TutteSide (P1177.sphere x) → Prop) (h0 : U (.inl x.2.2))
    (h1 : ∀ a, U (tutteNext _ (tutteFlip _ a)) ↔ U a) (h2 : ∀ a, U (tutteFlip _ a) ↔ U a) (y) : U y := by
  have h3 : ∀ a, U (tutteNext _ a) = U a := fun a => propext <| by
    have := h1 (tutteFlip _ a)
    rw [P70.tutteFlip_involutive] at this
    exact this.trans (h2 a)
  have := P84.orbS_inv _ _ U (fun a => propext (h2 a)) h3
    ((P84.side_facts P70.U3_tutte_of x.2.1.1.1).conn (.inl x.2.2) y)
  exact this ▸ h0

theorem loop_link (t : Flag (ST4.size x.1)) : loopAt x (across (P1177.sphere x).1.val 1 t) = loopAt x t :=
  P70.link_component _ t

theorem loop_seam (t : Flag (ST4.size x.1)) : loopAt x (seam (P1177.sphere x) t) = loopAt x t :=
  P70.seam_component _ t

theorem near_seam {A : Loop x} {t : Flag (ST4.size x.1)} (h : loopAt x t ≠ A) :
    Near A (.inl (seam (P1177.sphere x) t)) ↔ Near A (.inl t) := by
  by_cases hf : P70.firstFlag (P1177.sphere x) t
  · have := near_next (A := A) (a := .inl t) (by rintro u ⟨⟩; exact h)
    rwa [P70.tutteNext_first _ _ hf] at this
  · have := near_next (A := A) (a := .inl (seam (P1177.sphere x) t))
      (by rintro u ⟨⟩; rwa [loop_seam])
    rw [P70.tutteNext_first _ _ ((P70.firstFlag_seam _ _).2 hf), P70.seam_involutive] at this
    exact this.symm

/-- A loop different from `A` lies on one side of `A`. -/
theorem near_loop {A : Loop x} {t u : Flag (ST4.size x.1)} (h : loopAt x t ≠ A) (e : loopAt x u = loopAt x t) :
    Near A (.inl u) ↔ Near A (.inl t) := by
  have key : ∀ a, (loopAt x (across (P1177.sphere x).1.val 1 a) ≠ A ∧ Near A (.inl (across (P1177.sphere x).1.val 1 a))) =
      (loopAt x a ≠ A ∧ Near A (.inl a)) := fun a => propext <| by
    rw [loop_link]
    exact and_congr_right fun h => near_flip (a := .inl a) (by rintro u ⟨⟩; exact h)
  have key2 : ∀ a, (loopAt x (seam (P1177.sphere x) a) ≠ A ∧ Near A (.inl (seam (P1177.sphere x) a))) =
      (loopAt x a ≠ A ∧ Near A (.inl a)) := fun a => propext <| by
    rw [loop_seam]
    exact and_congr_right fun h => near_seam h
  have := P70.reachable_invariant (interfaceGraph (P1177.sphere x).1.val (P1177.sphere x).2)
    (fun a => loopAt x a ≠ A ∧ Near A (.inl a)) (fun a b hab => by
      rcases hab.2 with (h | h) | (h | h)
      · rw [← h]; exact (key a).symm
      · rw [← h]; exact (key2 a).symm
      · rw [← h]; exact key b
      · rw [← h]; exact key2 b) (SimpleGraph.ConnectedComponent.eq.mp e)
  have h' : loopAt x u ≠ A := e ▸ h
  simpa [h, h'] using this

theorem near_mono {A B : Loop x} (h : Sep x A B) {y} (hy : Near A y) : Near B y := by
  obtain ⟨p⟩ := hy
  generalize hr : (Sum.inl x.2.2 : TutteSide (P1177.sphere x)) = r at p
  induction p with
  | nil => rw [← hr]; exact .refl _
  | @cons a b c hab p ih =>
    have hb : Near A b := by rw [Near, hr]; exact ⟨p⟩
    have ha : Near A a := hab.reachable.trans hb
    have ih := ih hr
    rcases hab.2 with (h1 | ⟨h1, -⟩) | (h1 | ⟨h1, -⟩)
    · exact (near_adj (.inl h1)).1 ih
    · exact (near_adj (.inr ⟨h1, by rintro t rfl e; exact h.2.2 t e ha⟩)).1 ih
    · exact (near_adj (.inl h1)).2 ih
    · exact (near_adj (.inr ⟨h1, by rintro t rfl e; exact h.2.2 t e hb⟩)).2 ih

theorem flag_of (L : Loop x) : ∃ t, loopAt x t = L := L.exists_rep

theorem sep_asymm {A B : Loop x} (h : Sep x A B) (h' : Sep x B A) : False := by
  obtain ⟨t, ht⟩ := flag_of A
  refine h'.2.2 t ht (near_mono h ?_)
  refine conn (Near A) (.refl _) (near_base A) (fun a => ?_) _
  by_cases ha : ∃ t, a = .inl t ∧ loopAt x t = A
  · obtain ⟨s, rfl, hs⟩ := ha
    exact iff_of_false (fun h1 => h'.2.2 _ ((loop_link s).trans hs) (near_mono h h1))
      (fun h1 => h'.2.2 s hs (near_mono h h1))
  · exact near_flip fun s h1 h2 => ha ⟨s, h1, h2⟩

theorem sep_trans {A B D : Loop x} (h : Sep x A B) (h' : Sep x B D) : Sep x A D :=
  ⟨by rintro rfl; exact sep_asymm h h', h.2.1, fun t ht h1 => h'.2.2 t ht (near_mono h h1)⟩

/-- If `A` does not separate `B`, then `B` lies on the side of the marked loop. -/
theorem near_of_not {A B : Loop x} (hne : A ≠ B) (hA : A ≠ center x) (h : ¬ Sep x A B) {t} (ht : loopAt x t = B) :
    Near A (.inl t) := by
  by_contra h1
  exact h ⟨hne, hA, fun u hu h2 => h1 ((near_loop (by rw [hu]; exact hne.symm) (ht.trans hu.symm)).2 h2)⟩

theorem sep_comparable {A B D : Loop x} (h : Sep x A D) (h' : Sep x B D) : A = B ∨ Sep x A B ∨ Sep x B A := by
  by_contra hn
  push Not at hn
  obtain ⟨hne, h1, h2⟩ := hn
  have hB : ∀ t, loopAt x t = B → Near A (.inl t) := fun t => near_of_not hne h.2.1 h1
  have hA : ∀ t, loopAt x t = A → Near B (.inl t) := fun t => near_of_not (Ne.symm hne) h'.2.1 h2
  obtain ⟨t, ht⟩ := flag_of D
  refine (conn (fun y => Near A y ∨ Near B y) (.inl (.refl _))
    (fun a => or_congr (near_base A a) (near_base B a)) (fun a => ?_) (.inl t)).elim (h.2.2 t ht) (h'.2.2 t ht)
  by_cases ha : ∃ t, a = .inl t ∧ loopAt x t = A
  · obtain ⟨s, rfl, hs⟩ := ha
    exact iff_of_true (.inr (hA _ ((loop_link s).trans hs))) (.inr (hA s hs))
  by_cases hb : ∃ t, a = .inl t ∧ loopAt x t = B
  · obtain ⟨s, rfl, hs⟩ := hb
    exact iff_of_true (.inl (hB _ ((loop_link s).trans hs))) (.inl (hB s hs))
  exact or_congr (near_flip fun s h1 h2 => ha ⟨s, h1, h2⟩) (near_flip fun s h1 h2 => hb ⟨s, h1, h2⟩)

theorem sum_size (x : PalmSample) : ∑ L, size x L = 2 * (x.1 + 1) := by
  have h : Fintype.card (Flag (ST4.size x.1)) = ∑ L : Loop x, (P70.interfaceFlags (P1177.sphere x) L).card :=
    Finset.card_eq_sum_card_fiberwise (f := loopAt x) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  have h2 : Fintype.card (Flag (ST4.size x.1)) = (x.1 + 1) * 2 * 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; rfl
  have h3 : ∑ L : Loop x, (P70.interfaceFlags (P1177.sphere x) L).card = 2 * ∑ L, size x L := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => P70.interface_flags_count _ L
  omega

theorem Gap2_of : CriticalFK.P1335.Gap2 := fun x =>
  ⟨fun _ _ _ => sep_trans, fun _ _ => sep_asymm, fun _ _ _ => sep_comparable, sum_size x⟩

end CriticalFK.P1778
