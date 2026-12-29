import CriticalFK.P84Weights

/-! The loop quotient equivalences underlying the incidence decomposition. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open Equiv ST1 S03 P84
open P84.RingData

def loopIso {X Z : Type} [Finite X] [Finite Z] {a p : Perm X} {cr : X → Prop}
    {a' p' : Perm Z} {cr' : Z → Prop} (f : X ≃ Z) (h : Iso a p cr a' p' cr' f) :
    LoopSet a p cr ≃ LoopSet a' p' cr' :=
  Quot.congr (f.subtypeEquiv h.cross) fun x y =>
    or_congr (sameCycle_iso f h.face _ _) (by
      change a x.val = y.val ↔ a' (f x.val) = f y.val
      rw [← h.flip, f.injective.eq_iff])

lemma loopIso_mk {X Z : Type} [Finite X] [Finite Z] {a p : Perm X} {cr : X → Prop}
    {a' p' : Perm Z} {cr' : Z → Prop} (f : X ≃ Z) (h : Iso a p cr a' p' cr' f)
    (x : X) (hx : cr x) :
    loopIso f h (Quot.mk _ ⟨x, hx⟩) = Quot.mk _ ⟨f x, (h.cross x).1 hx⟩ := rfl

def loopSum {X Z : Type} [Finite X] [Finite Z] (a p : Perm X) (a' p' : Perm Z)
    (cr : X ⊕ Z → Prop) : LoopSet (X := X ⊕ Z) (sumCongr a a') (sumCongr p p') cr ≃
      LoopSet a p (fun x => cr (.inl x)) ⊕ LoopSet a' p' (fun x => cr (.inr x)) := by
  have hl : ∀ (x : X) (y : X ⊕ Z), (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inl x) y → ∃ x', y = .inl x' ∧ p.SameCycle x x' :=
    fun x y h => same_forward (fun y => ∃ x', y = .inl x' ∧ p.SameCycle x x')
      (by rintro _ ⟨x', rfl, h⟩; exact ⟨_, rfl, h.apply_right⟩) h ⟨x, rfl, .rfl⟩
  have hr : ∀ (x : Z) (y : X ⊕ Z), (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inr x) y → ∃ x', y = .inr x' ∧ p'.SameCycle x x' :=
    fun x y h => same_forward (fun y => ∃ x', y = .inr x' ∧ p'.SameCycle x x')
      (by rintro _ ⟨x', rfl, h⟩; exact ⟨_, rfl, h.apply_right⟩) h ⟨x, rfl, .rfl⟩
  have hl' : ∀ x x', p.SameCycle x x' → (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inl x) (.inl x') :=
    fun x x' h => same_forward (fun x' => (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inl x) (.inl x'))
      (fun x' h => h.apply_right) h .rfl
  have hr' : ∀ x x', p'.SameCycle x x' → (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inr x) (.inr x') :=
    fun x x' h => same_forward (fun x' => (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inr x) (.inr x'))
      (fun x' h => h.apply_right) h .rfl
  let f : {y // cr y} → LoopSet a p (fun x => cr (.inl x)) ⊕ LoopSet a' p' (fun x => cr (.inr x)) :=
    fun y => match y with
    | ⟨.inl x, h⟩ => .inl (Quot.mk _ ⟨x, h⟩)
    | ⟨.inr x, h⟩ => .inr (Quot.mk _ ⟨x, h⟩)
  refine ⟨Quot.lift f ?_, Sum.elim
    (Quot.lift (fun x => Quot.mk _ ⟨.inl x.val, x.property⟩) ?_)
    (Quot.lift (fun x => Quot.mk _ ⟨.inr x.val, x.property⟩) ?_), ?_, ?_⟩
  · rintro ⟨x | x, hx⟩ ⟨y, hy⟩ (h | h)
    · obtain ⟨x', rfl, h'⟩ := hl _ _ h
      exact congrArg Sum.inl (Quot.sound (Or.inl h'))
    · change Sum.inl (a x) = y at h
      subst h
      exact congrArg Sum.inl (Quot.sound (Or.inr rfl))
    · obtain ⟨x', rfl, h'⟩ := hr _ _ h
      exact congrArg Sum.inr (Quot.sound (Or.inl h'))
    · change Sum.inr (a' x) = y at h
      subst h
      exact congrArg Sum.inr (Quot.sound (Or.inr rfl))
  · rintro x y (h | h)
    · exact Quot.sound (Or.inl (hl' _ _ h))
    · exact Quot.sound (Or.inr (congrArg Sum.inl h))
  · rintro x y (h | h)
    · exact Quot.sound (Or.inl (hr' _ _ h))
    · exact Quot.sound (Or.inr (congrArg Sum.inr h))
  · rintro ⟨x | x, hx⟩ <;> rfl
  · rintro (x | x) <;> (obtain ⟨x, rfl⟩ := Quot.exists_rep x; rfl)

def loopGlue {R I : Type} [Finite R] [Finite I] (G : RingData R I) (i₀ : I)
    (cr : G.Y → Prop) (h1 : ∀ i b, cr (.inr (i, b))) (h2 : ∀ i, ¬ cr (.inl (G.base i))) :
    LoopSet G.flipP G.nextP cr ≃ Option (LoopSet G.a G.p (fun x => cr (.inl x))) := by
  have hout : ∀ x, cr (.inl x) → ∀ i, G.base i ≠ x := by
    rintro x hx i rfl; exact h2 i hx
  have hl : ∀ x y, cr (.inl x) → G.nextP.SameCycle (.inl x) y →
      ∃ x', y = .inl x' ∧ G.p.SameCycle x x' := by
    intro x y hx h
    obtain ⟨x', h3, -, h4⟩ := same_forward (p := G.nextP)
      (fun y => ∃ x', y = .inl x' ∧ (∀ i, G.base i ≠ x') ∧ G.p.SameCycle x x')
      (by rintro _ ⟨x', rfl, h3, h⟩
          exact ⟨_, G.gNext_out x' h3, G.p_out x' h3, h.apply_right⟩) h ⟨x, rfl, hout x hx, .rfl⟩
    exact ⟨x', h3, h4⟩
  have hl' : ∀ x x', cr (.inl x) → G.p.SameCycle x x' → G.nextP.SameCycle (.inl x) (.inl x') := by
    intro x x' hx h
    refine (same_forward (p := G.p)
      (fun x' => (∀ i, G.base i ≠ x') ∧ G.nextP.SameCycle (.inl x) (.inl x')) ?_ h
        ⟨hout x hx, .rfl⟩).2
    rintro x' ⟨h3, h⟩
    refine ⟨G.p_out x' h3, ?_⟩
    have := h.apply_right
    change G.nextP.SameCycle _ (G.gNext (.inl x')) at this
    rwa [G.gNext_out x' h3] at this
  let q : (y : G.Y) → cr y → LoopSet G.flipP G.nextP cr := fun y h => Quot.mk _ ⟨y, h⟩
  have hsame : ∀ i, q (.inr (i, true)) (h1 _ _) = q (.inr (i, false)) (h1 _ _) := by
    intro i
    have h : q (.inr (i, G.w i)) (h1 _ _) = q (.inr (i, !G.w i)) (h1 _ _) := by
      refine Quot.sound (Or.inl ?_)
      have : G.nextP.SameCycle (.inr (i, G.w i)) (G.gNext (.inr (i, G.w i))) :=
        (Perm.SameCycle.refl G.nextP _).apply_right
      rwa [G.gNext_same] at this
    cases hw : G.w i <;> rw [hw] at h
    · exact h.symm
    · exact h
  have hring : ∀ i b, q (.inr (i, b)) (h1 _ _) = q (.inr (i₀, true)) (h1 _ _) := by
    have ht : ∀ i, q (.inr (i, true)) (h1 _ _) = q (.inr (i₀, true)) (h1 _ _) := by
      refine fun i => G.ind_fwd (Q := fun i => q (.inr (i, true)) (h1 _ _) =
        q (.inr (i₀, true)) (h1 _ _)) (j := i₀) (fun i hi => ?_) rfl i
      rw [hsame, ← hi]
      have h : LoopRel G.flipP G.nextP cr ⟨.inr (i, true), h1 _ _⟩ ⟨.inr (G.s i, false), h1 _ _⟩ :=
        Or.inr rfl
      exact (Quot.sound h).symm
    rintro i (_ | _)
    · rw [← hsame, ht]
    · exact ht i
  let f : {y // cr y} → Option (LoopSet G.a G.p (fun x => cr (.inl x))) :=
    fun y => match y with
    | ⟨.inl x, h⟩ => some (Quot.mk _ ⟨x, h⟩)
    | ⟨.inr _, _⟩ => none
  refine ⟨Quot.lift f ?_, fun o => o.elim (q (.inr (i₀, true)) (h1 _ _))
    (Quot.lift (fun x => q (.inl x.val) x.property) ?_), ?_, ?_⟩
  · rintro ⟨x | x, hx⟩ ⟨y, hy⟩ (h | h)
    · obtain ⟨x', rfl, h'⟩ := hl _ _ hx h
      exact congrArg some (Quot.sound (Or.inl h'))
    · change Sum.inl (G.a x) = y at h
      subst h
      exact congrArg some (Quot.sound (Or.inr rfl))
    · rcases y with y | y
      · obtain ⟨x', h3, -⟩ := hl _ _ hy h.symm
        cases h3
      · rfl
    · rcases x with ⟨i, _ | _⟩ <;> (cases h; rfl)
  · rintro x y (h | h)
    · exact Quot.sound (Or.inl (hl' _ _ x.property h))
    · exact Quot.sound (Or.inr (congrArg Sum.inl h))
  · rintro ⟨x | ⟨i, b⟩, hx⟩
    · rfl
    · exact (hring i b).symm
  · rintro (_ | x)
    · rfl
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x; rfl

lemma loopSum_inl {X Z : Type} [Finite X] [Finite Z] (a p : Perm X) (a' p' : Perm Z)
    (cr : X ⊕ Z → Prop) (x : X) (hx : cr (.inl x)) :
    loopSum a p a' p' cr (Quot.mk _ ⟨.inl x, hx⟩) = .inl (Quot.mk _ ⟨x, hx⟩) := rfl

lemma loopSum_inr {X Z : Type} [Finite X] [Finite Z] (a p : Perm X) (a' p' : Perm Z)
    (cr : X ⊕ Z → Prop) (x : Z) (hx : cr (.inr x)) :
    loopSum a p a' p' cr (Quot.mk _ ⟨.inr x, hx⟩) = .inr (Quot.mk _ ⟨x, hx⟩) := rfl

lemma loopGlue_inner {R I : Type} [Finite R] [Finite I] (G : RingData R I) (i₀ : I)
    (cr : G.Y → Prop) (h1 : ∀ i b, cr (.inr (i, b))) (h2 : ∀ i, ¬ cr (.inl (G.base i)))
    (x : R) (hx : cr (.inl x)) :
    loopGlue G i₀ cr h1 h2 (Quot.mk _ ⟨.inl x, hx⟩) = some (Quot.mk _ ⟨x, hx⟩) := rfl

lemma loopGlue_ring {R I : Type} [Finite R] [Finite I] (G : RingData R I) (i₀ : I)
    (cr : G.Y → Prop) (h1 : ∀ i b, cr (.inr (i, b))) (h2 : ∀ i, ¬ cr (.inl (G.base i)))
    (i : I) (b : Bool) :
    loopGlue G i₀ cr h1 h2 (Quot.mk _ ⟨.inr (i, b), h1 i b⟩) = none := rfl

end CriticalFK.P491
