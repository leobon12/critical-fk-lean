import CriticalFK.P2180Make
import CriticalFK.P2176

/-! P2180: the finite end of the plan. Two pairs of interfaces with the same drawing have the same branches (`same_of`); the drawings of a passage and a piece which runs on (`run_drawn`); one source and one target of two blocks (`branches_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2180
open I01 S08 P1548 P2153 P1645 P1647

/-- `P2153.SameBranches` for one pair of interfaces. -/
def SameB (P : ℕ → ℝ) (S T S' T' : ℕ → List (ℕ × ℕ)) : Prop :=
  (∀ᶠ n in atTop, transportReversed (S n) (T n) = transportReversed (S' n) (T' n) ∧ (transportValues (S n) (T n) (transportReversed (S n) (T n))).length = (transportValues (S' n) (T' n) (transportReversed (S' n) (T' n))).length) ∧
    ∀ ρ : ℕ, Agree (fun n => ((((transportValues (S n) (T n) (transportReversed (S n) (T n)))[ρ]?).getD 0 : ℤ) : ℝ) / P n) fun n => ((((transportValues (S' n) (T' n) (transportReversed (S' n) (T' n)))[ρ]?).getD 0 : ℤ) : ℝ) / P n

variable {P : ℕ → ℝ} {S T S' T' : ℕ → List (ℕ × ℕ)} {σ σ' : Bool} {A : Finset Arc} {X : Finset ℝ}

theorem same_of (hP : Tendsto P atTop atTop) (D : Drawn P S T σ A X) (D' : Drawn P S' T' σ' A X) (h : A.Nonempty → σ = σ') (hS : ∀ n, (S n).Pairwise fun a b => a.2 < b.2) (hS' : ∀ n, (S' n).Pairwise fun a b => a.2 < b.2) :
    SameB P S T S' T' := by
  obtain ⟨h1,h2⟩ := D.branches hP hS
  obtain ⟨h1',h2'⟩ := D'.branches hP hS'
  have e : (if A.Nonempty then σ else false) = if A.Nonempty then σ' else false := by split_ifs with k; exacts [h k,rfl]
  refine ⟨?_,fun ρ a b ha hb => ?_⟩
  · filter_upwards [h1, h1'] with n k k'
    exact ⟨by rw [k.1, k'.1, e],by rw [k.2, k'.2]⟩
  · have k := h2 ρ
    rw [e] at k
    exact (tendsto_nhds_unique ha k).trans (tendsto_nhds_unique hb (h2' ρ)).symm

theorem drawn_nil (h : ∀ n d b, ¬ Con (S n) (T n) d b) : Drawn P S T false ∅ ∅ :=
  ⟨⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,by simp,by simp,by simp,.of_forall fun n d b => by simp [h n d b]⟩,.of_forall fun n d b b' k => (h n d b k).elim,by simp,by simp,by simp,by simp⟩

section Blocks
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω}

/-- **The drawings of a passage and a piece which runs on**, from the three statements about its long arcs. -/
theorem run_drawn (E : Env y.primary b.ω b.h b.u) {i j : ℕ} {P Q : Part} (hP : Reads b.r.1.1 (mosaicRequests b.h) b.u i P) (hQ : Reads b.r.1.1 (mosaicRequests b.h) b.u j Q) (h1 : IsSweep P) (h2 : Runs Q)
    (g1 : ∀ k < 2, ∀ l < 2, ∀ σ, Shape y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ → NoShort y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ)
    (g2 : ∀ k < 2, ∀ l < 2, ∀ σ, Shape y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ → Straight y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ)
    (g3 : ∀ k < 2, ∀ σ : ℕ → Bool, (∀ l < 2, Shape y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) (σ l)) → Tip y.primary.scale (b.face y (i,true,k)) (fun l => b.face y (j,false,l)) σ (Lead b.r.1.1 Q)) :
    RunDrawn y b i j Q := by
  have hs := E.set.ready.base.scale
  have hi : ∃ n t u, (mosaicRequests b.h)[i]? = some (.sweep n t u) := by
    cases P with
    | sweep a e f => obtain ⟨A,t,t',h,-⟩ := hP; exact ⟨_,_,_,h⟩
    | _ => exact h1.elim
  obtain ⟨n,t,u,hi⟩ := hi
  have hj : (∃ a t' u', (mosaicRequests b.h)[j]? = some (.sweep a t' u')) ∨ ∃ a t', (mosaicRequests b.h)[j]? = some (.terminal a t') := by
    cases Q with
    | sweep a e f => obtain ⟨A,t,t',h,-⟩ := hQ; exact .inl ⟨_,_,_,h⟩
    | rest a e => obtain ⟨A,t,h,-⟩ := hQ; exact .inr ⟨_,_,h⟩
    | _ => exact h2.elim
  have sh : ∀ k l, ∃ σ, k < 2 → Shape y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ := fun k l => by
    by_cases hk : k < 2
    · obtain ⟨σ,h⟩ := shape_of E hi hk l hj; exact ⟨σ,fun _ => h⟩
    · exact ⟨false,fun h => (hk h).elim⟩
  choose σ hσ using sh
  have key : ∀ k, ∃ (A : ℕ → Finset Arc) (X : ℕ → Finset ℝ), k < 2 → _ := fun k => by
    by_cases hk : k < 2
    · obtain ⟨A,X,h⟩ := runs_of hs (T := fun l => b.face y (j,false,l)) (fun l _ => hσ k l hk) (fun l hl => g1 k hk l hl _ (hσ k l hk)) (fun l hl => g2 k hk l hl _ (hσ k l hk)) (g3 k hk (σ k) fun l _ => hσ k l hk)
      exact ⟨A,X,fun _ => h⟩
    · exact ⟨fun _ => ∅,fun _ => ∅,fun h => (hk h).elim⟩
  choose A X hD using key
  exact ⟨σ,A,X,fun k hk l hl => hD k hk l hl⟩

theorem touch_same {A : Finset Arc} (h : A.Nonempty → σ = σ') (x : ℝ) : Touch σ A x ↔ Touch σ' A x := by
  rcases A.eq_empty_or_nonempty with rfl | k
  · simp [Touch]
  · rw [h k]

/-- One source and one target of the two blocks. -/
theorem branches_same (hP : Tendsto y.primary.scale atTop atTop) {i i' j j' : ℕ} {P P' Q Q' : Part} {W : Set ℂ} (hc : ∀ k < 2, ∀ l < 2, ∀ σ o φ, b.Common y (i,true,k) (j,false,l) σ o φ ↔ b'.Common y (i',true,k) (j',false,l) σ o φ)
    (r1 : Reads b.r.1.1 (mosaicRequests b.h) b.u i P) (r1' : Reads b'.r.1.1 (mosaicRequests b'.h) b'.u i' P') (r2 : Reads b.r.1.1 (mosaicRequests b.h) b.u j Q) (r2' : Reads b'.r.1.1 (mosaicRequests b'.h) b'.u j' Q')
    (s1 : SamePart W b.r b'.r P P') (s2 : SamePart W b.r b'.r Q Q') (hi : b.isChunk i = false)
    (f1 : IsSweep P → ∀ k < 2, ∃ L, Full y.primary.scale (b.face y (i,true,k)) L) (f2 : IsSweep P' → ∀ k < 2, ∃ L, Full y.primary.scale (b'.face y (i',true,k)) L)
    (d1 : IsSweep P → Runs Q → RunDrawn y b i j Q) (d2 : IsSweep P' → Runs Q' → RunDrawn y b' i' j' Q') (e1 : IsSweep P → Jumps Q → JumpDrawn y b i j) (e2 : IsSweep P' → Jumps Q' → JumpDrawn y b' i' j')
    (g5 : Runs Q → ∀ ℓ < 2, (Lead b.r.1.1 Q ℓ ↔ Lead b'.r.1.1 Q' ℓ))
    (g6 : IsSweep P → Jumps Q → ∀ k < 2, ∀ l < 2, ∀ x, Meets y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) x ↔ Meets y.primary.scale (b'.face y (i',true,k)) (b'.face y (j',false,l)) x) :
    SameBranches y b b' i j i' j' := by
  suffices key : ∀ k < 2, ∀ l < 2, SameB y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) (b'.face y (i',true,k)) (b'.face y (j',false,l)) from key
  by_cases hs : IsSweep P
  · have hs' : IsSweep P' := by cases P <;> cases P' <;> first | exact s1.elim | exact hs.elim | trivial
    have srt : ∀ k < 2, ∀ n, (b.face y (i,true,k) n).Pairwise fun a b => a.2 < b.2 := fun k hk => (f1 hs k hk).choose_spec.1
    have srt' : ∀ k < 2, ∀ n, (b'.face y (i',true,k) n).Pairwise fun a b => a.2 < b.2 := fun k hk => (f2 hs' k hk).choose_spec.1
    have kinds : Runs Q ∧ Runs Q' ∨ Jumps Q ∧ Jumps Q' ∨ (∃ e f, Q = .central e f) ∧ ∃ e f, Q' = .central e f := by
      cases Q <;> cases Q' <;> first | exact s2.elim | exact .inl ⟨trivial,trivial⟩ | exact .inr (.inl ⟨trivial,trivial⟩) | exact .inr (.inr ⟨⟨_,_,rfl⟩,_,_,rfl⟩)
    rcases kinds with ⟨q,q'⟩ | ⟨q,q'⟩ | ⟨⟨_,_,rfl⟩,_,_,rfl⟩
    · obtain ⟨σ,A,X,D⟩ := d1 hs q
      obtain ⟨σ',A',X',D'⟩ := d2 hs' q'
      have hA : ∀ k < 2, ∀ l < 2, A k l = A' k l ∧ ((A k l).Nonempty → σ k l = σ' k l) := fun k hk l hl =>
        arcs_same (D k hk l hl).1 (D' k hk l hl).1 hP (f1 hs k hk).choose_spec (f2 hs' k hk).choose_spec fun τ o φ => hc k hk l hl τ o φ
      have hT : ∀ k < 2, ∀ l < 2, ∀ x, Touch (σ k l) (A k l) x ↔ Touch (σ' k l) (A' k l) x := fun k hk l hl x => by
        rw [← (hA k hk l hl).1]; exact touch_same (hA k hk l hl).2 x
      intro k hk l hl
      have hX : X k l = X' k l := by
        ext x
        rw [(D k hk l hl).2, (D' k hk l hl).2]
        refine exists_congr fun ℓ => and_congr_right fun h1 => and_congr_right fun _ => ?_
        rw [g5 q ℓ h1, hT k hk ℓ h1, hT k hk l hl]
      have DD := (D' k hk l hl).1
      rw [← (hA k hk l hl).1, ← hX] at DD
      exact same_of hP (D k hk l hl).1 DD (hA k hk l hl).2 (srt k hk) (srt' k hk)
    · intro k hk l hl
      obtain ⟨X,D⟩ := e1 hs q k hk l hl
      obtain ⟨X',D'⟩ := e2 hs' q' k hk l hl
      obtain rfl : X = X' := by
        ext x
        rw [mem_lone D hP, mem_lone D' hP]
        exact g6 hs q k hk l hl x
      exact same_of hP D D' (fun _ => rfl) (srt k hk) (srt' k hk)
    · intro k hk l hl
      obtain ⟨t,t',h,-⟩ := r2
      obtain ⟨v,v',h',-⟩ := r2'
      refine same_of hP (drawn_nil fun n d c => ?_) (drawn_nil fun n d c => ?_) (fun _ => rfl) (srt k hk) (srt' k hk)
      · rintro ⟨_,_,k⟩
        rw [show b.face y (j,false,l) n = [] from P2176.central_none h l] at k; cases k
      · rintro ⟨_,_,k⟩
        rw [show b'.face y (j',false,l) n = [] from P2176.central_none h' l] at k; cases k
  · have hs' : ¬ IsSweep P' := by cases P <;> cases P' <;> first | exact s1.elim | exact (hs trivial).elim | exact id
    have hi' : b'.isChunk i' = false := by
      obtain ⟨q,q',a,c,e⟩ := kind_of (W := W) r1 r1' s1
      unfold Block.isChunk at hi ⊢
      rw [show (mosaicRequests b.e.1.key.requests)[i]? = _ from a] at hi
      rw [show (mosaicRequests b'.e.1.key.requests)[i']? = _ from c]
      cases q <;> cases q' <;> simp [requestKind] at e <;> simp [MosaicRequest.isChunk] at hi ⊢
    have n1 := no_source r1 hs hi (y := y)
    have n2 := no_source r1' hs' hi' (y := y)
    intro k hk l hl
    refine same_of hP (drawn_nil fun n d c => ?_) (drawn_nil fun n d c => ?_) (fun _ => rfl) (fun n => by rw [n1]; exact .nil) fun n => by rw [n2]; exact .nil
    · rintro ⟨_,k,_⟩; rw [n1] at k; cases k
    · rintro ⟨_,k,_⟩; rw [n2] at k; cases k
end Blocks

end CriticalFK.P2180
