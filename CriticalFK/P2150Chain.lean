import CriticalFK.P2150List

/-! P2150, part 6: **the list is in normal form** (`Good.normal`). The chain of a caller is a walk along its clock (`clock_walk`), the slices of a ring are a walk along the ring (`ring_walk`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2150
open I01 P1548
open P598 (BornAt nodeAt lifeOf perimOf below' kid)

variable {c : Code} {v : I01.SurfaceInput} {Λ L : List Part} {a b : S12.Address} {P Q : Part}

theorem Good.find (G : Good v Λ L c) (hP : P ∈ Λ) : ∃ n : ℕ, L[n]? = some P := List.mem_iff_getElem?.1 (G.perm.mem_iff.2 hP)

/-- Two passages of one caller do not overlap. -/
theorem sweeps_apart (H : Whole v Λ) {e f e' f' : Stop} (hP : .sweep a e f ∈ Λ) (hQ : .sweep a e' f' ∈ Λ) (hne : Part.sweep a e f ≠ .sweep a e' f') {s t s' t' : ℝ≥0} (h1 : e.At v a s) (h2 : f.At v a t)
    (h1' : e'.At v a s') (h2' : f'.At v a t') (h : s < t) (h' : s' < t') : t ≤ s' ∨ t' ≤ s := by
  by_contra hn
  push Not at hn
  obtain ⟨x,x1,x2⟩ := exists_between (max_lt (lt_min h hn.2) (lt_min hn.1 h'))
  rw [max_lt_iff] at x1; rw [lt_min_iff] at x2
  exact (H.apart _ hP _ hQ hne).1 a x ⟨rfl,s,t,h1,h2,x1.1,x2.1⟩ (.inl ⟨rfl,s',t',h1',h2',x1.2,x2.2⟩)

/-- **The chain of a caller**: it ends in the terminal and contains all passages and all designated jumps of the caller. -/
theorem Good.chain (G : Good v Λ L c) (hv : Vis Λ a) : ∃ S J, P865.Served (L.map c.req) (c.N a) S J ∧ (∀ (j : ℕ) e f, L[j]? = some (.sweep a e f) → j ∈ S) ∧ ∀ i, CutAt Λ a i → c.ix a i ∈ J := by
  have F := G.base
  have H := G.whole
  obtain ⟨e,h1,S,J,h2,s,h3,h4,h5⟩ := clock_walk F (H.row F hv) (Q := fun e => ∃ S J, P865.Chained (L.map c.req) (c.N a) (c.from a e) S J ∧ ∃ s, e.At v a s ∧
      (∀ (j : ℕ) e' f' t', L[j]? = some (.sweep a e' f') → f'.At v a t' → t' ≤ s → j ∈ S) ∧ ∀ i k σ, CutAt Λ a i → BornAt v a i k σ → σ ≤ s → c.ix a i ∈ J)
    ⟨[],[],.nil,0,rfl,fun j e' f' t' q1 q2 q3 => by
        obtain ⟨s,t,-,-,k1,k2,k3,-⟩ := H.proper _ (G.mem q1)
        rw [P2148.at_only F.tree q2 k2] at q3
        exact absurd (k3.trans_le q3) not_lt_zero,
      fun i k σ _ q2 q3 => absurd ((P2148.born_alive q2).1.trans_le q3) (lt_irrefl _)⟩ (by
    rintro e f hP ⟨S,J,h2,s₁,h3,h4,h5⟩
    obtain ⟨s,t,-,-,k1,k2,k3,-⟩ := H.proper _ hP
    obtain rfl := P2148.at_only F.tree h3 k1
    obtain ⟨j₀,hj₀⟩ := G.find hP
    have ch : P865.Chained (L.map c.req) (c.N a) (c.to a f) (j₀ :: S) J := .sweep h2 (G.at hj₀)
    have sw : ∀ (j : ℕ) e' f' t', L[j]? = some (.sweep a e' f') → f'.At v a t' → t' ≤ t → j ∈ j₀ :: S := fun j e' f' t' q1 q2 q3 => by
      by_cases hne : Part.sweep a e f = .sweep a e' f'
      · rw [G.only q1 (hne ▸ hj₀)]; exact List.mem_cons_self
      obtain ⟨s',t'',-,-,m1,m2,m3,-⟩ := H.proper _ (G.mem q1)
      obtain rfl := P2148.at_only F.tree q2 m2
      rcases sweeps_apart H hP (G.mem q1) hne k1 k2 m1 m2 k3 m3 with q | q
      · exact absurd (m3.trans_le q3) (not_lt.2 q)
      · exact List.mem_cons_of_mem _ (h4 j e' f' t' q1 q2 q)
    have ct : ∀ i k σ, CutAt Λ a i → BornAt v a i k σ → σ ≤ t → c.ix a i ∈ J ∨ σ = t := fun i k σ q1 q2 q3 => by
      rcases le_or_gt σ s₁ with q | q
      · exact .inl (h5 i k σ q1 q2 q)
      · refine .inr (q3.lt_or_eq.resolve_left fun q3 => ?_)
        exact not_cut H hP q2 ⟨rfl,s₁,t,k1,k2,q,q3⟩ q1
    cases f with
    | start => rw [show t = 0 from k2] at k3; exact absurd k3 not_lt_zero
    | mark k τ =>
      refine ⟨_,_,ch,t,k2,sw,fun i k' σ q1 q2 q3 => (ct i k' σ q1 q2 q3).resolve_right ?_⟩
      rintro rfl
      exact k2.2.2 i k' (k2.1 ▸ q2)
    | jump i₀ =>
      have hc := H.jumps a i₀ (.inl ⟨_,hP,_,.inl rfl⟩)
      obtain ⟨P,p1,p2⟩ := G.ix a i₀ hc
      refine ⟨_,_,.jump ch (G.at p1) ?_ ?_,t,k2,sw,fun i k' σ q1 q2 q3 => ?_⟩
      · rcases p2 with rfl | ⟨e',f',rfl⟩ <;> rfl
      · rcases p2 with rfl | ⟨e',f',rfl⟩ <;> rfl
      · rcases ct i k' σ q1 q2 q3 with q | rfl
        · exact List.mem_cons_of_mem _ q
        · obtain ⟨k'',k2⟩ := k2
          rw [F.tree.apart _ _ _ _ _ _ q2 k2]; exact List.mem_cons_self)
  obtain ⟨n,hn⟩ := G.find h1
  refine ⟨S,J,⟨n,_,G.at hn,h2⟩,fun j e' f' q1 => ?_,fun i q1 => ?_⟩
  · obtain ⟨s',t',-,-,m1,m2,m3,-⟩ := H.proper _ (G.mem q1)
    refine h4 j e' f' t' q1 m2 (not_lt.1 fun q => ?_)
    obtain ⟨x,x1,x2⟩ := exists_between (max_lt q m3)
    rw [max_lt_iff] at x1
    exact (H.apart _ (G.mem q1) _ h1 (by simp)).1 a x ⟨rfl,s',t',m1,m2,x1.2,x2⟩ (.inl ⟨rfl,s,h3,x1.1⟩)
  · obtain ⟨P,hP,h⟩ := id q1
    have : ∃ k σ, BornAt v a i k σ := by
      have hp := H.proper P hP
      rcases h with rfl | ⟨e',f',rfl⟩
      · obtain ⟨k,σ,d,h,-⟩ := hp; exact ⟨k,σ,h⟩
      · obtain ⟨⟨k,σ,d,h,-⟩,-⟩ := hp; exact ⟨k,σ,h⟩
    obtain ⟨k,σ,hb⟩ := this
    exact h5 i k σ q1 hb (not_lt.1 fun q => not_cut H h1 hb ⟨rfl,s,h3,q⟩ q1)

/-- **The slices of a ring.** -/
theorem Good.slices (G : Good v Λ L c) (hb : b = [] ∨ ∃ P ∈ Λ, ∃ e f, ArcOf P b e f) {mk : MosaicTime → MosaicTime → MosaicRequest} (hmk : ∀ P ∈ Λ, ∀ e f, ArcOf P b e f → c.req P = mk (c.cut e) (c.cut f)) :
    ∃ C, P1629.Slices (L.map c.req) mk .stop C ∧ ∀ (j : ℕ) P e f, L[j]? = some P → ArcOf P b e f → j ∈ C := by
  have H := G.whole
  obtain ⟨C,h1,h2⟩ := ring_walk H.proper (arc_start H hb) (fun P hP e f h hf => arc_succ H hP h hf)
    (Q := fun e => ∃ C, P1629.Slices (L.map c.req) mk (c.cut e) C ∧ ∀ (j : ℕ) P e' f', L[j]? = some P → ArcOf P b e' f' → f'.pos ≤ e.pos → j ∈ C)
    ⟨[],.nil,fun j P e' f' q1 q2 q3 => by
      have := arc_cuts (H.proper P (G.mem q1)) q2
      have q3 : f'.pos ≤ 0 := q3
      linarith [(P2148.cut_mem this.1).1, this.2.2]⟩ (by
    rintro P hP e f h ⟨C,h1,h2⟩
    obtain ⟨n,hn⟩ := G.find hP
    refine ⟨n :: C,.slice h1 (by rw [G.at hn, hmk P hP e f h]),fun j Q e' f' q1 q2 q3 => ?_⟩
    by_cases hne : P = Q
    · subst hne; rw [G.only q1 hn]; exact List.mem_cons_self
    · rcases (H.apart P hP Q (G.mem q1) hne).2.2.2 b e f e' f' h q2 with q | q
      · linarith [(arc_cuts (H.proper Q (G.mem q1)) q2).2.2]
      · exact List.mem_cons_of_mem _ (h2 j Q e' f' q1 q2 q))
  exact ⟨C,h1,fun j P e f q1 q2 => h2 j P e f q1 q2 (P2148.cut_mem (arc_cuts (H.proper P (G.mem q1)) q2).2.1).2⟩

/-- **A disk which occurs in the list is the disk of a visited caller.** -/
theorem Good.occurs (G : Good v Λ L c) {n : S12.Address} (h : P865.Occurs (L.map c.req) n) : ∃ a, Vis Λ a ∧ c.N a = n := by
  obtain ⟨r,hr,hc,hu⟩ := h
  obtain ⟨P,hP,rfl⟩ := List.mem_map.1 hr
  have hP := G.perm.mem_iff.1 hP
  obtain ⟨a,h1,h2⟩ : ∃ a, P.home = some a ∧ (c.req P).address = c.N a := by
    cases P with
    | central e f => exact absurd ⟨_,_,rfl⟩ hc
    | _ => exact ⟨_,rfl,rfl⟩
  rw [h2] at hu
  have h3 := hu.length.2
  rw [G.naming.take] at h3
  by_cases h4 : a.take n.length = []
  · rw [h4] at h3
    refine ⟨[],?_,h3⟩
    have hn : n = [] := by rw [← h3]; exact List.length_eq_zero_iff.1 (by rw [G.naming.length]; rfl)
    subst hn
    cases a with
    | nil => exact home_vis hP h1
    | cons i a => cases i with
      | succ i => exact ⟨P,hP,i :: a,h1⟩
      | zero =>
        exfalso
        rw [G.naming.zero] at hu
        rcases Relation.ReflTransGen.cases_head hu with h | ⟨x,⟨s,rfl⟩,h⟩
        · cases h
        · have := (P865.Under.length h).2
          simp [P873.child] at this
  · exact ⟨_,vis_take (home_vis hP h1) h4,h3⟩

theorem child_inj {n n' : S12.Address} {s s' : ℕ} (h : P873.child n s = P873.child n' s') : n = n' ∧ s = s' := by
  cases n <;> cases n' <;> simp [P873.child] at h
  · exact ⟨rfl,h⟩
  · rename_i x l y l'
    obtain ⟨rfl,rfl,h⟩ := h
    exact ⟨rfl,h⟩

/-- **Normal form.** -/
theorem Good.normal (G : Good v Λ L c) : P1629.NormalQ (L.map c.req) where
  chains n hn := by
    obtain ⟨a,hv,rfl⟩ := G.occurs hn
    have H := G.whole
    obtain ⟨S,J,h1,h2,h3⟩ := G.chain hv
    refine ⟨S,J,h1,fun j t u h => ?_,fun j κ h => ?_,fun j κ t u h => ?_⟩ <;> obtain ⟨P,p1,p2⟩ := G.back h <;> cases P <;> simp only [Code.req, reduceCtorEq, MosaicRequest.sweep.injEq, MosaicRequest.bridge.injEq, MosaicRequest.chunk.injEq] at p2
    · obtain rfl := G.naming.inj G.base (home_vis (G.mem p1) rfl) hv p2.1
      exact h2 j _ _ p1
    · rename_i b i
      obtain rfl := G.naming.inj G.base (home_vis (G.mem p1) rfl) hv p2.1
      have hc : CutAt Λ b i := ⟨_,G.mem p1,.inl rfl⟩
      obtain ⟨Q,q1,q2⟩ := G.ix b i hc
      have e : Q = .bridge b i := by
        rcases q2 with rfl | ⟨e,f,rfl⟩
        · rfl
        · obtain ⟨d,d1,d2⟩ := cut_sign H (G.mem p1) (.inl rfl)
          obtain ⟨d',d1',d2'⟩ := cut_sign H (G.mem q1) (.inr ⟨e,f,rfl⟩)
          cases Option.some.inj (d1.symm.trans d1')
          exact absurd (d2.symm.trans d2') (by simp [cls])
      rw [G.only p1 (e ▸ q1)]
      exact h3 i hc
    · rename_i b i e f
      obtain ⟨p3,p4,-⟩ := p2
      obtain rfl := G.naming.inj G.base (home_vis (G.mem p1) rfl) hv p3
      subst p4
      have hA : ArcOf (.slice b i e f) (kid b i) e f := .inl ⟨b,i,rfl,rfl⟩
      obtain ⟨C,c1,c2⟩ := G.slices (b := kid b i) (.inr ⟨_,G.mem p1,e,f,hA⟩) (mk := .chunk (c.N b) (c.E b)) (by
        rintro Q - e' f' (⟨a',i',rfl,h⟩ | ⟨rfl,h⟩)
        · obtain ⟨rfl,-⟩ := P2148.kid_two h; rfl
        · exact absurd h (kid_nil b i))
      have hc : CutAt Λ b i := ⟨_,G.mem p1,.inr ⟨e,f,rfl⟩⟩
      obtain ⟨Q,q1,q2⟩ := G.ix b i hc
      refine ⟨C,c2 j _ e f p1 hA,c1,c.ix b i,?_,h3 i hc⟩
      rcases q2 with rfl | ⟨e',f',rfl⟩
      · obtain ⟨d,d1,d2⟩ := cut_sign H (G.mem p1) (.inr ⟨e,f,rfl⟩)
        obtain ⟨d',d1',d2'⟩ := cut_sign H (G.mem q1) (.inl rfl)
        cases Option.some.inj (d1.symm.trans d1')
        exact absurd (d2.symm.trans d2') (by simp [cls])
      · exact c2 _ _ e' f' q1 (.inl ⟨b,i,rfl,rfl⟩)
  central := by
    obtain ⟨C,c1,c2⟩ := G.slices (b := []) (.inl rfl) (mk := .central) (by
      rintro Q - e' f' (⟨a',i',rfl,h⟩ | ⟨rfl,h⟩)
      · exact absurd h.symm (kid_nil a' i')
      · rfl)
    refine ⟨C,c1,fun j t u h => ?_⟩
    obtain ⟨P,p1,p2⟩ := G.back h
    cases P <;> cases p2
    exact c2 j _ _ _ p1 (.inr ⟨rfl,rfl⟩)
  plain r hr a := by
    obtain ⟨P,-,rfl⟩ := List.mem_map.1 hr
    cases P <;> exact ⟨by simp [Code.req],fun κ => by simp [Code.req]⟩
  cut := by
    refine ⟨fun n => if h : ∃ a, Vis Λ a ∧ c.N a = n then c.κ h.choose else 1,fun n => ?_,fun n s h => ?_⟩
    · dsimp only; split_ifs
      · exact G.naming.kpos _
      · exact one_pos
    · obtain ⟨d,hv,hd⟩ := G.occurs h
      have key : ∀ a i, d = kid a i → ∃ f ρ, s = P865.kid f (if h : ∃ a, Vis Λ a ∧ c.N a = n then c.κ h.choose else 1) ρ := by
        rintro a i rfl
        obtain ⟨f,ρ,e⟩ := G.naming.letter a i (G.whole.jumps a i (.inr hv))
        obtain ⟨rfl,rfl⟩ := child_inj (hd.symm.trans e)
        have h' : ∃ a', Vis Λ a' ∧ c.N a' = c.N a := ⟨a,vis_kid hv,rfl⟩
        refine ⟨f,ρ,?_⟩
        rw [dite_eq_left h', G.naming.inj G.base h'.choose_spec.1 (vis_kid hv) h'.choose_spec.2]
      rcases List.eq_nil_or_concat d with rfl | ⟨a,i,rfl⟩
      · have := congrArg List.length hd
        rw [G.naming.length] at this
        cases n <;> simp [P873.child] at this
      · rw [List.concat_eq_append] at *
        by_cases ha : a = []
        · subst ha
          cases i with
          | zero =>
            exfalso
            rw [show ([] : S12.Address) ++ [0] = 0 :: [] from rfl, G.naming.zero] at hd
            cases n <;> simp [P873.child] at hd
            rename_i x l
            have h5 := congrArg List.length (show c.N (0 :: []) = 0 :: (c.N (0 :: [])).tail from G.naming.zero [])
            rw [G.naming.length, hd.2] at h5
            simp at h5
          | succ i => exact key [] i rfl
        · exact key a i (below_eq ha _).symm

end CriticalFK.P2150
