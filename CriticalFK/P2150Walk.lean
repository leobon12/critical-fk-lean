import CriticalFK.P2148Fits

/-! P2150, part 1 (deterministic): a tiling has no holes. `Whole`: the parts of a tiling as one family.
`begin_start`, `begin_succ`, `arc_start`, `arc_succ`: where a passage or an arc ends, the next part begins, with literally the same stop or cut (births are dense, `P2148.two_kids`). These statements speak of stops, not of positions, so they stay true when marks move. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2150
open P1548
open P598 (BornAt nodeAt lifeOf below' kid)
open P2067 (Alive TreeFine)

/-- A finite set of states which is left only upwards leads to the end. -/
theorem climb {X α : Type*} [LinearOrder α] {K : Set X} (hK : K.Finite) (time : X → α) {Q : X → Prop} {D : Prop} (h : ∀ x ∈ K, Q x → D ∨ ∃ y ∈ K, Q y ∧ time x < time y)
    {x : X} (hx : x ∈ K) (q : Q x) : D := by
  obtain ⟨y,hy,hm⟩ := Set.exists_max_image (K ∩ {x | Q x}) time (hK.subset inter_subset_left) ⟨x,hx,q⟩
  rcases h y hy.1 hy.2 with h | ⟨z,h1,h2,h3⟩
  · exact h
  · exact absurd (hm z ⟨h1,h2⟩) (not_le.2 h3)

/-! ### The family -/

/-- What is used of an input. -/
structure Base (v : I01.SurfaceInput) : Prop where
  tree : TreeFine v
  births : ∀ a (s t : ℝ≥0), s < t → Alive v a t → ∃ i k σ, BornAt v a i k σ ∧ s < σ ∧ σ < t

theorem base_of {r : P1832.Tour} {V : S12.Address → K13.Visit} (h : P2148.Fine r V) : Base r.1 where
  tree := h.tree
  births a s t h1 h2 := by obtain ⟨i,-,k,-,σ,-,-,q1,q2,q3,-⟩ := P2148.two_kids h h1 h2; exact ⟨i,k,σ,q1,q2,q3⟩

/-- A caller with a part of the family in it or below it. -/
def Vis (Λ : List Part) (a : S12.Address) : Prop := ∃ P ∈ Λ, ∃ c, P.home = some (below' a c)

/-- The jump of a to its child i is cut. -/
def CutAt (Λ : List Part) (a : S12.Address) (i : ℕ) : Prop := ∃ P ∈ Λ, P = .bridge a i ∨ ∃ e f, P = .slice a i e f

/-- All parts of a tiling. -/
structure Whole (v : I01.SurfaceInput) (Λ : List Part) : Prop where
  proper : ∀ P ∈ Λ, Proper v P
  apart : ∀ P ∈ Λ, ∀ Q ∈ Λ, P ≠ Q → Apart v P Q
  nodup : Λ.Nodup
  marks : ∀ P ∈ Λ, ∀ Q ∈ Λ, ∀ k x φ k' x' φ', P.Uses k x φ → Q.Uses k' x' φ' → (k = k' ↔ x = x' ∧ φ = φ')
  births : ∀ a i k τ, BornAt v a i k τ → ∃ P ∈ Λ, CoversBirth v P a τ
  jumps : ∀ a i, ((∃ P ∈ Λ, ∃ e, P = .sweep a e (.jump i) ∨ (∃ f, P = .sweep a (.jump i) f) ∨ P = .rest a (.jump i)) ∨ ∃ P ∈ Λ, ∃ c, P.home = some (below' (kid a i) c)) → CutAt Λ a i
  rings : ∀ b, (b = [] ∨ ∃ P ∈ Λ, ∃ e f, ArcOf P b e f) → ∀ φ ∈ Icc (0 : ℝ) 1, ∃ P ∈ Λ, ∃ e f, ArcOf P b e f ∧ e.pos ≤ φ ∧ φ ≤ f.pos

theorem apart_symm {v : I01.SurfaceInput} {P Q : Part} (h : Apart v P Q) : Apart v Q P :=
  ⟨h.2.1,h.1,fun a i k q => h.2.2.1 a i q k,fun b e f e' f' k q => (h.2.2.2 b e' f' e f q k).symm⟩

section
variable {v : I01.SurfaceInput} {Λ : List Part} {a b : S12.Address}

theorem arc_only {P : Part} {b : S12.Address} {e f e' f' : Cut} (h : ArcOf P b e f) (h' : ArcOf P b e' f') : e = e' ∧ f = f' := by
  rcases h with ⟨a,i,rfl,-⟩ | ⟨rfl,-⟩ <;> rcases h' with ⟨a',i',h',-⟩ | ⟨h',-⟩ <;> cases h' <;> exact ⟨rfl,rfl⟩

theorem arc_cuts {P : Part} (hP : Proper v P) {e f : Cut} (h : ArcOf P b e f) : CutsOk e f := by
  rcases h with ⟨a,i,rfl,-⟩ | ⟨rfl,-⟩
  · exact hP.2
  · exact hP

/-- No proper part stands beside itself. -/
theorem apart_self {P : Part} (hP : Proper v P) : ¬ Apart v P P := by
  intro h
  cases P with
  | sweep a e f =>
    obtain ⟨s,t,p,-,h1,h2,h3,-⟩ := hP
    obtain ⟨τ,h4,h5⟩ := exists_between h3
    have w : WorksAt v (.sweep a e f) a τ := ⟨rfl,s,t,h1,h2,h4,h5⟩
    exact h.1 a τ w (.inl w)
  | rest a e =>
    obtain ⟨s,p,-,h1,-⟩ := hP
    have w : WorksAt v (.rest a e) a (s + 1) := ⟨rfl,s,h1,lt_add_of_pos_right _ one_pos⟩
    exact h.1 a _ w (.inl w)
  | bridge a i => exact h.2.2.1 a i rfl rfl
  | slice a i e f => rcases h.2.2.2 _ e f e f (.inl ⟨a,i,rfl,rfl⟩) (.inl ⟨a,i,rfl,rfl⟩) with k | k <;> exact absurd hP.2.2.2 (not_lt.2 k)
  | central e f => rcases h.2.2.2 [] e f e f (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) with k | k <;> exact absurd hP.2.2 (not_lt.2 k)

theorem whole_of {r : Full} {π ρ : List Part} (h1 : Fits r π) (h2 : Tiling r π ρ) : Whole r.1.1 (π ++ ρ) := by
  have hp : ∀ P ∈ π ++ ρ, Proper r.1.1 P := fun P hP => (List.mem_append.1 hP).elim (h1.proper P) (h2.proper P)
  refine ⟨hp,?_,?_,h2.marks,h2.births,h2.jumps,h2.rings⟩
  · let R : Part → Part → Prop := fun P Q => P ≠ Q → Apart r.1.1 P Q
    have hs : Std.Symm R := ⟨fun P Q h k => apart_symm (h k.symm)⟩
    have h3 : (π ++ ρ).Pairwise R := h2.apart.imp (S := R) fun {P Q} (h : Apart r.1.1 P Q) (_ : P ≠ Q) => h
    exact fun P hP Q hQ => h3.forall_of_forall (fun P _ h => absurd rfl h) hP hQ
  · exact List.Pairwise.imp_of_mem (S := fun P Q => P ≠ Q) (fun {P Q} hP _ h e => apart_self (hp _ hP) (by subst e; exact h)) h2.apart

/-! ### The next part -/

theorem avoid {S : Set ℝ≥0} (hS : S.Subsingleton) (t : ℝ≥0) : ∀ᶠ σ in 𝓝[>] t, σ ∉ S :=
  ((nhdsWithin_mono t fun _ h => ne_of_gt h).trans (nhdsNE_le_cofinite t)) hS.finite.compl_mem_cofinite

theorem kid_nil (a : S12.Address) (i : ℕ) : kid a i ≠ [] := (P1855.kid_ne a i).1

theorem below_eq {d : S12.Address} (h : d ≠ []) (c : S12.Address) : below' d c = d ++ c := by unfold below'; rw [ite_eq_right h]

theorem below_two {a c c' : S12.Address} {i i' : ℕ} (h : below' (kid a i) c = below' (kid a i') c') : i = i' := by
  rw [below_eq (kid_nil a i), below_eq (kid_nil a i')] at h
  refine P2067.kid_inj (a := a) (List.append_inj_left h ?_)
  unfold kid below'; split_ifs <;> simp

theorem below_below (a : S12.Address) (i : ℕ) (c c' : S12.Address) : below' (below' (kid a i) c) c' = below' (kid a i) (c ++ c') := by
  have h1 := kid_nil a i
  rw [below_eq h1, below_eq h1, below_eq (by simp [h1]), List.append_assoc]

theorem home_ne {a c : S12.Address} {i : ℕ} : below' (kid a i) c ≠ a := by
  intro h
  rw [below_eq (kid_nil a i)] at h
  exact P2148.kid_long (a := a) (i := i) (b := kid a i ++ c) (List.prefix_append _ _) (by rw [h])

theorem below_self (a : S12.Address) : below' a [] = a := by unfold below'; split_ifs with h <;> simp [h]

/-- A caller with parts in it or below it was not cut off while something worked. -/
theorem vis_free (H : Whole v Λ) (hv : Vis Λ a) {P : Part} (hP : P ∈ Λ) {a₀ c : S12.Address} {i : ℕ} {k : Fin 2} {σ : ℝ≥0} (hb : BornAt v a₀ i k σ) (hw : WorksAt v P a₀ σ) : a ≠ below' (kid a₀ i) c := by
  rintro rfl
  obtain ⟨Q,hQ,c',h1⟩ := hv
  rw [below_below] at h1
  have hne : P ≠ Q := by
    rintro rfl
    exact home_ne (Option.some.inj (h1.symm.trans (P2148.works_home hw)))
  exact (H.apart P hP Q hQ hne).1 a₀ σ hw (.inr (.inr ⟨i,k,_,_,hb,h1,rfl⟩))

/-- The part P begins on the clock of a at the stop e. -/
def Begins (P : Part) (a : S12.Address) (e : Stop) : Prop := (∃ f, P = .sweep a e f) ∨ P = .rest a e

theorem succ_time (F : Base v) (H : Whole v Λ) (hv : Vis Λ a) {t : ℝ≥0} (ht : Alive v a t) (h0 : t = 0 ∨ ∃ P ∈ Λ, ∃ e f, P = .sweep a e f ∧ f.At v a t) :
    ∃ P ∈ Λ, ∃ e, e.At v a t ∧ Begins P a e := by
  by_contra hn
  have late : ∀ P ∈ Λ, ∀ e s, Begins P a e → e.At v a s → (∀ f t', P = .sweep a e f → f.At v a t' → s < t') → ∀ᶠ σ in 𝓝[>] t, ¬ WorksAt v P a σ := by
    intro P hP e s hB he hlt
    have only : ∀ σ, WorksAt v P a σ → s < σ := by
      rcases hB with ⟨f,rfl⟩ | rfl
      · rintro σ ⟨-,s',t',h1,h2,h3,h4⟩; rwa [P2148.at_only F.tree he h1]
      · rintro σ ⟨-,s',h1,h3⟩; rwa [P2148.at_only F.tree he h1]
    rcases lt_trichotomy s t with hs | rfl | hs
    · rcases h0 with rfl | ⟨P₀,hP₀,e₀,f₀,rfl,h0⟩
      · exact absurd hs not_lt_zero
      filter_upwards [self_mem_nhdsWithin] with σ hσ hw
      have hσ : t < σ := hσ
      obtain ⟨s₀,t₀,-,-,k1,k2,k3,-⟩ := H.proper _ hP₀
      obtain rfl := P2148.at_only F.tree h0 k2
      obtain ⟨τ,m1,m2⟩ := exists_between (max_lt hs k3)
      have w0 : WorksAt v (.sweep a e₀ f₀) a τ := ⟨rfl,s₀,t,k1,k2,(le_max_right _ _).trans_lt m1,m2⟩
      have w1 : WorksAt v P a τ := by
        rcases hB with ⟨f,rfl⟩ | rfl
        · obtain ⟨-,s',t',h1,h2,h3,h4⟩ := hw
          obtain rfl := P2148.at_only F.tree he h1
          exact ⟨rfl,s,t',h1,h2,(le_max_left _ _).trans_lt m1,m2.trans (hσ.trans h4)⟩
        · exact ⟨rfl,s,he,(le_max_left _ _).trans_lt m1⟩
      by_cases e1 : P = .sweep a e₀ f₀
      · subst e1
        obtain ⟨-,s',t',h1,h2,h3,h4⟩ := hw
        rw [P2148.at_only F.tree h2 k2] at h4
        exact lt_asymm h4 hσ
      · exact (H.apart _ hP _ hP₀ e1).1 a τ w1 (.inl w0)
    · exact absurd ⟨P,hP,e,he,hB⟩ hn
    · filter_upwards [Ioo_mem_nhdsGT hs] with σ hσ hw using lt_asymm (only σ hw) hσ.2
  have key : ∀ P ∈ Λ, ∀ᶠ σ in 𝓝[>] t, ¬ ∃ i k, BornAt v a i k σ ∧ CoversBirth v P a σ := by
    intro P hP
    have w : ∀ᶠ σ in 𝓝[>] t, ¬ WorksAt v P a σ := by
      by_cases hh : ∃ σ, WorksAt v P a σ
      swap
      · exact .of_forall fun σ h => hh ⟨σ,h⟩
      obtain ⟨σ,h⟩ := hh
      cases P with
      | sweep b e f =>
        obtain ⟨rfl,s,t',h1,h2,h3,h4⟩ := h
        refine late _ hP e s (.inl ⟨f,rfl⟩) h1 fun f' t'' q1 q2 => ?_
        cases q1
        rw [P2148.at_only F.tree q2 h2]; exact h3.trans h4
      | rest b e =>
        obtain ⟨rfl,s,h1,h3⟩ := h
        exact late _ hP e s (.inr rfl) h1 fun f' t'' q1 _ => by cases q1
      | bridge => exact h.elim
      | slice => exact h.elim
      | central => exact h.elim
    have c1 : {σ | ∃ i k, BornAt v a i k σ ∧ (P = .bridge a i ∨ ∃ e f, P = .slice a i e f)}.Subsingleton := by
      rintro σ ⟨i,k,h1,h2⟩ σ' ⟨i',k',h1',h2'⟩
      obtain rfl : i = i' := by rcases h2 with rfl | ⟨e,f,rfl⟩ <;> rcases h2' with h | ⟨e',f',h⟩ <;> cases h <;> rfl
      exact F.tree.once _ _ _ _ _ _ h1 h1'
    have c2 : {σ | ∃ i k b c, BornAt v a i k σ ∧ P.home = some b ∧ b = below' (kid a i) c}.Subsingleton := by
      rintro σ ⟨i,k,b,c,h1,h2,h3⟩ σ' ⟨i',k',b',c',h1',h2',h3'⟩
      obtain rfl := Option.some.inj (h2.symm.trans h2')
      obtain rfl := below_two (h3.symm.trans h3')
      exact F.tree.once _ _ _ _ _ _ h1 h1'
    filter_upwards [w,avoid c1 t,avoid c2 t] with σ q1 q2 q3
    rintro ⟨i,k,hb,(h | ⟨i',k',h⟩ | h) | ⟨a₀,i₀,k₀,σ₀,c,h1,h2,h3⟩⟩
    · exact q1 h
    · exact q2 ⟨i',k',h⟩
    · exact q3 h
    · exact vis_free H hv hP h1 h2 h3
  have all := (eventually_all_finite (List.finite_toSet Λ)).2 key
  obtain ⟨ℓ,hℓ,ha⟩ := P2148.alive_more ht
  have fr : ∃ᶠ σ in 𝓝[>] t, ∃ i k, BornAt v a i k σ := by
    refine (nhdsGT_basis t).frequently_iff.2 fun u hu => ?_
    have h1 : t < min u (t + ℓ) := lt_min hu (lt_add_of_pos_right t hℓ)
    obtain ⟨i,k,σ,q1,q2,q3⟩ := F.births a t _ h1 (P2148.alive_mono ha (min_le_right _ _))
    exact ⟨σ,⟨q2,q3.trans_le (min_le_left _ _)⟩,i,k,q1⟩
  obtain ⟨σ,⟨i,k,hb⟩,h⟩ := (fr.and_eventually all).exists
  obtain ⟨P,hP,hc⟩ := H.births _ _ _ _ hb
  exact h P hP ⟨i,k,hb,hc⟩

/-- Two stops at one time are the same stop. -/
theorem stop_eq (F : Base v) (H : Whole v Λ) {t : ℝ≥0} {e e' : Stop} (h : e.At v a t) (h' : e'.At v a t) 
    (u : ∀ k τ, e = .mark k τ → ∃ P ∈ Λ, P.Uses k (0,a) τ) (u' : ∀ k τ, e' = .mark k τ → ∃ P ∈ Λ, P.Uses k (0,a) τ) : e = e' := by
  cases e with
  | start => cases e' with
    | start => rfl
    | jump i => obtain ⟨k,h'⟩ := h'; exact absurd ((show t = 0 from h) ▸ (P2148.born_alive h').1) (lt_irrefl _)
    | mark k τ => obtain ⟨rfl,h1,-⟩ := h'; exact absurd ((show t = 0 from h) ▸ h1) (lt_irrefl _)
  | jump i => 
    obtain ⟨k,h⟩ := h
    cases e' with
    | start => exact absurd ((show t = 0 from h') ▸ (P2148.born_alive h).1) (lt_irrefl _)
    | jump i' => obtain ⟨k',h'⟩ := h'; rw [F.tree.apart _ _ _ _ _ _ h h']
    | mark k' τ => obtain ⟨rfl,-,h'⟩ := h'; exact absurd h (h' _ _)
  | mark k τ =>
    obtain ⟨rfl,h1,h2⟩ := h
    cases e' with
    | start => exact absurd ((show t = 0 from h') ▸ h1) (lt_irrefl _)
    | jump i => obtain ⟨k',h'⟩ := h'; exact absurd h' (h2 _ _)
    | mark k' τ' =>
      obtain ⟨rfl,-,-⟩ := h'
      obtain ⟨P,hP,u⟩ := u _ _ rfl
      obtain ⟨P',hP',u'⟩ := u' _ _ rfl
      rw [(H.marks P hP P' hP' _ _ _ _ _ _ u u').2 ⟨rfl,rfl⟩]

theorem begins_uses {P : Part} {e : Stop} (h : Begins P a e) (k : ℕ) (τ : ℝ≥0) (he : e = .mark k τ) : P.Uses k (0,a) τ := by
  subst he
  rcases h with ⟨f,rfl⟩ | rfl
  · exact ⟨τ,.inl rfl,rfl,rfl⟩
  · exact ⟨τ,rfl,rfl,rfl⟩

/-- **The first part of a caller** begins at its start. -/
theorem begin_start (F : Base v) (H : Whole v Λ) (hv : Vis Λ a) : ∃ P ∈ Λ, Begins P a .start := by
  obtain ⟨p,h1,h2,-⟩ := F.tree.live a
  obtain ⟨P,hP,e,h3,h4⟩ := succ_time F H hv (t := 0) ⟨p,h1,by exact_mod_cast h2⟩ (.inl rfl)
  have : (Stop.start) = e := stop_eq F H rfl h3 (fun k τ h => by cases h) fun k τ h => ⟨P,hP,begins_uses h4 k τ h⟩
  exact ⟨P,hP,this ▸ h4⟩

/-- **After a passage the next part begins**, at the same stop. -/
theorem begin_succ (F : Base v) (H : Whole v Λ) {e f : Stop} (hP : .sweep a e f ∈ Λ) : ∃ Q ∈ Λ, Begins Q a f := by
  obtain ⟨s,t,p,h1,h2,h3,h4,h5⟩ := H.proper _ hP
  obtain ⟨Q,hQ,e',h6,h7⟩ := succ_time F H (a := a) ⟨_,hP,[],by rw [below_self]; rfl⟩ ⟨p,h1,h5⟩ (.inr ⟨_,hP,e,f,rfl,h3⟩)
  have : f = e' := stop_eq F H h3 h6 (fun k τ h => ⟨_,hP,τ,.inr h,rfl,rfl⟩) fun k τ h => ⟨Q,hQ,begins_uses h7 k τ h⟩
  exact ⟨Q,hQ,this ▸ h7⟩

/-! ### The next slice -/

theorem cut_eq (H : Whole v Λ) {P P' : Part} (hP : P ∈ Λ) (hP' : P' ∈ Λ) {e e' : Cut} (h : e.Inner) (h' : e'.Inner) (he : e.pos = e'.pos) (u : ∀ k φ, e = .mark k φ → P.Uses k (1,b) φ)
    (u' : ∀ k φ, e' = .mark k φ → P'.Uses k (1,b) φ) : e = e' := by
  cases e <;> cases e' <;> simp only [Cut.pos, Cut.Inner] at he h h' <;> first | rfl | (exfalso; linarith [h.1, h.2]) | (exfalso; linarith [h'.1, h'.2]) | (exfalso; linarith) | skip
  subst he
  rw [(H.marks P hP P' hP' _ _ _ _ _ _ (u _ _ rfl) (u' _ _ rfl)).2 ⟨rfl,rfl⟩]

theorem arc_uses {P : Part} {e f : Cut} (h : ArcOf P b e f) {k : ℕ} {φ : ℝ} (he : e = .mark k φ ∨ f = .mark k φ) : P.Uses k (1,b) φ := by
  rcases h with ⟨a,i,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨he,rfl⟩

theorem succ_place (H : Whole v Λ) (hb : b = [] ∨ ∃ P ∈ Λ, ∃ e f, ArcOf P b e f) {φ : ℝ} (h1 : φ < 1) (h0 : φ = 0 ∨ ∃ P ∈ Λ, ∃ e f, ArcOf P b e f ∧ f.pos = φ) :
    ∃ P ∈ Λ, ∃ e f, ArcOf P b e f ∧ e.pos = φ := by
  by_contra hn
  have hφ : 0 ≤ φ := by
    rcases h0 with rfl | ⟨P,hP,e,f,h,rfl⟩
    · exact le_rfl
    · exact (P2148.cut_mem (arc_cuts (H.proper P hP) h).2.1).1
  have key : ∀ P ∈ Λ, ∀ᶠ x in 𝓝[>] φ, ¬ ∃ e f, ArcOf P b e f ∧ e.pos ≤ x ∧ x ≤ f.pos := by
    intro P hP
    by_cases hh : ∃ e f, ArcOf P b e f
    swap
    · exact .of_forall fun x ⟨e,f,h,_⟩ => hh ⟨e,f,h⟩
    obtain ⟨e,f,h⟩ := hh
    rcases lt_trichotomy e.pos φ with hs | hs | hs
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : φ < x := hx
      rintro ⟨e',f',h',-,h2⟩
      obtain ⟨rfl,rfl⟩ := arc_only h h'
      rcases h0 with rfl | ⟨P₀,hP₀,e₀,f₀,k0,rfl⟩
      · exact absurd (P2148.cut_mem (arc_cuts (H.proper P hP) h).1).1 (not_le.2 hs)
      by_cases e1 : P = P₀
      · subst e1
        obtain ⟨rfl,rfl⟩ := arc_only h k0
        exact absurd h2 (not_le.2 hx)
      · rcases (H.apart P hP P₀ hP₀ e1).2.2.2 b _ _ _ _ h k0 with q | q
        · linarith [(arc_cuts (H.proper _ hP₀) k0).2.2]
        · exact absurd q (not_le.2 hs)
    · exact absurd ⟨P,hP,e,f,h,hs⟩ hn
    · filter_upwards [Ioo_mem_nhdsGT hs] with x hx
      rintro ⟨e',f',h',h2,-⟩
      obtain ⟨rfl,rfl⟩ := arc_only h h'
      exact absurd h2 (not_le.2 hx.2)
  have hI : ∀ᶠ x in 𝓝[>] φ, x ∈ Ioo φ 1 := Ioo_mem_nhdsGT h1
  obtain ⟨x,hx,h⟩ := (hI.and ((eventually_all_finite (List.finite_toSet Λ)).2 key)).exists
  obtain ⟨P,hP,h2⟩ := H.rings b hb x ⟨hφ.trans hx.1.le,hx.2.le⟩
  exact h P hP h2

/-- **A ring which is cut has a first slice.** -/
theorem arc_start (H : Whole v Λ) (hb : b = [] ∨ ∃ P ∈ Λ, ∃ e f, ArcOf P b e f) : ∃ P ∈ Λ, ∃ f, ArcOf P b .start f := by
  obtain ⟨P,hP,e,f,h,h1⟩ := succ_place H hb zero_lt_one (.inl rfl)
  have : (Cut.start) = e := cut_eq (b := b) H hP hP trivial (arc_cuts (H.proper P hP) h).1 h1.symm (fun k φ h => by cases h) fun k φ he => arc_uses h (.inl he)
  exact ⟨P,hP,f,this ▸ h⟩

/-- **After a slice the next slice begins**, at the same cut. -/
theorem arc_succ (H : Whole v Λ) {P : Part} (hP : P ∈ Λ) {e f : Cut} (h : ArcOf P b e f) (hf : f ≠ .stop) : ∃ Q ∈ Λ, ∃ g, ArcOf Q b f g := by
  have hc := arc_cuts (H.proper P hP) h
  have h1 : f.pos < 1 := by
    cases f with
    | start => exact zero_lt_one
    | stop => exact absurd rfl hf
    | mark k φ => exact hc.2.1.2
  obtain ⟨Q,hQ,e',g,h2,h3⟩ := succ_place H (.inr ⟨P,hP,e,f,h⟩) h1 (.inr ⟨P,hP,e,f,h,rfl⟩)
  have : f = e' := cut_eq (b := b) H hP hQ hc.2.1 (arc_cuts (H.proper Q hQ) h2).1 h3.symm (fun k φ he => arc_uses h (.inr he)) fun k φ he => arc_uses h2 (.inl he)
  exact ⟨Q,hQ,g,this ▸ h2⟩

/-! ### Walks along a clock and along a ring -/

/-- What a walk needs: a first part, and a next part after each passage. -/
structure Row (v : I01.SurfaceInput) (Λ : List Part) (a : S12.Address) : Prop where
  first : ∃ P ∈ Λ, Begins P a .start
  next : ∀ e f, .sweep a e f ∈ Λ → ∃ Q ∈ Λ, Begins Q a f
  proper : ∀ P ∈ Λ, Proper v P

theorem Whole.row (F : Base v) (H : Whole v Λ) (hv : Vis Λ a) : Row v Λ a := ⟨begin_start F H hv,fun _ _ h => begin_succ F H h,H.proper⟩

theorem clock_walk (F : Base v) (R : Row v Λ a) {Q : Stop → Prop} (q0 : Q .start) (qs : ∀ e f, .sweep a e f ∈ Λ → Q e → Q f) : ∃ e, .rest a e ∈ Λ ∧ Q e := by
  have fin : {e | ∃ P ∈ Λ, Begins P a e}.Finite := by
    refine ((List.finite_toSet Λ).biUnion (t := fun P => {e | Begins P a e}) fun P _ => Set.Subsingleton.finite ?_).subset fun e ⟨P,hP,h⟩ => mem_biUnion hP h
    rintro e (⟨f,rfl⟩ | rfl) e' (⟨f',h⟩ | h) <;> cases h <;> rfl
  have ht : ∀ {e : Stop} {s : ℝ≥0}, e.At v a s → (if h : ∃ s, e.At v a s then h.choose else (0 : ℝ≥0)) = s := fun {e s} h => by
    have h' : ∃ s, e.At v a s := ⟨s,h⟩
    rw [dite_eq_left h']; exact P2148.at_only F.tree h'.choose_spec h
  refine climb fin (fun e : Stop => if h : ∃ s, e.At v a s then h.choose else (0 : ℝ≥0)) (Q := Q) ?_ R.first q0
  rintro e ⟨P,hP,⟨f,rfl⟩ | rfl⟩ q
  · obtain ⟨s,t,-,-,h1,h2,h3,-⟩ := R.proper _ hP
    refine .inr ⟨f,R.next e f hP,qs e f hP q,?_⟩
    rw [ht h1, ht h2]; exact h3
  · exact .inl ⟨e,hP,q⟩

theorem ring_walk (hp : ∀ P ∈ Λ, Proper v P) (h0 : ∃ P ∈ Λ, ∃ f, ArcOf P b .start f) (hs : ∀ P ∈ Λ, ∀ e f, ArcOf P b e f → f ≠ .stop → ∃ Q ∈ Λ, ∃ g, ArcOf Q b f g)
    {Q : Cut → Prop} (q0 : Q .start) (qs : ∀ P ∈ Λ, ∀ e f, ArcOf P b e f → Q e → Q f) : Q .stop := by
  have fin : {e | ∃ P ∈ Λ, ∃ f, ArcOf P b e f}.Finite := by
    refine ((List.finite_toSet Λ).biUnion (t := fun P => {e | ∃ f, ArcOf P b e f}) fun P _ => Set.Subsingleton.finite ?_).subset fun e ⟨P,hP,h⟩ => mem_biUnion hP h
    rintro e ⟨f,h⟩ e' ⟨f',h'⟩
    exact (arc_only h h').1
  refine climb fin Cut.pos (Q := Q) ?_ h0 q0
  rintro e ⟨P,hP,f,h⟩ q
  have q' := qs P hP e f h q
  by_cases hf : f = .stop
  · exact .inl (hf ▸ q')
  · exact .inr ⟨f,hs P hP e f h hf,q',(arc_cuts (hp P hP) h).2.2⟩
end
end CriticalFK.P2150
