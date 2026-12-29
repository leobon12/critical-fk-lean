import CriticalFK.P2150Walk

/-! P2150, part 2 (deterministic): the marks of a tiling move a little. `P.mv g` is the part P with the mark number k at the place g k. `Close`: the moved stops and cuts have the same order as before, and no moved mark is a birth.
Then the moved family is `Whole` again (`whole_move`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2150
open P1548
open P598 (BornAt nodeAt lifeOf perimOf below' kid)
open P2067 (Alive TreeFine)

def stopMv (g : ℕ → ℝ) : Stop → Stop
  | .mark k _ => .mark k (g k).toNNReal
  | e => e

def cutMv (g : ℕ → ℝ) : Cut → Cut
  | .mark k _ => .mark k (g k)
  | e => e

def mv (g : ℕ → ℝ) : Part → Part
  | .sweep a e f => .sweep a (stopMv g e) (stopMv g f)
  | .rest a e => .rest a (stopMv g e)
  | .bridge a i => .bridge a i
  | .slice a i e f => .slice a i (cutMv g e) (cutMv g f)
  | .central e f => .central (cutMv g e) (cutMv g f)

/-- The new time of a stop whose old time is s. -/
def newTime (g : ℕ → ℝ) (x : Stop) (s : ℝ≥0) : ℝ≥0 := match x with | .mark k _ => (g k).toNNReal | _ => s

/-- The stops of the family on the clock of a, and the jumps of a which are cut. -/
def StopIn (Λ : List Part) (a : S12.Address) (x : Stop) : Prop :=
  (∃ P ∈ Λ, (∃ f, P = .sweep a x f) ∨ (∃ e, P = .sweep a e x) ∨ P = .rest a x) ∨ ∃ i, x = .jump i ∧ CutAt Λ a i

/-- The cuts of the family on the ring over b. -/
def CutIn (Λ : List Part) (b : S12.Address) (x : Cut) : Prop := ∃ P ∈ Λ, ∃ e f, ArcOf P b e f ∧ (x = e ∨ x = f)

structure Close (v : I01.SurfaceInput) (Λ : List Part) (g : ℕ → ℝ) : Prop where
  stop : ∀ a x s, StopIn Λ a x → x.At v a s → (stopMv g x).At v a (newTime g x s)
  order : ∀ a x y s t, StopIn Λ a x → StopIn Λ a y → x.At v a s → y.At v a t → s < t → newTime g x s < newTime g y t
  alive : ∀ a x s, StopIn Λ a x → x.At v a s → Alive v a s → Alive v a (newTime g x s)
  inner : ∀ b x, CutIn Λ b x → (cutMv g x).Inner
  cuts : ∀ b x y, CutIn Λ b x → CutIn Λ b y → x.pos < y.pos → (cutMv g x).pos < (cutMv g y).pos

variable {v : I01.SurfaceInput} {Λ : List Part} {a b : S12.Address} {g : ℕ → ℝ} {P Q : Part}

theorem mv_home (P : Part) : (mv g P).home = P.home := by cases P <;> rfl

theorem StopIn.uses {x : Stop} (h : StopIn Λ a x) (k : ℕ) (τ : ℝ≥0) (hx : x = .mark k τ) : ∃ P ∈ Λ, P.Uses k (0,a) τ := by
  subst hx
  rcases h with ⟨P,hP,⟨f,rfl⟩ | ⟨e,rfl⟩ | rfl⟩ | ⟨i,h,-⟩
  · exact ⟨_,hP,τ,.inl rfl,rfl,rfl⟩
  · exact ⟨_,hP,τ,.inr rfl,rfl,rfl⟩
  · exact ⟨_,hP,τ,rfl,rfl,rfl⟩
  · cases h

theorem Close.le (F : Base v) (H : Whole v Λ) (C : Close v Λ g) {x y : Stop} {s t : ℝ≥0} (hx : StopIn Λ a x) (hy : StopIn Λ a y) (h1 : x.At v a s) (h2 : y.At v a t) (h : s ≤ t) : newTime g x s ≤ newTime g y t := by
  rcases h.lt_or_eq with h | rfl
  · exact (C.order a x y s t hx hy h1 h2 h).le
  · rw [stop_eq F H h1 h2 hx.uses hy.uses]

theorem Close.cuts_le (H : Whole v Λ) (C : Close v Λ g) {x y : Cut} (hx : CutIn Λ b x) (hy : CutIn Λ b y) (h : x.pos ≤ y.pos) : (cutMv g x).pos ≤ (cutMv g y).pos := by
  rcases h.lt_or_eq with h | h
  · exact (C.cuts b x y hx hy h).le
  · obtain ⟨P,hP,e,f,h1,h2⟩ := hx
    obtain ⟨Q,hQ,e',f',h3,h4⟩ := hy
    have c := arc_cuts (H.proper P hP) h1
    have c' := arc_cuts (H.proper Q hQ) h3
    rw [cut_eq (b := b) H hP hQ (by rcases h2 with rfl | rfl; exacts [c.1,c.2.1]) (by rcases h4 with rfl | rfl; exacts [c'.1,c'.2.1]) h (fun k φ he => arc_uses h1 (h2.imp (fun h => h.symm.trans he) fun h => h.symm.trans he))
      fun k φ he => arc_uses h3 (h4.imp (fun h => h.symm.trans he) fun h => h.symm.trans he)]

theorem mv_proper (H : Whole v Λ) (C : Close v Λ g) (hP : P ∈ Λ) : Proper v (mv g P) := by
  have h := H.proper P hP
  cases P with
  | sweep a e f =>
    obtain ⟨s,t,p,h1,h2,h3,h4,h5⟩ := h
    have he : StopIn Λ a e := .inl ⟨_,hP,.inl ⟨f,rfl⟩⟩
    have hf : StopIn Λ a f := .inl ⟨_,hP,.inr (.inl ⟨e,rfl⟩)⟩
    obtain ⟨p',q1,q2⟩ := C.alive a f t hf h3 ⟨p,h1,h5⟩
    exact ⟨_,_,p',q1,C.stop a e s he h2,C.stop a f t hf h3,C.order a e f s t he hf h2 h3 h4,q2⟩
  | rest a e =>
    obtain ⟨s,p,h1,h2,h3,h4⟩ := h
    have he : StopIn Λ a e := .inl ⟨_,hP,.inr (.inr rfl)⟩
    obtain ⟨p',q1,q2⟩ := C.alive a e s he h2 ⟨p,h1,h3⟩
    cases Option.some.inj (h1.symm.trans q1)
    exact ⟨_,p,q1,C.stop a e s he h2,q2,h4⟩
  | bridge a i => exact h
  | slice a i e f =>
    have hA : ArcOf (.slice a i e f) (kid a i) e f := .inl ⟨a,i,rfl,rfl⟩
    exact ⟨h.1,C.inner _ e ⟨_,hP,e,f,hA,.inl rfl⟩,C.inner _ f ⟨_,hP,e,f,hA,.inr rfl⟩,C.cuts _ e f ⟨_,hP,e,f,hA,.inl rfl⟩ ⟨_,hP,e,f,hA,.inr rfl⟩ h.2.2.2⟩
  | central e f =>
    have hA : ArcOf (.central e f) [] e f := .inr ⟨rfl,rfl⟩
    exact ⟨C.inner _ e ⟨_,hP,e,f,hA,.inl rfl⟩,C.inner _ f ⟨_,hP,e,f,hA,.inr rfl⟩,C.cuts _ e f ⟨_,hP,e,f,hA,.inl rfl⟩ ⟨_,hP,e,f,hA,.inr rfl⟩ h.2.2⟩

/-- Work of a moved part. -/
theorem mv_works (F : Base v) (H : Whole v Λ) (C : Close v Λ g) (hP : P ∈ Λ) {τ : ℝ≥0} (h : WorksAt v (mv g P) a τ) :
    (∃ e f s t, P = .sweep a e f ∧ e.At v a s ∧ f.At v a t ∧ s < t ∧ newTime g e s < τ ∧ τ < newTime g f t) ∨ ∃ e s, P = .rest a e ∧ e.At v a s ∧ newTime g e s < τ := by
  have hp := H.proper P hP
  cases P with
  | sweep b e f =>
    obtain ⟨rfl,s',t',h1,h2,h3,h4⟩ := h
    obtain ⟨s,t,-,-,k1,k2,k3,-⟩ := hp
    have he : StopIn Λ a e := .inl ⟨_,hP,.inl ⟨f,rfl⟩⟩
    have hf : StopIn Λ a f := .inl ⟨_,hP,.inr (.inl ⟨e,rfl⟩)⟩
    rw [P2148.at_only F.tree h1 (C.stop a e s he k1)] at h3
    rw [P2148.at_only F.tree h2 (C.stop a f t hf k2)] at h4
    exact .inl ⟨e,f,s,t,rfl,k1,k2,k3,h3,h4⟩
  | rest b e =>
    obtain ⟨rfl,s',h1,h3⟩ := h
    obtain ⟨s,-,-,k1,-⟩ := hp
    rw [P2148.at_only F.tree h1 (C.stop a e s (.inl ⟨_,hP,.inr (.inr rfl)⟩) k1)] at h3
    exact .inr ⟨e,s,rfl,k1,h3⟩
  | bridge => exact h.elim
  | slice => exact h.elim
  | central => exact h.elim

/-- A moved part does not work at a stop at which the old one did not work. -/
theorem mv_away (F : Base v) (H : Whole v Λ) (C : Close v Λ g) (hP : P ∈ Λ) {y : Stop} {σ : ℝ≥0} (hy : StopIn Λ a y) (h1 : y.At v a σ) (hn : ¬ WorksAt v P a σ) : ¬ WorksAt v (mv g P) a (newTime g y σ) := by
  intro h
  rcases mv_works F H C hP h with ⟨e,f,s,t,rfl,k1,k2,k3,k4,k5⟩ | ⟨e,s,rfl,k1,k4⟩
  · rcases le_or_gt σ s with q | q
    · exact absurd (C.le F H hy (.inl ⟨_,hP,.inl ⟨f,rfl⟩⟩) h1 k1 q) (not_le.2 k4)
    rcases le_or_gt t σ with q' | q'
    · exact absurd (C.le F H (.inl ⟨_,hP,.inr (.inl ⟨e,rfl⟩)⟩) hy k2 h1 q') (not_le.2 k5)
    · exact hn ⟨rfl,s,t,k1,k2,q,q'⟩
  · rcases le_or_gt σ s with q | q
    · exact absurd (C.le F H hy (.inl ⟨_,hP,.inr (.inr rfl)⟩) h1 k1 q) (not_le.2 k4)
    · exact hn ⟨rfl,s,k1,q⟩

theorem CutAt.born (H : Whole v Λ) {i : ℕ} (h : CutAt Λ a i) : ∃ k τ, BornAt v a i k τ := by
  obtain ⟨P,hP,rfl | ⟨e,f,rfl⟩⟩ := h
  · obtain ⟨k,τ,c,h1,-⟩ := H.proper _ hP; exact ⟨k,τ,h1⟩
  · obtain ⟨⟨k,τ,c,h1,-⟩,-⟩ := H.proper _ hP; exact ⟨k,τ,h1⟩

theorem mv_clash (F : Base v) (H : Whole v Λ) (C : Close v Λ g) (hP : P ∈ Λ) (hQ : Q ∈ Λ) (hA : Apart v P Q) {τ : ℝ≥0} (h : WorksAt v (mv g P) a τ) : ¬ Happens v (mv g Q) a τ := by
  have birth : ∀ i k, BornAt v a i k τ → CutAt Λ a i → Happens v Q a τ → False := fun i k hb hc hh =>
    mv_away F H C hP (y := .jump i) (σ := τ) (.inr ⟨i,rfl,hc⟩) ⟨k,hb⟩ (fun hw => hA.1 a τ hw hh) h
  rintro (h' | ⟨i,k,hb,h'⟩ | ⟨i,k,c,d,hb,h1,h2⟩)
  · rcases mv_works F H C hP h with ⟨e,f,s,t,rfl,k1,k2,k3,k4,k5⟩ | ⟨e,s,rfl,k1,k4⟩ <;> rcases mv_works F H C hQ h' with ⟨e',f',s',t',rfl,m1,m2,m3,m4,m5⟩ | ⟨e',s',rfl,m1,m4⟩
    · have he : StopIn Λ a e := .inl ⟨_,hP,.inl ⟨f,rfl⟩⟩
      have hf : StopIn Λ a f := .inl ⟨_,hP,.inr (.inl ⟨e,rfl⟩)⟩
      have he' : StopIn Λ a e' := .inl ⟨_,hQ,.inl ⟨f',rfl⟩⟩
      have hf' : StopIn Λ a f' := .inl ⟨_,hQ,.inr (.inl ⟨e',rfl⟩)⟩
      rcases le_or_gt t s' with q | q
      · exact lt_asymm (k5.trans_le (C.le F H hf he' k2 m1 q)) m4
      rcases le_or_gt t' s with q' | q'
      · exact lt_asymm (m5.trans_le (C.le F H hf' he m2 k1 q')) k4
      obtain ⟨x,x1,x2⟩ := exists_between (max_lt (lt_min k3 q') (lt_min q m3))
      rw [max_lt_iff] at x1; rw [lt_min_iff] at x2
      exact hA.1 a x ⟨rfl,s,t,k1,k2,x1.1,x2.1⟩ (.inl ⟨rfl,s',t',m1,m2,x1.2,x2.2⟩)
    · have hf : StopIn Λ a f := .inl ⟨_,hP,.inr (.inl ⟨e,rfl⟩)⟩
      rcases le_or_gt t s' with q | q
      · exact lt_asymm (k5.trans_le (C.le F H hf (.inl ⟨_,hQ,.inr (.inr rfl)⟩) k2 m1 q)) m4
      obtain ⟨x,x1,x2⟩ := exists_between (max_lt k3 q)
      rw [max_lt_iff] at x1
      exact hA.1 a x ⟨rfl,s,t,k1,k2,x1.1,x2⟩ (.inl ⟨rfl,s',m1,x1.2⟩)
    · have hf : StopIn Λ a f' := .inl ⟨_,hQ,.inr (.inl ⟨e',rfl⟩)⟩
      rcases le_or_gt t' s with q | q
      · exact lt_asymm (m5.trans_le (C.le F H hf (.inl ⟨_,hP,.inr (.inr rfl)⟩) m2 k1 q)) k4
      obtain ⟨x,x1,x2⟩ := exists_between (max_lt q m3)
      rw [max_lt_iff] at x1
      exact hA.1 a x ⟨rfl,s,k1,x1.1⟩ (.inl ⟨rfl,s',t',m1,m2,x1.2,x2⟩)
    · obtain ⟨x,x1⟩ := exists_gt (max s s')
      rw [max_lt_iff] at x1
      exact hA.1 a x ⟨rfl,s,k1,x1.1⟩ (.inl ⟨rfl,s',m1,x1.2⟩)
  · refine birth i k hb ⟨Q,hQ,?_⟩ (.inr (.inl ⟨i,k,hb,?_⟩)) <;>
    · cases Q <;> rcases h' with h' | ⟨e,f,h'⟩ <;> cases h' <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl⟩
  · rw [mv_home] at h1
    exact birth i k hb (H.jumps a i (.inr ⟨Q,hQ,d,h2 ▸ h1⟩)) (.inr (.inr ⟨i,k,c,d,hb,h1,h2⟩))

theorem mv_arc {e' f' : Cut} (h : ArcOf (mv g P) b e' f') : ∃ e f, ArcOf P b e f ∧ e' = cutMv g e ∧ f' = cutMv g f := by
  rcases h with ⟨a,i,h,rfl⟩ | ⟨h,rfl⟩ <;> cases P <;> cases h
  · exact ⟨_,_,.inl ⟨_,_,rfl,rfl⟩,rfl,rfl⟩
  · exact ⟨_,_,.inr ⟨rfl,rfl⟩,rfl,rfl⟩

theorem arc_mv {e f : Cut} (h : ArcOf P b e f) : ArcOf (mv g P) b (cutMv g e) (cutMv g f) := by
  rcases h with ⟨a,i,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨a,i,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem mv_apart (F : Base v) (H : Whole v Λ) (C : Close v Λ g) (hP : P ∈ Λ) (hQ : Q ∈ Λ) (hA : Apart v P Q) : Apart v (mv g P) (mv g Q) := by
  refine ⟨fun a τ => mv_clash F H C hP hQ hA,fun a τ => mv_clash F H C hQ hP (apart_symm hA),fun a i h h' => ?_,fun b e f e' f' h h' => ?_⟩
  · refine hA.2.2.1 a i ?_ ?_
    · cases P <;> cases h; rfl
    · cases Q <;> cases h'; rfl
  · obtain ⟨e,f,h1,rfl,rfl⟩ := mv_arc h
    obtain ⟨e',f',h2,rfl,rfl⟩ := mv_arc h'
    exact (hA.2.2.2 b e f e' f' h1 h2).imp (C.cuts_le H ⟨P,hP,e,f,h1,.inr rfl⟩ ⟨Q,hQ,e',f',h2,.inl rfl⟩) (C.cuts_le H ⟨Q,hQ,e',f',h2,.inr rfl⟩ ⟨P,hP,e,f,h1,.inl rfl⟩)

/-! ### The moved family -/

theorem begins_mv {e : Stop} (h : Begins P a e) : Begins (mv g P) a (stopMv g e) := by
  rcases h with ⟨f,rfl⟩ | rfl
  · exact .inl ⟨_,rfl⟩
  · exact .inr rfl

theorem mv_row (F : Base v) (H : Whole v Λ) (C : Close v Λ g) (hv : Vis Λ a) : Row v (Λ.map (mv g)) a := by
  refine ⟨?_,fun e' f' h => ?_,fun P' h => ?_⟩
  · obtain ⟨P,hP,h⟩ := begin_start F H hv
    exact ⟨_,List.mem_map_of_mem hP,begins_mv h⟩
  · obtain ⟨P,hP,h⟩ := List.mem_map.1 h
    cases P <;> cases h
    obtain ⟨Q,hQ,h⟩ := begin_succ F H hP
    exact ⟨_,List.mem_map_of_mem hQ,begins_mv h⟩
  · obtain ⟨P,hP,rfl⟩ := List.mem_map.1 h
    exact mv_proper H C hP

theorem not_cut (H : Whole v Λ) (hP : P ∈ Λ) {i : ℕ} {k : Fin 2} {σ : ℝ≥0} (hb : BornAt v a i k σ) (hw : WorksAt v P a σ) : ¬ CutAt Λ a i := by
  rintro ⟨Q,hQ,h⟩
  refine (H.apart P hP Q hQ ?_).1 a σ hw (.inr (.inl ⟨i,k,hb,h⟩))
  rintro rfl
  rcases h with rfl | ⟨e,f,rfl⟩ <;> exact hw

/-- **Work goes on**: a child which is cut off by a passage is cut off by a passage of the moved family. -/
theorem mv_cover (F : Base v) (H : Whole v Λ) (C : Close v Λ g) (hP : P ∈ Λ) {i : ℕ} {k : Fin 2} {σ : ℝ≥0} (hb : BornAt v a i k σ) (hw : WorksAt v P a σ) : ∃ Q ∈ Λ, WorksAt v (mv g Q) a σ := by
  by_contra hn
  have R := mv_row (g := g) F H C (a := a) ⟨P,hP,[],by rw [below_self]; exact P2148.works_home hw⟩
  obtain ⟨e,h1,s,h2,h3⟩ := clock_walk F R (Q := fun e => ∃ s, e.At v a s ∧ s < σ) ⟨0,rfl,(P2148.born_alive hb).1⟩ (by
    rintro e' f' h ⟨s,h1,h2⟩
    obtain ⟨Q,hQ,h⟩ := List.mem_map.1 h
    obtain ⟨s',t,-,-,k1,k2,-⟩ := mv_proper H C hQ |> (h ▸ ·)
    obtain rfl := P2148.at_only F.tree h1 k1
    rcases lt_trichotomy t σ with q | rfl | q
    · exact ⟨t,k2,q⟩
    · exfalso
      cases f' with
      | start => exact absurd ((show t = 0 from k2) ▸ (P2148.born_alive hb).1) (lt_irrefl _)
      | mark k' τ => exact k2.1 ▸ k2.2.2 i k <| k2.1 ▸ hb
      | jump i' =>
        obtain ⟨k',k2⟩ := k2
        obtain rfl := F.tree.apart _ _ _ _ _ _ hb k2
        refine not_cut H hP hb hw (H.jumps a i (.inl ⟨Q,hQ,?_⟩))
        cases Q <;> simp only [mv, Part.sweep.injEq, reduceCtorEq] at h
        rename_i e f
        obtain ⟨rfl,-,h⟩ := h
        cases f <;> cases h
        exact ⟨_,.inl rfl⟩
    · exact absurd ⟨Q,hQ,h ▸ ⟨rfl,s,t,h1,k2,h2,q⟩⟩ hn)
  obtain ⟨Q,hQ,h⟩ := List.mem_map.1 h1
  exact hn ⟨Q,hQ,h ▸ ⟨rfl,s,h2,h3⟩⟩

theorem mv_uses (H : Whole v Λ) (hP : P ∈ Λ) {k : ℕ} {x : ℕ × S12.Address} {φ : ℝ} (h : (mv g P).Uses k x φ) :
    (∃ a τ, x = (0,a) ∧ φ = (g k).toNNReal ∧ StopIn Λ a (.mark k τ) ∧ (Stop.mark k τ).At v a τ ∧ P.Uses k x τ) ∨ ∃ b ψ, x = (1,b) ∧ φ = g k ∧ CutIn Λ b (.mark k ψ) ∧ P.Uses k x ψ := by
  have hp := H.proper P hP
  have stp : ∀ {e : Stop} {τ : ℝ≥0}, stopMv g e = .mark k τ → ∃ τ', e = .mark k τ' ∧ τ = (g k).toNNReal := fun {e τ} h => by cases e <;> cases h; exact ⟨_,rfl,rfl⟩
  have ct : ∀ {e : Cut} {τ : ℝ}, cutMv g e = .mark k τ → ∃ τ', e = .mark k τ' ∧ τ = g k := fun {e τ} h => by cases e <;> cases h; exact ⟨_,rfl,rfl⟩
  cases P with
  | sweep a e f =>
    obtain ⟨τ,h1,rfl,rfl⟩ := h
    obtain ⟨s,t,-,-,k1,k2,-⟩ := hp
    left
    rcases h1 with h1 | h1 <;> obtain ⟨τ',rfl,rfl⟩ := stp h1
    · exact ⟨a,τ',rfl,rfl,.inl ⟨_,hP,.inl ⟨f,rfl⟩⟩,k1.1 ▸ k1,τ',.inl rfl,rfl,rfl⟩
    · exact ⟨a,τ',rfl,rfl,.inl ⟨_,hP,.inr (.inl ⟨e,rfl⟩)⟩,k2.1 ▸ k2,τ',.inr rfl,rfl,rfl⟩
  | rest a e =>
    obtain ⟨τ,h1,rfl,rfl⟩ := h
    obtain ⟨s,-,-,k1,-⟩ := hp
    obtain ⟨τ',rfl,rfl⟩ := stp h1
    exact .inl ⟨a,τ',rfl,rfl,.inl ⟨_,hP,.inr (.inr rfl)⟩,k1.1 ▸ k1,τ',rfl,rfl,rfl⟩
  | bridge => exact h.elim
  | slice a i e f =>
    obtain ⟨h1,rfl⟩ := h
    right
    have hA : ArcOf (.slice a i e f) (kid a i) e f := .inl ⟨a,i,rfl,rfl⟩
    rcases h1 with h1 | h1 <;> obtain ⟨τ',rfl,rfl⟩ := ct h1
    · exact ⟨_,τ',rfl,rfl,⟨_,hP,_,_,hA,.inl rfl⟩,.inl rfl,rfl⟩
    · exact ⟨_,τ',rfl,rfl,⟨_,hP,_,_,hA,.inr rfl⟩,.inr rfl,rfl⟩
  | central e f =>
    obtain ⟨h1,rfl⟩ := h
    right
    have hA : ArcOf (.central e f) [] e f := .inr ⟨rfl,rfl⟩
    rcases h1 with h1 | h1 <;> obtain ⟨τ',rfl,rfl⟩ := ct h1
    · exact ⟨_,τ',rfl,rfl,⟨_,hP,_,_,hA,.inl rfl⟩,.inl rfl,rfl⟩
    · exact ⟨_,τ',rfl,rfl,⟨_,hP,_,_,hA,.inr rfl⟩,.inr rfl,rfl⟩

theorem mv_marks (H : Whole v Λ) (C : Close v Λ g) (hP : P ∈ Λ) (hQ : Q ∈ Λ) {k k' : ℕ} {x x' : ℕ × S12.Address} {φ φ' : ℝ} (h : (mv g P).Uses k x φ) (h' : (mv g Q).Uses k' x' φ') :
    k = k' ↔ x = x' ∧ φ = φ' := by
  rcases mv_uses H hP h with ⟨a,τ,rfl,rfl,h1,h2,h3⟩ | ⟨b,ψ,rfl,rfl,h1,h3⟩ <;> rcases mv_uses H hQ h' with ⟨a',τ',rfl,rfl,h1',h2',h3'⟩ | ⟨b',ψ',rfl,rfl,h1',h3'⟩
  · have M := H.marks P hP Q hQ _ _ _ _ _ _ h3 h3'
    refine ⟨fun e => ⟨(M.1 e).1,by rw [e]⟩,fun ⟨e,e'⟩ => ?_⟩
    cases e
    have e' : (g k).toNNReal = (g k').toNNReal := by exact_mod_cast e'
    refine M.2 ⟨rfl,?_⟩
    rcases lt_trichotomy τ τ' with q | q | q
    · exact absurd e' (C.order _ _ _ _ _ h1 h1' h2 h2' q).ne
    · rw [q]
    · exact absurd e' (C.order _ _ _ _ _ h1' h1 h2' h2 q).ne'
  · have M := H.marks P hP Q hQ _ _ _ _ _ _ h3 h3'
    exact ⟨fun e => (by simpa using (M.1 e).1 : False).elim,fun e => (by simpa using e.1 : False).elim⟩
  · have M := H.marks P hP Q hQ _ _ _ _ _ _ h3 h3'
    exact ⟨fun e => (by simpa using (M.1 e).1 : False).elim,fun e => (by simpa using e.1 : False).elim⟩
  · have M := H.marks P hP Q hQ _ _ _ _ _ _ h3 h3'
    refine ⟨fun e => ⟨(M.1 e).1,by rw [e]⟩,fun ⟨e,e'⟩ => ?_⟩
    cases e
    refine M.2 ⟨rfl,?_⟩
    rcases lt_trichotomy ψ ψ' with q | q | q
    · exact absurd e' (C.cuts _ _ _ h1 h1' q).ne
    · exact q
    · exact absurd e' (C.cuts _ _ _ h1' h1 q).ne'

theorem mv_cutAt {i : ℕ} (h : CutAt Λ a i) : CutAt (Λ.map (mv g)) a i := by
  obtain ⟨P,hP,rfl | ⟨e,f,rfl⟩⟩ := h
  · exact ⟨_,List.mem_map_of_mem hP,.inl rfl⟩
  · exact ⟨_,List.mem_map_of_mem hP,.inr ⟨_,_,rfl⟩⟩

theorem ring_cover {b : S12.Address} (hp : ∀ P ∈ Λ, Proper v P) (h0 : ∃ P ∈ Λ, ∃ f, ArcOf P b .start f) (hs : ∀ P ∈ Λ, ∀ e f, ArcOf P b e f → f ≠ .stop → ∃ Q ∈ Λ, ∃ g, ArcOf Q b f g) {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) :
    ∃ P ∈ Λ, ∃ e f, ArcOf P b e f ∧ e.pos ≤ φ ∧ φ ≤ f.pos := by
  by_contra hn
  refine (ring_walk hp h0 hs (Q := fun e => e.pos ≤ φ ∧ e ≠ .stop) ⟨hφ.1,by simp⟩ fun P hP e f h q => ?_).2 rfl
  have h1 : f.pos < φ := not_le.1 fun h1 => hn ⟨P,hP,e,f,h,q.1,h1⟩
  exact ⟨h1.le,by rintro rfl; exact absurd hφ.2 (not_le.2 h1)⟩

theorem mv_rings (H : Whole v Λ) (hb : b = [] ∨ ∃ P ∈ Λ, ∃ e f, ArcOf P b e f) : (∃ P ∈ Λ.map (mv g), ∃ f, ArcOf P b .start f) ∧
    ∀ P ∈ Λ.map (mv g), ∀ e f, ArcOf P b e f → f ≠ .stop → ∃ Q ∈ Λ.map (mv g), ∃ g, ArcOf Q b f g := by
  constructor
  · obtain ⟨P,hP,f,h⟩ := arc_start H hb
    exact ⟨_,List.mem_map_of_mem hP,_,arc_mv h⟩
  · intro P' hP' e' f' h hf
    obtain ⟨P,hP,rfl⟩ := List.mem_map.1 hP'
    obtain ⟨e,f,h1,rfl,rfl⟩ := mv_arc h
    obtain ⟨Q,hQ,x,h2⟩ := arc_succ H hP h1 (by rintro rfl; exact hf rfl)
    exact ⟨_,List.mem_map_of_mem hQ,_,arc_mv h2⟩

/-- **The moved family is a cut of the whole surface again.** -/
theorem whole_move (F : Base v) (H : Whole v Λ) (C : Close v Λ g) : Whole v (Λ.map (mv g)) := by
  have hp : ∀ P ∈ Λ.map (mv g), Proper v P := fun P' h => by obtain ⟨P,hP,rfl⟩ := List.mem_map.1 h; exact mv_proper H C hP
  refine ⟨hp,?_,?_,?_,?_,?_,?_⟩
  · intro P' h Q' h' hne
    obtain ⟨P,hP,rfl⟩ := List.mem_map.1 h
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.1 h'
    exact mv_apart F H C hP hQ (H.apart P hP Q hQ fun e => hne (e ▸ rfl))
  · refine List.Nodup.map_on (fun P hP Q hQ e => by_contra fun hne => ?_) H.nodup
    exact apart_self (mv_proper H C hP) (by have := mv_apart F H C hP hQ (H.apart P hP Q hQ hne); rwa [← e] at this)
  · intro P' h Q' h' k x φ k' x' φ' h1 h2
    obtain ⟨P,hP,rfl⟩ := List.mem_map.1 h
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.1 h'
    exact mv_marks H C hP hQ h1 h2
  · intro a i k τ hb
    obtain ⟨P,hP,(h | ⟨i',k',hb',h⟩ | ⟨i',k',c,d,hb',h1,h2⟩) | ⟨a₀,i₀,k₀,σ,c,h1,h2,h3⟩⟩ := H.births a i k τ hb
    · obtain ⟨Q,hQ,h⟩ := mv_cover F H C hP hb h
      exact ⟨_,List.mem_map_of_mem hQ,.inl (.inl h)⟩
    · refine ⟨_,List.mem_map_of_mem hP,.inl (.inr (.inl ⟨i',k',hb',?_⟩))⟩
      rcases h with rfl | ⟨e,f,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_,_,rfl⟩
    · exact ⟨_,List.mem_map_of_mem hP,.inl (.inr (.inr ⟨i',k',c,d,hb',(mv_home P).trans h1,h2⟩))⟩
    · obtain ⟨Q,hQ,h⟩ := mv_cover F H C hP h1 h2
      exact ⟨_,List.mem_map_of_mem hQ,.inr ⟨a₀,i₀,k₀,σ,c,h1,h,h3⟩⟩
  · intro a i h
    refine mv_cutAt (H.jumps a i ?_)
    rcases h with ⟨P',hP',e',h⟩ | ⟨P',hP',c,h⟩ <;> obtain ⟨P,hP,rfl⟩ := List.mem_map.1 hP'
    · left
      have hj : ∀ {e : Stop}, stopMv g e = .jump i → e = .jump i := fun {e} h => by cases e <;> cases h; rfl
      refine ⟨P,hP,?_⟩
      rcases h with h | ⟨f,h⟩ | h <;> cases P <;> simp only [mv, Part.sweep.injEq, Part.rest.injEq, reduceCtorEq] at h
      · obtain ⟨rfl,-,h⟩ := h; rw [hj h]; exact ⟨_,.inl rfl⟩
      · obtain ⟨rfl,h,-⟩ := h; rw [hj h]; exact ⟨.start,.inr (.inl ⟨_,rfl⟩)⟩
      · obtain ⟨rfl,h⟩ := h; rw [hj h]; exact ⟨.start,.inr (.inr rfl)⟩
    · exact .inr ⟨P,hP,c,(mv_home P).symm.trans h⟩
  · intro b hb φ hφ
    have hb' : b = [] ∨ ∃ P ∈ Λ, ∃ e f, ArcOf P b e f := hb.imp_right fun ⟨P',hP',e',f',h⟩ => by
      obtain ⟨P,hP,rfl⟩ := List.mem_map.1 hP'
      obtain ⟨e,f,h,-⟩ := mv_arc h
      exact ⟨P,hP,e,f,h⟩
    obtain ⟨h0,hs⟩ := mv_rings H hb'
    exact ring_cover hp h0 hs hφ

/-- **The moved tiling.** -/
theorem tiling_move {r : Full} (F : Base r.1.1) {π ρ : List Part} (h1 : Fits r π) (h2 : Tiling r π ρ) (C : Close r.1.1 (π ++ ρ) g) (hπ : ∀ P ∈ π, mv g P = P)
    (hl : ∀ P ∈ ρ, ∀ b e f, ArcOf P b e f → ∃ y ∈ arc r b (cutMv g e).pos (cutMv g f).pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q) : Tiling r π (ρ.map (mv g)) := by
  have W := whole_move F (whole_of h1 h2) C
  rw [List.map_append, List.map_congr_left hπ, List.map_id'] at W
  refine ⟨fun P hP => W.proper P (List.mem_append_right _ hP),W.nodup.pairwise_of_forall_ne fun P hP Q hQ h => W.apart P hP Q hQ h,W.marks,W.births,W.jumps,W.rings,?_⟩
  rintro P' hP' b e' f' h
  obtain ⟨P,hP,rfl⟩ := List.mem_map.1 hP'
  obtain ⟨e,f,h₁,rfl,rfl⟩ := mv_arc h
  exact hl P hP b e f h₁

end CriticalFK.P2150
