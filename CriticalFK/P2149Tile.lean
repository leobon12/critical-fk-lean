import CriticalFK.P2149Cuts

/-! P2149, part 2 (deterministic): the tiling. `All v π`: between two neighbouring stops of an open clock one passage, after the last stop the rest, every child with a clock is cut off (a bridge, or arcs of its ring between
neighbouring cuts), and the arcs of the central ring. This is a finite set which contains π (`all_of`), its parts do nothing twice (`all_apart`), and together they cut the whole surface (`tiling`). -/
set_option autoImplicit false
noncomputable section
open Set Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2149
open P1548
open P598 (BornAt nodeAt kid below' lifeOf perimOf)
open P2067 (Alive TreeFine)
open P2148 (kid_two prefix_kid prefix_up kid_long born_alive at_only)

/-- The caller b has this colour. -/
def Sign (v : I01.SurfaceInput) (b : S12.Address) (s : Bool) : Prop := ∃ c, nodeAt v b = some c ∧ c.2.1 = s

/-- **The parts of the tiling.** -/
inductive All (v : I01.SurfaceInput) (π : List Part) : Part → Prop
  | sweep (a : S12.Address) (e f : Stop) : Open π a → Next (tm v a) (stops π a) e f → All v π (.sweep a e f)
  | rest (a : S12.Address) (e : Stop) : Open π a → e ∈ stops π a → (∀ g ∈ stops π a, tm v a g ≤ tm v a e) → All v π (.rest a e)
  | bridge (a : S12.Address) (i : ℕ) : Open π (kid a i) → Sign v (kid a i) false → All v π (.bridge a i)
  | slice (a : S12.Address) (i : ℕ) (e f : Cut) : Open π (kid a i) → Sign v (kid a i) true → Next Cut.pos (cuts π (kid a i)) e f → All v π (.slice a i e f)
  | central (e f : Cut) : Next Cut.pos (cuts π []) e f → All v π (.central e f)

variable {v : I01.SurfaceInput} {r : Full} {π : List Part} {a b d : S12.Address} {i : ℕ} {P Q : Part}

/-- Every stop has a time in the life of the caller. -/
theorem stop_at (G : Grown r.1.1) (F : Fits r π) {e : Stop} (he : e ∈ stops π a) : e.At r.1.1 a (tm r.1.1 a e) ∧ Alive r.1.1 a (tm r.1.1 a e) := by
  suffices h : ∃ t, e.At r.1.1 a t ∧ Alive r.1.1 a t by
    obtain ⟨t, h1, h2⟩ := h; rw [tm_at G h1]; exact ⟨h1, h2⟩
  rcases he with rfl | ⟨i, rfl, -⟩ | ⟨k, τ, rfl, P, hP, h⟩
  · obtain ⟨p, h1, h2, -⟩ := G.fine.live a
    exact ⟨0, rfl, p, h1, by exact_mod_cast h2⟩
  · obtain ⟨k, τ, h⟩ := G.born a i
    exact ⟨τ, ⟨k, h⟩, (born_alive h).2⟩
  · have := mark_touch G (F.proper P hP) h
    exact ⟨τ, this.1, this.2.2⟩

theorem stop_inj (G : Grown r.1.1) (F : Fits r π) {g g' : Stop} (hg : g ∈ stops π a) (hg' : g' ∈ stops π a) (h : tm r.1.1 a g = tm r.1.1 a g') : g = g' := by
  have i := (stop_at G F hg).1
  have i' := (stop_at G F hg').1
  rw [← h] at i'
  generalize tm r.1.1 a g = t at i i'
  rcases hg with rfl | ⟨j, rfl, -⟩ | ⟨k, φ, rfl, P, hP, p⟩ <;> rcases hg' with rfl | ⟨j', rfl, -⟩ | ⟨k', φ', rfl, P', hP', p'⟩
  · rfl
  · obtain ⟨_, i'⟩ := i'; exact absurd i (born_alive i').1.ne'
  · exact absurd i (i'.1.symm ▸ i'.2.1.ne')
  · obtain ⟨_, i⟩ := i; exact absurd i' (born_alive i).1.ne'
  · obtain ⟨_, i⟩ := i; obtain ⟨_, i'⟩ := i'
    rw [G.fine.apart _ _ _ _ _ _ i i']
  · obtain ⟨_, i⟩ := i; exact absurd (i'.1 ▸ i) (i'.2.2 _ _)
  · exact absurd i' (i.1.symm ▸ i.2.1.ne')
  · obtain ⟨_, i'⟩ := i'; exact absurd (i.1 ▸ i') (i.2.2 _ _)
  · obtain rfl := i.1.symm.trans i'.1
    rw [(F.marks P hP P' hP' _ _ _ _ _ _ p p').2 ⟨rfl, rfl⟩]

/-! ### π belongs to the tiling -/

/-- The stops of the parts of π are stops. -/
theorem stop_mem (hP : P ∈ π) {e : Stop} (h : (∃ f, P = .sweep a e f) ∨ (∃ f, P = .sweep a f e) ∨ P = .rest a e) : e ∈ stops π a := by
  cases e with
  | start => exact .inl rfl
  | jump i =>
    refine .inr (.inl ⟨i, rfl, seed_open ⟨P, hP, .inr ⟨a, i, ?_, rfl, .inr (.inr h)⟩⟩⟩)
    rcases h with ⟨f, rfl⟩ | ⟨f, rfl⟩ | rfl <;> rfl
  | mark k τ =>
    refine .inr (.inr ⟨k, τ, rfl, P, hP, ?_⟩)
    rcases h with ⟨f, rfl⟩ | ⟨f, rfl⟩ | rfl
    · exact ⟨τ, .inl rfl, rfl, rfl⟩
    · exact ⟨τ, .inr rfl, rfl, rfl⟩
    · exact ⟨τ, rfl, rfl, rfl⟩

theorem home_open (hP : P ∈ π) (h : P.home = some a) : Open π a := seed_open ⟨P, hP, .inl h⟩

theorem all_of (G : Grown r.1.1) (F : Fits r π) (hP : P ∈ π) : All r.1.1 π P := by
  have hp := F.proper P hP
  cases P with
  | sweep a e f =>
    obtain ⟨s, t, p, -, h2, h3, h4, -⟩ := hp
    have m1 := stop_mem (a := a) hP (.inl ⟨f, rfl⟩)
    have m2 := stop_mem (a := a) hP (.inr (.inl ⟨e, rfl⟩))
    refine .sweep a e f (home_open hP rfl) ⟨m1, m2, by rwa [tm_at G h2, tm_at G h3], fun g hg => ?_⟩
    by_contra hn
    push Not at hn
    rw [tm_at G h2, tm_at G h3] at hn
    exact quiet G F hP (u := tm r.1.1 a g) ⟨rfl, s, t, h2, h3, hn.1, hn.2⟩ hg (stop_at G F hg).1
  | rest a e =>
    obtain ⟨s, p, -, h2, -⟩ := hp
    refine .rest a e (home_open hP rfl) (stop_mem hP (.inr (.inr rfl))) fun g hg => ?_
    by_contra hn
    push Not at hn
    rw [tm_at G h2] at hn
    exact quiet G F hP (u := tm r.1.1 a g) ⟨rfl, s, h2, hn⟩ hg (stop_at G F hg).1
  | bridge a i =>
    obtain ⟨k, τ, c, -, h2, h3⟩ := hp
    exact .bridge a i (seed_open ⟨_, hP, .inr ⟨a, i, rfl, rfl, .inl rfl⟩⟩) ⟨c, h2, h3⟩
  | slice a i e f =>
    obtain ⟨⟨k, τ, c, -, h2, h3⟩, -⟩ := hp
    exact .slice a i e f (seed_open ⟨_, hP, .inr ⟨a, i, rfl, rfl, .inr (.inl ⟨e, f, rfl⟩)⟩⟩) ⟨c, h2, h3⟩ (arc_next F hP (.inl ⟨a, i, rfl, rfl⟩))
  | central e f => exact .central e f (arc_next F hP (.inr ⟨rfl, rfl⟩))

/-! ### The tiling is finite and proper -/

theorem all_finite (F : Fits r π) : {P | All v π P}.Finite := by
  have hO := open_finite π
  have hS := stops_finite F
  have hC := cuts_finite F
  have hK : {q : S12.Address × ℕ | Open π (kid q.1 q.2)}.Finite := hO.preimage fun q _ q' _ h => Prod.ext (kid_two h).1 (kid_two h).2
  refine ((((hO.biUnion fun a _ => ((hS a).prod (hS a)).image fun q => Part.sweep a q.1 q.2).union (hO.biUnion fun a _ => (hS a).image fun e => Part.rest a e)).union
    (hK.image fun q => Part.bridge q.1 q.2)).union ((hK.biUnion fun q _ => ((hC (kid q.1 q.2)).prod (hC (kid q.1 q.2))).image fun c => Part.slice q.1 q.2 c.1 c.2).union
      (((hC []).prod (hC [])).image fun c => Part.central c.1 c.2))).subset ?_
  rintro P (⟨a, e, f, h1, h2⟩ | ⟨a, e, h1, h2, -⟩ | ⟨a, i, h1, -⟩ | ⟨a, i, e, f, h1, -, h2⟩ | ⟨e, f, h2⟩)
  · exact .inl (.inl (.inl (mem_biUnion h1 ⟨(e,f), ⟨h2.1, h2.2.1⟩, rfl⟩)))
  · exact .inl (.inl (.inr (mem_biUnion h1 ⟨e, h2, rfl⟩)))
  · exact .inl (.inr ⟨(a,i), h1, rfl⟩)
  · exact .inr (.inl (mem_biUnion (x := (a,i)) h1 ⟨(e,f), ⟨h2.1, h2.2.1⟩, rfl⟩))
  · exact .inr (.inr ⟨(e,f), ⟨h2.1, h2.2.1⟩, rfl⟩)

theorem next_ok (F : Fits r π) {e f : Cut} (h : Next Cut.pos (cuts π b) e f) : CutsOk e f := ⟨cut_inner F h.1, cut_inner F h.2.1, h.2.2.1⟩

theorem all_proper (G : Grown r.1.1) (F : Fits r π) (h : All r.1.1 π P) : Proper r.1.1 P := by
  cases h with
  | sweep a e f h1 h2 =>
    obtain ⟨g1, -⟩ := stop_at G F h2.1
    obtain ⟨g2, p, g3, g4⟩ := stop_at G F h2.2.1
    exact ⟨_, _, p, g3, g1, g2, h2.2.2.1, g4⟩
  | rest a e h1 h2 h3 =>
    obtain ⟨g2, p, g3, g4⟩ := stop_at G F h2
    obtain ⟨p', k1, -, k2⟩ := G.fine.live a
    cases Option.some.inj (g3.symm.trans k1)
    exact ⟨_, p, g3, g2, g4, k2⟩
  | bridge a i h1 h2 =>
    obtain ⟨c, h2, h3⟩ := h2
    obtain ⟨k, τ, hb⟩ := G.born a i
    exact ⟨k, τ, c, hb, h2, h3⟩
  | slice a i e f h1 h2 h3 =>
    obtain ⟨c, h2, h4⟩ := h2
    obtain ⟨k, τ, hb⟩ := G.born a i
    exact ⟨⟨k, τ, c, hb, h2, h4⟩, next_ok F h3⟩
  | central e f h => exact next_ok F h

/-- Only marks of π are used. -/
theorem all_uses (h : All v π P) {k : ℕ} {x : ℕ × S12.Address} {φ : ℝ} (hu : P.Uses k x φ) : ∃ Q ∈ π, Q.Uses k x φ := by
  have clock : ∀ (a : S12.Address) (e : Stop) (τ : ℝ≥0), e ∈ stops π a → e = .mark k τ → ∃ Q ∈ π, Q.Uses k (0,a) τ := by
    rintro a e τ (rfl | ⟨i, rfl, -⟩ | ⟨k', τ', rfl, h⟩) h' <;> cases h'
    exact h
  have ring : ∀ (b : S12.Address) (e : Cut) (φ : ℝ), e ∈ cuts π b → e = .mark k φ → ∃ Q ∈ π, Q.Uses k (1,b) φ := by
    rintro a e τ (rfl | rfl | ⟨k', τ', rfl, h⟩) h' <;> cases h'
    exact h
  cases h with
  | sweep a e f h1 h2 =>
    obtain ⟨τ, h | h, rfl, rfl⟩ := hu
    · exact clock a e τ h2.1 h
    · exact clock a f τ h2.2.1 h
  | rest a e h1 h2 h3 => obtain ⟨τ, h, rfl, rfl⟩ := hu; exact clock a e τ h2 h
  | bridge => exact hu.elim
  | slice a i e f h1 h2 h3 =>
    obtain ⟨h | h, rfl⟩ := hu
    · exact ring _ e φ h3.1 h
    · exact ring _ f φ h3.2.1 h
  | central e f h3 =>
    obtain ⟨h | h, rfl⟩ := hu
    · exact ring _ e φ h3.1 h
    · exact ring _ f φ h3.2.1 h

/-! ### Nothing is done twice -/

theorem all_home (h : All v π P) (hh : P.home = some a) : Open π a := by
  cases h with
  | sweep a e f h1 h2 => cases Option.some.inj hh; exact h1
  | rest a e h1 h2 h3 => cases Option.some.inj hh; exact h1
  | bridge a i h1 h2 => cases Option.some.inj hh; exact open_up h1
  | slice a i e f h1 h2 h3 => cases Option.some.inj hh; exact open_up h1
  | central => cases hh

theorem all_arc (h : All v π P) {e f : Cut} (ho : ArcOf P b e f) : Next Cut.pos (cuts π b) e f := by
  rcases ho with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h <;> assumption

/-- Work in terms of times. -/
theorem works_tm (G : Grown v) {τ : ℝ≥0} (hw : WorksAt v P a τ) : (∃ e f, P = .sweep a e f ∧ tm v a e < τ ∧ τ < tm v a f) ∨ ∃ e, P = .rest a e ∧ tm v a e < τ := by
  cases P with
  | sweep b e f => obtain ⟨rfl, s, t, h1, h2, h3, h4⟩ := hw; exact .inl ⟨e, f, rfl, by rwa [tm_at G h1], by rwa [tm_at G h2]⟩
  | rest b e => obtain ⟨rfl, s, h1, h2⟩ := hw; exact .inr ⟨e, rfl, by rwa [tm_at G h1]⟩
  | bridge => exact hw.elim
  | slice => exact hw.elim
  | central => exact hw.elim

/-- No stop lies inside of a part. -/
theorem still (G : Grown v) (h : All v π P) {τ : ℝ≥0} (hw : WorksAt v P a τ) {g : Stop} (hg : g ∈ stops π a) : tm v a g ≠ τ := by
  rintro rfl
  rcases works_tm G hw with ⟨e, f, rfl, h1, h2⟩ | ⟨e, rfl, h1⟩
  · cases h with | sweep _ _ _ _ h3 => exact (h3.2.2.2 g hg).elim h1.not_ge h2.not_ge
  · cases h with | rest _ _ _ _ h3 => exact h1.not_ge (h3 g hg)

theorem all_clash (G : Grown r.1.1) (F : Fits r π) (hP : All r.1.1 π P) (hQ : All r.1.1 π Q) (hn : P ≠ Q) (a : S12.Address) (τ : ℝ≥0) (hw : WorksAt r.1.1 P a τ) : ¬ Happens r.1.1 Q a τ := by
  have child : ∀ i k, BornAt r.1.1 a i k τ → ¬ Open π (kid a i) := fun i k hb h =>
    still G hP hw (g := .jump i) (.inr (.inl ⟨i, rfl, h⟩)) (tm_at G ⟨k, hb⟩)
  rintro (hq | ⟨i, k, hb, h⟩ | ⟨i, k, b, c, hb, h1, rfl⟩)
  · rcases works_tm G hw with ⟨e, f, rfl, h1, h2⟩ | ⟨e, rfl, h1⟩ <;> rcases works_tm G hq with ⟨e', f', rfl, k1, k2⟩ | ⟨e', rfl, k1⟩
    · cases hP with | sweep _ _ _ _ h3 =>
      cases hQ with | sweep _ _ _ _ k3 =>
      rcases h3.apart k3 with h | h | ⟨h, h'⟩
      · exact (h2.trans_le h).not_gt k1
      · exact (k2.trans_le h).not_gt h1
      · exact hn (by rw [stop_inj G F h3.1 k3.1 h, stop_inj G F h3.2.1 k3.2.1 h'])
    · cases hP with | sweep _ _ _ _ h3 =>
      cases hQ with | rest _ _ _ _ k3 => exact ((k3 _ h3.2.1).trans_lt k1).not_gt h2
    · cases hP with | rest _ _ _ _ h3 =>
      cases hQ with | sweep _ _ _ _ k3 => exact ((h3 _ k3.2.1).trans_lt h1).not_gt k2
    · cases hP with | rest _ _ _ h0 h3 =>
      cases hQ with | rest _ _ _ k0 k3 => exact hn (by rw [stop_inj G F h0 k0 (le_antisymm (k3 _ h0) (h3 _ k0))])
  · refine child i k hb ?_
    rcases h with rfl | ⟨e, f, rfl⟩ <;> cases hQ <;> assumption
  · exact child i k hb (open_down (all_home hQ h1) (below_prefix c))

theorem all_apart (G : Grown r.1.1) (F : Fits r π) (hP : All r.1.1 π P) (hQ : All r.1.1 π Q) (hn : P ≠ Q) : Apart r.1.1 P Q := by
  refine ⟨all_clash G F hP hQ hn, all_clash G F hQ hP hn.symm, fun a i h1 h2 => hn (h1.trans h2.symm), fun b e f e' f' h1 h2 => ?_⟩
  have h3 := all_arc hP h1
  have k3 := all_arc hQ h2
  rcases h3.apart k3 with h | h | ⟨h, h'⟩
  · exact .inl h
  · exact .inr h
  · obtain rfl := cut_inj F h3.1 k3.1 h
    obtain rfl := cut_inj F h3.2.1 k3.2.1 h'
    exact absurd (arc_same h1 h2) hn

/-! ### Everything is covered -/

theorem all_ring (F : Fits r π) (h : b = [] ∨ ∃ a i, b = kid a i ∧ Open π b ∧ Sign v b true) {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) : ∃ P, All v π P ∧ ∃ e f, ArcOf P b e f ∧ e.pos ≤ φ ∧ φ ≤ f.pos := by
  obtain ⟨e, f, h1, h2, h3⟩ : ∃ e f, Next Cut.pos (cuts π b) e f ∧ e.pos ≤ φ ∧ φ ≤ f.pos := by
    rcases hφ.2.lt_or_eq with h | rfl
    · obtain ⟨e, f, h1, h2, h3⟩ := around (p := Cut.pos) (cuts_finite F b) (x := φ) ⟨.start, .inl rfl, hφ.1⟩ ⟨.stop, .inr (.inl rfl), h⟩
      exact ⟨e, f, h1, h2, h3.le⟩
    · obtain ⟨e, f, h1, h2, h3⟩ := around' (p := Cut.pos) (cuts_finite F b) (x := 1) ⟨.start, .inl rfl, zero_lt_one⟩ ⟨.stop, .inr (.inl rfl), le_rfl⟩
      exact ⟨e, f, h1, h2.le, h3⟩
  rcases h with rfl | ⟨a, i, rfl, h4, h5⟩
  · exact ⟨_, .central e f h1, e, f, .inr ⟨rfl, rfl⟩, h2, h3⟩
  · exact ⟨_, .slice a i e f h4 h5 h1, e, f, .inl ⟨a, i, rfl, rfl⟩, h2, h3⟩

/-- Every child with a clock is cut off. -/
theorem all_cut (G : Grown r.1.1) (F : Fits r π) (h : Open π (kid a i)) : ∃ P, All r.1.1 π P ∧ (P = .bridge a i ∨ ∃ e f, P = .slice a i e f) := by
  obtain ⟨c, h1, -⟩ := G.fine.live (kid a i)
  cases hs : c.2.1 with
  | false => exact ⟨_, .bridge a i h ⟨c, h1, hs⟩, .inl rfl⟩
  | true =>
    obtain ⟨P, h2, e, f, ⟨a', i', rfl, h3⟩ | ⟨-, h3⟩, -⟩ := all_ring (r := r) (v := r.1.1) F (b := kid a i) (.inr ⟨a, i, rfl, h, c, h1, hs⟩) (left_mem_Icc.2 zero_le_one)
    · obtain ⟨rfl, rfl⟩ := kid_two h3
      exact ⟨_, h2, .inr ⟨e, f, rfl⟩⟩
    · exact absurd h3 (kid_ne a i).1

/-- A birth of an open caller is a stop, or a part works then. -/
theorem all_busy (G : Grown r.1.1) (F : Fits r π) (ha : Open π a) {k : Fin 2} {τ : ℝ≥0} (hb : BornAt r.1.1 a i k τ) : Open π (kid a i) ∨ ∃ P, All r.1.1 π P ∧ WorksAt r.1.1 P a τ := by
  have hS := stops_finite F a
  have h0 : ∃ e ∈ stops π a, tm r.1.1 a e ≤ τ := ⟨.start, .inl rfl, by rw [tm_at G (e := .start) (t := 0) rfl]; exact zero_le⟩
  have hit : ∀ e ∈ stops π a, tm r.1.1 a e = τ → Open π (kid a i) := fun e he h => by
    have h1 := (stop_at G F he).1
    rw [h] at h1
    rcases he with rfl | ⟨j, rfl, hj⟩ | ⟨k', τ', rfl, -⟩
    · exact absurd h1 (born_alive hb).1.ne'
    · obtain ⟨k', h1⟩ := h1
      rwa [G.fine.apart _ _ _ _ _ _ hb h1]
    · exact absurd (h1.1 ▸ hb) (h1.2.2 _ _)
  by_cases h1 : ∃ f ∈ stops π a, τ < tm r.1.1 a f
  · obtain ⟨e, f, h2, h3, h4⟩ := around hS h0 h1
    rcases h3.lt_or_eq with h3 | h3
    · exact .inr ⟨_, .sweep a e f ha h2, rfl, _, _, (stop_at G F h2.1).1, (stop_at G F h2.2.1).1, h3, h4⟩
    · exact .inl (hit e h2.1 h3)
  · push Not at h1
    obtain ⟨e, h2, h3⟩ := exists_max_image (stops π a) (tm r.1.1 a) hS ⟨.start, .inl rfl⟩
    rcases (h1 e h2).lt_or_eq with h4 | h4
    · exact .inr ⟨_, .rest a e ha h2 h3, rfl, _, (stop_at G F h2).1, h4⟩
    · exact .inl (hit e h2 h4)

/-- A caller without a clock lies behind a child without a clock of a caller with a clock. -/
theorem first_shut (a : S12.Address) : Open π a ∨ ∃ a₀ i c, Open π a₀ ∧ ¬ Open π (kid a₀ i) ∧ a = below' (kid a₀ i) c := by
  induction a using P964.name_induction with
  | h0 => exact .inl (.inl rfl)
  | h1 => exact .inl (.inr (.inl rfl))
  | h2 a j ih =>
    rw [← P1860.kid_child]
    by_cases h : Open π (kid a j)
    · exact .inl h
    refine .inr ?_
    rcases ih with ha | ⟨a₀, i, c, h1, h2, rfl⟩
    · exact ⟨a, j, [], ha, h, by unfold below'; rw [ite_eq_right (kid_ne a j).1, List.append_nil]; rfl⟩
    · refine ⟨a₀, i, c ++ [j], h1, h2, ?_⟩
      have e : ∀ c, below' (kid a₀ i) c = kid a₀ i ++ c := fun c => by unfold below'; rw [ite_eq_right (kid_ne a₀ i).1]
      rw [e, e, ← List.append_assoc]
      show below' _ [j] = _
      unfold below'; rw [ite_eq_right (by simp [(kid_ne a₀ i).1])]

theorem all_births (G : Grown r.1.1) (F : Fits r π) {k : Fin 2} {τ : ℝ≥0} (hb : BornAt r.1.1 a i k τ) : ∃ P, All r.1.1 π P ∧ CoversBirth r.1.1 P a τ := by
  rcases first_shut (π := π) a with ha | ⟨a₀, j, c, h1, h2, h3⟩
  · rcases all_busy G F ha hb with h | ⟨P, h1, h2⟩
    · obtain ⟨P, h1, h2⟩ := all_cut G F h
      exact ⟨P, h1, .inl (.inr (.inl ⟨i, k, hb, h2⟩))⟩
    · exact ⟨P, h1, .inl (.inl h2)⟩
  · obtain ⟨k', σ, hσ⟩ := G.born a₀ j
    obtain ⟨P, h4, h5⟩ := (all_busy G F h1 hσ).resolve_left h2
    exact ⟨P, h4, .inr ⟨a₀, j, k', σ, c, hσ, h5, h3⟩⟩

/-! ### The new arcs are loose -/

theorem all_loose (G : Grown r.1.1) (F : Fits r π) (hP : All r.1.1 π P) (hn : P ∉ π) {e f : Cut} (ho : ArcOf P b e f) :
    ∃ y ∈ arc r b e.pos f.pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q := by
  have hN := all_arc hP ho
  have he := inner_range (cut_inner F hN.1)
  have hf := inner_range (cut_inner F hN.2.1)
  have only : ∀ Q ∈ π, ∀ e' f', ArcOf Q b e' f' → f.pos ≤ e'.pos ∨ f'.pos ≤ e.pos := fun Q hQ e' f' h =>
    (all_apart G F hP (all_of G F hQ) (fun k => hn (k ▸ hQ))).2.2.2 b e f e' f' ho h
  refine F.loose b ?_ e.pos f.pos he.1 hN.2.2.1 hf.2 ?_ ?_ only
  · rcases ho with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hP with | slice _ _ _ _ h1 h2 h3 =>
      obtain ⟨c, h2, h4⟩ := h2
      refine .inr ⟨?_, (kid_ne a i).2⟩
      unfold P1823.SignAt
      unfold nodeAt at h2
      split at h2
      · cases h2
      · rename_i p hp
        cases Option.some.inj h2
        rw [hp]; exact h4
    · exact .inl rfl
  · rcases hN.1 with rfl | rfl | ⟨k, φ, rfl, Q, hQ, hu⟩
    · exact .inl rfl
    · exact absurd hN.2.2.1 hf.2.not_gt
    · obtain ⟨e', f', h1, rfl | rfl⟩ := uses_ring hu
      · have := (arc_ok (F.proper _ hQ) h1).2.2
        rcases only Q hQ _ _ h1 with h | h
        · exact absurd hN.2.2.1 h.not_gt
        · exact absurd this h.not_gt
      · exact .inr ⟨Q, hQ, _, _, h1, rfl⟩
  · rcases hN.2.1 with rfl | rfl | ⟨k, φ, rfl, Q, hQ, hu⟩
    · exact absurd hN.2.2.1 he.1.not_gt
    · exact .inl rfl
    · obtain ⟨e', f', h1, rfl | rfl⟩ := uses_ring hu
      · exact .inr ⟨Q, hQ, _, _, h1, rfl⟩
      · have := (arc_ok (F.proper _ hQ) h1).2.2
        rcases only Q hQ _ _ h1 with h | h
        · exact absurd this h.not_gt
        · exact absurd hN.2.2.1 h.not_gt

/-- **A family which fits is part of a finite tiling.** -/
theorem tiling (G : Grown r.1.1) (F : Fits r π) : ∃ ρ, Tiling r π ρ := by
  let T : Finset Part := (all_finite (v := r.1.1) F).toFinset
  have hT : ∀ P, P ∈ T ↔ All r.1.1 π P := fun P => (all_finite F).mem_toFinset
  let ρ : List Part := T.toList.filter fun P => decide (P ∉ π)
  have hρ : ∀ P, P ∈ ρ ↔ All r.1.1 π P ∧ P ∉ π := fun P => by
    rw [List.mem_filter, Finset.mem_toList, hT, decide_eq_true_iff]
  have hU : ∀ P, P ∈ π ++ ρ ↔ All r.1.1 π P := fun P => by
    rw [List.mem_append, hρ]
    exact ⟨fun h => h.elim (all_of G F) And.left, fun h => (em (P ∈ π)).imp id fun h' => ⟨h, h'⟩⟩
  refine ⟨ρ, fun P hP => all_proper G F ((hρ P).1 hP).1, ?_, fun P hP Q hQ k x φ k' x' φ' h h' => ?_, fun a i k τ hb => ?_, fun a i h => ?_, fun b hb φ hφ => ?_, fun P hP b e f ho => ?_⟩
  · refine List.pairwise_append.2 ⟨F.apart, ?_, fun P hP Q hQ => all_apart G F (all_of G F hP) ((hρ Q).1 hQ).1 fun h => ((hρ Q).1 hQ).2 (h ▸ hP)⟩
    have hd : ρ.Nodup := T.nodup_toList.filter _
    exact List.Pairwise.imp_of_mem (fun hP hQ hn => all_apart G F ((hρ _).1 hP).1 ((hρ _).1 hQ).1 hn) hd
  · obtain ⟨P', p1, p2⟩ := all_uses ((hU P).1 hP) h
    obtain ⟨Q', q1, q2⟩ := all_uses ((hU Q).1 hQ) h'
    exact F.marks P' p1 Q' q1 _ _ _ _ _ _ p2 q2
  · obtain ⟨P, h1, h2⟩ := all_births G F hb
    exact ⟨P, (hU P).2 h1, h2⟩
  · have ho : Open π (kid a i) := by
      have jump : ∀ {b}, Stop.jump i ∈ stops π b → Open π (kid b i) := by
        rintro b (h | ⟨j, h, h'⟩ | ⟨_, _, h, -⟩) <;> cases h
        exact h'
      rcases h with ⟨P, hP, e, rfl | ⟨f, rfl⟩ | rfl⟩ | ⟨P, hP, c, h⟩
      · cases (hU _).1 hP with | sweep _ _ _ _ h => exact jump h.2.1
      · cases (hU _).1 hP with | sweep _ _ _ _ h => exact jump h.1
      · cases (hU _).1 hP with | rest _ _ _ h _ => exact jump h
      · exact open_down (all_home ((hU _).1 hP) h) (below_prefix c)
    obtain ⟨P, h1, h2⟩ := all_cut G F ho
    exact ⟨P, (hU P).2 h1, h2⟩
  · obtain ⟨P, h1, h2⟩ := all_ring (v := r.1.1) F (b := b) (by
      rcases hb with rfl | ⟨P, hP, e, f, ho⟩
      · exact .inl rfl
      have hP := (hU _).1 hP
      rcases ho with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hP with | slice _ _ _ _ h1 h2 h3 => exact .inr ⟨a, i, rfl, h1, h2⟩
      · exact .inl rfl) hφ
    exact ⟨P, (hU P).2 h1, h2⟩
  · exact all_loose G F ((hρ P).1 hP).1 ((hρ P).1 hP).2 ho

end CriticalFK.P2149
