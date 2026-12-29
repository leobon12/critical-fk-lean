import CriticalFK.P2149

/-! P2146, part 2 (deterministic): the tiling with prescribed cuts. `Net v A M`: the callers in the finite set A get a clock of their own, and M is a finite set of marks (number, axis, position). `All v A M`: passages between neighbouring
stops, rests, jumps and arcs between neighbouring cuts. This is the construction of P2149, where A and M were read from a given family. `cover`: every division of these parts into two lists is a tiling, up to the clause `loose`. -/
set_option autoImplicit false
noncomputable section
open Set Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2146
open P1548
open P598 (BornAt nodeAt kid below' lifeOf perimOf)
open P2067 (Alive TreeFine)
open P2148 (kid_two prefix_kid prefix_up kid_long born_alive at_only)
open P2149 (Next around around' Grown tm tm_at kid_ne below_prefix Sign arc_same arc_ends inner_range works_tm)

/-- Marks: number, axis, position. -/
abbrev Marks := Set (ℕ × (ℕ × S12.Address) × ℝ)

def stops (A : Set S12.Address) (M : Marks) (a : S12.Address) : Set Stop :=
  {e | e = .start ∨ (∃ i, e = .jump i ∧ kid a i ∈ A) ∨ ∃ (k : ℕ) (τ : ℝ≥0), e = .mark k τ ∧ (k,(0,a),(τ : ℝ)) ∈ M}

def cuts (M : Marks) (b : S12.Address) : Set Cut := {e | e = .start ∨ e = .stop ∨ ∃ k φ, e = .mark k φ ∧ (k,(1,b),φ) ∈ M}

structure Net (v : I01.SurfaceInput) (A : Set S12.Address) (M : Marks) : Prop where
  finA : A.Finite
  finM : M.Finite
  nil : [] ∈ A
  red : [0] ∈ A
  up : ∀ a i, kid a i ∈ A → a ∈ A
  down : ∀ a i b, b ∈ A → kid a i <+: b → kid a i ∈ A
  clock : ∀ k a (τ : ℝ≥0), (k,(0,a),(τ : ℝ)) ∈ M → 0 < τ ∧ (∀ i l, ¬ BornAt v a i l τ) ∧ Alive v a τ
  ring : ∀ k b φ, (k,(1,b),φ) ∈ M → 0 < φ ∧ φ < 1
  num : ∀ k x φ k' x' φ', (k,x,φ) ∈ M → (k',x',φ') ∈ M → (k = k' ↔ x = x' ∧ φ = φ')

/-- **The parts of the tiling.** -/
inductive All (v : I01.SurfaceInput) (A : Set S12.Address) (M : Marks) : Part → Prop
  | sweep (a : S12.Address) (e f : Stop) : a ∈ A → Next (tm v a) (stops A M a) e f → All v A M (.sweep a e f)
  | rest (a : S12.Address) (e : Stop) : a ∈ A → e ∈ stops A M a → (∀ g ∈ stops A M a, tm v a g ≤ tm v a e) → All v A M (.rest a e)
  | bridge (a : S12.Address) (i : ℕ) : kid a i ∈ A → Sign v (kid a i) false → All v A M (.bridge a i)
  | slice (a : S12.Address) (i : ℕ) (e f : Cut) : kid a i ∈ A → Sign v (kid a i) true → Next Cut.pos (cuts M (kid a i)) e f → All v A M (.slice a i e f)
  | central (e f : Cut) : Next Cut.pos (cuts M []) e f → All v A M (.central e f)

variable {v : I01.SurfaceInput} {r : Full} {A : Set S12.Address} {M : Marks} {a b d : S12.Address} {i : ℕ} {P Q : Part}

/-! ### Stops and cuts -/

theorem stops_finite (N : Net v A M) (a : S12.Address) : (stops A M a).Finite := by
  have h1 : {i | kid a i ∈ A}.Finite := N.finA.preimage fun i _ j _ h => (kid_two h).2
  refine (((finite_singleton Stop.start).union (h1.image Stop.jump)).union (N.finM.image fun q => Stop.mark q.1 q.2.2.toNNReal)).subset ?_
  rintro e (rfl | ⟨i, rfl, h⟩ | ⟨k, τ, rfl, h⟩)
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨i, h, rfl⟩)
  · exact .inr ⟨_, h, by simp⟩

theorem cuts_finite (N : Net v A M) (b : S12.Address) : (cuts M b).Finite := by
  refine (((finite_singleton Cut.start).union (finite_singleton Cut.stop)).union (N.finM.image fun q => Cut.mark q.1 q.2.2)).subset ?_
  rintro e (rfl | rfl | ⟨k, φ, rfl, h⟩)
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr ⟨_, h, rfl⟩

/-- Every stop has a time in the life of the caller. -/
theorem stop_at (G : Grown v) (N : Net v A M) {e : Stop} (he : e ∈ stops A M a) : e.At v a (tm v a e) ∧ Alive v a (tm v a e) := by
  suffices h : ∃ t, e.At v a t ∧ Alive v a t by
    obtain ⟨t, h1, h2⟩ := h; rw [tm_at G h1]; exact ⟨h1, h2⟩
  rcases he with rfl | ⟨i, rfl, -⟩ | ⟨k, τ, rfl, h⟩
  · obtain ⟨p, h1, h2, -⟩ := G.fine.live a
    exact ⟨0, rfl, p, h1, by exact_mod_cast h2⟩
  · obtain ⟨k, τ, h⟩ := G.born a i
    exact ⟨τ, ⟨k, h⟩, (born_alive h).2⟩
  · obtain ⟨h1, h2, h3⟩ := N.clock _ _ _ h
    exact ⟨τ, ⟨rfl, h1, h2⟩, h3⟩

theorem stop_inj (G : Grown v) (N : Net v A M) {g g' : Stop} (hg : g ∈ stops A M a) (hg' : g' ∈ stops A M a) (h : tm v a g = tm v a g') : g = g' := by
  have i := (stop_at G N hg).1
  have i' := (stop_at G N hg').1
  rw [← h] at i'
  generalize tm v a g = t at i i'
  rcases hg with rfl | ⟨j, rfl, -⟩ | ⟨k, φ, rfl, p⟩ <;> rcases hg' with rfl | ⟨j', rfl, -⟩ | ⟨k', φ', rfl, p'⟩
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
    rw [(N.num _ _ _ _ _ _ p p').2 ⟨rfl, rfl⟩]

theorem cut_inner (N : Net v A M) {g : Cut} (hg : g ∈ cuts M b) : g.Inner := by
  rcases hg with rfl | rfl | ⟨k, φ, rfl, h⟩
  · trivial
  · trivial
  · exact N.ring _ _ _ h

theorem cut_inj (N : Net v A M) {g g' : Cut} (hg : g ∈ cuts M b) (hg' : g' ∈ cuts M b) (h : g.pos = g'.pos) : g = g' := by
  have i := cut_inner N hg
  have i' := cut_inner N hg'
  rcases hg with rfl | rfl | ⟨k, φ, rfl, p⟩ <;> rcases hg' with rfl | rfl | ⟨k', φ', rfl, p'⟩ <;> simp only [Cut.pos, Cut.Inner] at h i i'
  · rfl
  · norm_num at h
  · linarith [i'.1]
  · norm_num at h
  · rfl
  · linarith [i'.2]
  · linarith [i.1]
  · linarith [i.2]
  · subst h
    rw [(N.num _ _ _ _ _ _ p p').2 ⟨rfl, rfl⟩]

/-! ### The tiling is finite and proper -/

theorem all_finite (N : Net v A M) : {P | All v A M P}.Finite := by
  have hS := stops_finite N
  have hC := cuts_finite N
  have hK : {q : S12.Address × ℕ | kid q.1 q.2 ∈ A}.Finite := N.finA.preimage fun q _ q' _ h => Prod.ext (kid_two h).1 (kid_two h).2
  refine ((((N.finA.biUnion fun a _ => ((hS a).prod (hS a)).image fun q => Part.sweep a q.1 q.2).union (N.finA.biUnion fun a _ => (hS a).image fun e => Part.rest a e)).union
    (hK.image fun q => Part.bridge q.1 q.2)).union ((hK.biUnion fun q _ => ((hC (kid q.1 q.2)).prod (hC (kid q.1 q.2))).image fun c => Part.slice q.1 q.2 c.1 c.2).union
      (((hC []).prod (hC [])).image fun c => Part.central c.1 c.2))).subset ?_
  rintro P (⟨a, e, f, h1, h2⟩ | ⟨a, e, h1, h2, -⟩ | ⟨a, i, h1, -⟩ | ⟨a, i, e, f, h1, -, h2⟩ | ⟨e, f, h2⟩)
  · exact .inl (.inl (.inl (mem_biUnion h1 ⟨(e,f), ⟨h2.1, h2.2.1⟩, rfl⟩)))
  · exact .inl (.inl (.inr (mem_biUnion h1 ⟨e, h2, rfl⟩)))
  · exact .inl (.inr ⟨(a,i), h1, rfl⟩)
  · exact .inr (.inl (mem_biUnion (x := (a,i)) h1 ⟨(e,f), ⟨h2.1, h2.2.1⟩, rfl⟩))
  · exact .inr (.inr ⟨(e,f), ⟨h2.1, h2.2.1⟩, rfl⟩)

theorem next_ok (N : Net v A M) {e f : Cut} (h : Next Cut.pos (cuts M b) e f) : CutsOk e f := ⟨cut_inner N h.1, cut_inner N h.2.1, h.2.2.1⟩

theorem all_proper (G : Grown v) (N : Net v A M) (h : All v A M P) : Proper v P := by
  cases h with
  | sweep a e f h1 h2 =>
    obtain ⟨g1, -⟩ := stop_at G N h2.1
    obtain ⟨g2, p, g3, g4⟩ := stop_at G N h2.2.1
    exact ⟨_, _, p, g3, g1, g2, h2.2.2.1, g4⟩
  | rest a e h1 h2 h3 =>
    obtain ⟨g2, p, g3, g4⟩ := stop_at G N h2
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
    exact ⟨⟨k, τ, c, hb, h2, h4⟩, next_ok N h3⟩
  | central e f h => exact next_ok N h

/-- Only marks of M are used. -/
theorem all_uses (h : All v A M P) {k : ℕ} {x : ℕ × S12.Address} {φ : ℝ} (hu : P.Uses k x φ) : (k,x,φ) ∈ M := by
  have clock : ∀ (a : S12.Address) (e : Stop) (τ : ℝ≥0), e ∈ stops A M a → e = .mark k τ → (k,(0,a),(τ : ℝ)) ∈ M := by
    rintro a e τ (rfl | ⟨i, rfl, -⟩ | ⟨k', τ', rfl, h⟩) h' <;> cases h'
    exact h
  have ring : ∀ (b : S12.Address) (e : Cut) (φ : ℝ), e ∈ cuts M b → e = .mark k φ → (k,(1,b),φ) ∈ M := by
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

theorem all_home (N : Net v A M) (h : All v A M P) (hh : P.home = some a) : a ∈ A := by
  cases h with
  | sweep a e f h1 h2 => cases Option.some.inj hh; exact h1
  | rest a e h1 h2 h3 => cases Option.some.inj hh; exact h1
  | bridge a i h1 h2 => cases Option.some.inj hh; exact N.up _ _ h1
  | slice a i e f h1 h2 h3 => cases Option.some.inj hh; exact N.up _ _ h1
  | central => cases hh

theorem all_arc (h : All v A M P) {e f : Cut} (ho : ArcOf P b e f) : Next Cut.pos (cuts M b) e f := by
  rcases ho with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h <;> assumption

/-- No stop lies inside of a part. -/
theorem still (G : Grown v) (h : All v A M P) {τ : ℝ≥0} (hw : WorksAt v P a τ) {g : Stop} (hg : g ∈ stops A M a) : tm v a g ≠ τ := by
  rintro rfl
  rcases works_tm G hw with ⟨e, f, rfl, h1, h2⟩ | ⟨e, rfl, h1⟩
  · cases h with | sweep _ _ _ _ h3 => exact (h3.2.2.2 g hg).elim h1.not_ge h2.not_ge
  · cases h with | rest _ _ _ _ h3 => exact h1.not_ge (h3 g hg)

theorem all_clash (G : Grown v) (N : Net v A M) (hP : All v A M P) (hQ : All v A M Q) (hn : P ≠ Q) (a : S12.Address) (τ : ℝ≥0) (hw : WorksAt v P a τ) : ¬ Happens v Q a τ := by
  have child : ∀ i k, BornAt v a i k τ → kid a i ∉ A := fun i k hb h =>
    still G hP hw (g := .jump i) (.inr (.inl ⟨i, rfl, h⟩)) (tm_at G ⟨k, hb⟩)
  rintro (hq | ⟨i, k, hb, h⟩ | ⟨i, k, b, c, hb, h1, rfl⟩)
  · rcases works_tm G hw with ⟨e, f, rfl, h1, h2⟩ | ⟨e, rfl, h1⟩ <;> rcases works_tm G hq with ⟨e', f', rfl, k1, k2⟩ | ⟨e', rfl, k1⟩
    · cases hP with | sweep _ _ _ _ h3 =>
      cases hQ with | sweep _ _ _ _ k3 =>
      rcases h3.apart k3 with h | h | ⟨h, h'⟩
      · exact (h2.trans_le h).not_gt k1
      · exact (k2.trans_le h).not_gt h1
      · exact hn (by rw [stop_inj G N h3.1 k3.1 h, stop_inj G N h3.2.1 k3.2.1 h'])
    · cases hP with | sweep _ _ _ _ h3 =>
      cases hQ with | rest _ _ _ _ k3 => exact ((k3 _ h3.2.1).trans_lt k1).not_gt h2
    · cases hP with | rest _ _ _ _ h3 =>
      cases hQ with | sweep _ _ _ _ k3 => exact ((h3 _ k3.2.1).trans_lt h1).not_gt k2
    · cases hP with | rest _ _ _ h0 h3 =>
      cases hQ with | rest _ _ _ k0 k3 => exact hn (by rw [stop_inj G N h0 k0 (le_antisymm (k3 _ h0) (h3 _ k0))])
  · refine child i k hb ?_
    rcases h with rfl | ⟨e, f, rfl⟩ <;> cases hQ <;> assumption
  · exact child i k hb (N.down _ _ _ (all_home N hQ h1) (below_prefix c))

theorem all_apart (G : Grown v) (N : Net v A M) (hP : All v A M P) (hQ : All v A M Q) (hn : P ≠ Q) : Apart v P Q := by
  refine ⟨all_clash G N hP hQ hn, all_clash G N hQ hP hn.symm, fun a i h1 h2 => hn (h1.trans h2.symm), fun b e f e' f' h1 h2 => ?_⟩
  have h3 := all_arc hP h1
  have k3 := all_arc hQ h2
  rcases h3.apart k3 with h | h | ⟨h, h'⟩
  · exact .inl h
  · exact .inr h
  · obtain rfl := cut_inj N h3.1 k3.1 h
    obtain rfl := cut_inj N h3.2.1 k3.2.1 h'
    exact absurd (arc_same h1 h2) hn

/-! ### Everything is covered -/

theorem all_ring (N : Net v A M) (h : b = [] ∨ ∃ a i, b = kid a i ∧ b ∈ A ∧ Sign v b true) {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) : ∃ P, All v A M P ∧ ∃ e f, ArcOf P b e f ∧ e.pos ≤ φ ∧ φ ≤ f.pos := by
  obtain ⟨e, f, h1, h2, h3⟩ : ∃ e f, Next Cut.pos (cuts M b) e f ∧ e.pos ≤ φ ∧ φ ≤ f.pos := by
    rcases hφ.2.lt_or_eq with h | rfl
    · obtain ⟨e, f, h1, h2, h3⟩ := around (p := Cut.pos) (cuts_finite N b) (x := φ) ⟨.start, .inl rfl, hφ.1⟩ ⟨.stop, .inr (.inl rfl), h⟩
      exact ⟨e, f, h1, h2, h3.le⟩
    · obtain ⟨e, f, h1, h2, h3⟩ := around' (p := Cut.pos) (cuts_finite N b) (x := 1) ⟨.start, .inl rfl, zero_lt_one⟩ ⟨.stop, .inr (.inl rfl), le_rfl⟩
      exact ⟨e, f, h1, h2.le, h3⟩
  rcases h with rfl | ⟨a, i, rfl, h4, h5⟩
  · exact ⟨_, .central e f h1, e, f, .inr ⟨rfl, rfl⟩, h2, h3⟩
  · exact ⟨_, .slice a i e f h4 h5 h1, e, f, .inl ⟨a, i, rfl, rfl⟩, h2, h3⟩

/-- Every child with a clock is cut off. -/
theorem all_cut (G : Grown v) (N : Net v A M) (h : kid a i ∈ A) : ∃ P, All v A M P ∧ (P = .bridge a i ∨ ∃ e f, P = .slice a i e f) := by
  obtain ⟨c, h1, -⟩ := G.fine.live (kid a i)
  cases hs : c.2.1 with
  | false => exact ⟨_, .bridge a i h ⟨c, h1, hs⟩, .inl rfl⟩
  | true =>
    obtain ⟨P, h2, e, f, ⟨a', i', rfl, h3⟩ | ⟨-, h3⟩, -⟩ := all_ring N (b := kid a i) (.inr ⟨a, i, rfl, h, c, h1, hs⟩) (left_mem_Icc.2 zero_le_one)
    · obtain ⟨rfl, rfl⟩ := kid_two h3
      exact ⟨_, h2, .inr ⟨e, f, rfl⟩⟩
    · exact absurd h3 (kid_ne a i).1

/-- A birth of a caller in A is a stop, or a part works then. -/
theorem all_busy (G : Grown v) (N : Net v A M) (ha : a ∈ A) {k : Fin 2} {τ : ℝ≥0} (hb : BornAt v a i k τ) : kid a i ∈ A ∨ ∃ P, All v A M P ∧ WorksAt v P a τ := by
  have hS := stops_finite N a
  have h0 : ∃ e ∈ stops A M a, tm v a e ≤ τ := ⟨.start, .inl rfl, by rw [tm_at G (e := .start) (t := 0) rfl]; exact zero_le⟩
  have hit : ∀ e ∈ stops A M a, tm v a e = τ → kid a i ∈ A := fun e he h => by
    have h1 := (stop_at G N he).1
    rw [h] at h1
    rcases he with rfl | ⟨j, rfl, hj⟩ | ⟨k', τ', rfl, -⟩
    · exact absurd h1 (born_alive hb).1.ne'
    · obtain ⟨k', h1⟩ := h1
      rwa [G.fine.apart _ _ _ _ _ _ hb h1]
    · exact absurd (h1.1 ▸ hb) (h1.2.2 _ _)
  by_cases h1 : ∃ f ∈ stops A M a, τ < tm v a f
  · obtain ⟨e, f, h2, h3, h4⟩ := around hS h0 h1
    rcases h3.lt_or_eq with h3 | h3
    · exact .inr ⟨_, .sweep a e f ha h2, rfl, _, _, (stop_at G N h2.1).1, (stop_at G N h2.2.1).1, h3, h4⟩
    · exact .inl (hit e h2.1 h3)
  · push Not at h1
    obtain ⟨e, h2, h3⟩ := exists_max_image (stops A M a) (tm v a) hS ⟨.start, .inl rfl⟩
    rcases (h1 e h2).lt_or_eq with h4 | h4
    · exact .inr ⟨_, .rest a e ha h2 h3, rfl, _, (stop_at G N h2).1, h4⟩
    · exact .inl (hit e h2 h4)

/-- A caller without a clock lies behind a child without a clock of a caller with a clock. -/
theorem first_shut (N : Net v A M) (a : S12.Address) : a ∈ A ∨ ∃ a₀ i c, a₀ ∈ A ∧ kid a₀ i ∉ A ∧ a = below' (kid a₀ i) c := by
  induction a using P964.name_induction with
  | h0 => exact .inl N.nil
  | h1 => exact .inl N.red
  | h2 a j ih =>
    rw [← P1860.kid_child]
    by_cases h : kid a j ∈ A
    · exact .inl h
    refine .inr ?_
    rcases ih with ha | ⟨a₀, i, c, h1, h2, rfl⟩
    · exact ⟨a, j, [], ha, h, by unfold below'; rw [ite_eq_right (kid_ne a j).1, List.append_nil]; rfl⟩
    · refine ⟨a₀, i, c ++ [j], h1, h2, ?_⟩
      have e : ∀ c, below' (kid a₀ i) c = kid a₀ i ++ c := fun c => by unfold below'; rw [ite_eq_right (kid_ne a₀ i).1]
      rw [e, e, ← List.append_assoc]
      show below' _ [j] = _
      unfold below'; rw [ite_eq_right (by simp [(kid_ne a₀ i).1])]

theorem all_births (G : Grown v) (N : Net v A M) {k : Fin 2} {τ : ℝ≥0} (hb : BornAt v a i k τ) : ∃ P, All v A M P ∧ CoversBirth v P a τ := by
  rcases first_shut N a with ha | ⟨a₀, j, c, h1, h2, h3⟩
  · rcases all_busy G N ha hb with h | ⟨P, h1, h2⟩
    · obtain ⟨P, h1, h2⟩ := all_cut G N h
      exact ⟨P, h1, .inl (.inr (.inl ⟨i, k, hb, h2⟩))⟩
    · exact ⟨P, h1, .inl (.inl h2)⟩
  · obtain ⟨k', σ, hσ⟩ := G.born a₀ j
    obtain ⟨P, h4, h5⟩ := (all_busy G N h1 hσ).resolve_left h2
    exact ⟨P, h4, .inr ⟨a₀, j, k', σ, c, hσ, h5, h3⟩⟩

/-- The ring of an arc of the tiling. -/
theorem arc_ring (h : All v A M P) {e f : Cut} (ho : ArcOf P b e f) : b = [] ∨ ∃ a i, b = kid a i ∧ b ∈ A ∧ Sign v b true := by
  rcases ho with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases h with | slice _ _ _ _ h1 h2 h3 => exact .inr ⟨a, i, rfl, h1, h2⟩
  · exact .inl rfl

/-- **The parts, divided into two lists.** -/
theorem divide (G : Grown r.1.1) (N : Net r.1.1 A M) (p : Part → Prop) : ∃ π ρ : List Part, (∀ P, P ∈ π ↔ All r.1.1 A M P ∧ p P) ∧ (∀ P, P ∈ ρ ↔ All r.1.1 A M P ∧ ¬ p P) ∧
    (π ++ ρ).Pairwise (Apart r.1.1) ∧
    ((∀ P ∈ ρ, ∀ b e f, ArcOf P b e f → ∃ y ∈ arc r b e.pos f.pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q) → Tiling r π ρ) := by
  let T : Finset Part := (all_finite N).toFinset
  have hT : ∀ P, P ∈ T ↔ All r.1.1 A M P := fun P => (all_finite N).mem_toFinset
  let π : List Part := T.toList.filter fun P => decide (p P)
  let ρ : List Part := T.toList.filter fun P => decide (¬ p P)
  have hπ : ∀ P, P ∈ π ↔ All r.1.1 A M P ∧ p P := fun P => by rw [List.mem_filter, Finset.mem_toList, hT, decide_eq_true_iff]
  have hρ : ∀ P, P ∈ ρ ↔ All r.1.1 A M P ∧ ¬ p P := fun P => by rw [List.mem_filter, Finset.mem_toList, hT, decide_eq_true_iff]
  have hU : ∀ P, P ∈ π ++ ρ ↔ All r.1.1 A M P := fun P => by
    rw [List.mem_append, hπ, hρ, ← and_or_left]; simp only [em, and_true]
  have hd : ∀ q : Part → Bool, (T.toList.filter q).Nodup := fun q => T.nodup_toList.filter _
  have hA : (π ++ ρ).Pairwise (Apart r.1.1) := by
    refine List.pairwise_append.2 ⟨List.Pairwise.imp_of_mem (fun hP hQ hn => all_apart G N ((hπ _).1 hP).1 ((hπ _).1 hQ).1 hn) (hd _),
      List.Pairwise.imp_of_mem (fun hP hQ hn => all_apart G N ((hρ _).1 hP).1 ((hρ _).1 hQ).1 hn) (hd _), fun P hP Q hQ => ?_⟩
    exact all_apart G N ((hπ P).1 hP).1 ((hρ Q).1 hQ).1 fun h => ((hρ Q).1 hQ).2 (h ▸ ((hπ P).1 hP).2)
  refine ⟨π, ρ, hπ, hρ, hA, fun hl => ⟨fun P hP => all_proper G N ((hρ P).1 hP).1, hA, fun P hP Q hQ k x φ k' x' φ' h h' => ?_, fun a i k τ hb => ?_, fun a i h => ?_, fun b hb φ hφ => ?_, hl⟩⟩
  · exact N.num _ _ _ _ _ _ (all_uses ((hU P).1 hP) h) (all_uses ((hU Q).1 hQ) h')
  · obtain ⟨P, h1, h2⟩ := all_births G N hb
    exact ⟨P, (hU P).2 h1, h2⟩
  · have ho : kid a i ∈ A := by
      have jump : ∀ {b}, Stop.jump i ∈ stops A M b → kid b i ∈ A := by
        rintro b (h | ⟨j, h, h'⟩ | ⟨_, _, h, -⟩) <;> cases h
        exact h'
      rcases h with ⟨P, hP, e, rfl | ⟨f, rfl⟩ | rfl⟩ | ⟨P, hP, c, h⟩
      · cases (hU _).1 hP with | sweep _ _ _ _ h => exact jump h.2.1
      · cases (hU _).1 hP with | sweep _ _ _ _ h => exact jump h.1
      · cases (hU _).1 hP with | rest _ _ _ h _ => exact jump h
      · exact N.down _ _ _ (all_home N ((hU _).1 hP) h) (below_prefix c)
    obtain ⟨P, h1, h2⟩ := all_cut G N ho
    exact ⟨P, (hU P).2 h1, h2⟩
  · obtain ⟨P, h1, h2⟩ := all_ring N (b := b) (by
      rcases hb with rfl | ⟨P, hP, e, f, ho⟩
      · exact .inl rfl
      exact arc_ring ((hU _).1 hP) ho) hφ
    exact ⟨P, (hU P).2 h1, h2⟩

end CriticalFK.P2146
