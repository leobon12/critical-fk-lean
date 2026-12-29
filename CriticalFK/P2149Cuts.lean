import CriticalFK.P2148Mate
import CriticalFK.P1548Null

/-! P2149, part 1 (deterministic): the clocks and the rings which a finite family π of parts touches, and where they are cut. `Open π a`: the caller a gets a clock of its own. `stops π a`, `cuts π b`: finitely many
places where the clock of a and the ring over b are cut. `Next`: neighbours. `quiet`, `arc_quiet`: no part of π is cut in its inside. -/
set_option autoImplicit false
noncomputable section
open Set Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2149
open P1548
open P598 (BornAt nodeAt kid below' lifeOf perimOf)
open P2067 (Alive TreeFine)
open P2148 (kid_two prefix_kid prefix_up kid_long born_alive at_only)

/-! ### Neighbours in a finite set -/
section Order
variable {α β : Type} [LinearOrder β] (p : α → β) (S : Set α)

/-- e and f are neighbours in S. -/
def Next (e f : α) : Prop := e ∈ S ∧ f ∈ S ∧ p e < p f ∧ ∀ g ∈ S, p g ≤ p e ∨ p f ≤ p g

variable {p S}

theorem around (hS : S.Finite) {x : β} (h0 : ∃ e ∈ S, p e ≤ x) (h1 : ∃ f ∈ S, x < p f) : ∃ e f, Next p S e f ∧ p e ≤ x ∧ x < p f := by
  obtain ⟨e, ⟨e1, e2⟩, e3⟩ := exists_max_image {e | e ∈ S ∧ p e ≤ x} p (hS.subset fun _ h => h.1) h0
  obtain ⟨f, ⟨f1, f2⟩, f3⟩ := exists_min_image {e | e ∈ S ∧ x < p e} p (hS.subset fun _ h => h.1) h1
  exact ⟨e, f, ⟨e1, f1, e2.trans_lt f2, fun g hg => (le_or_gt (p g) x).imp (fun h => e3 g ⟨hg, h⟩) fun h => f3 g ⟨hg, h⟩⟩, e2, f2⟩

theorem around' (hS : S.Finite) {x : β} (h0 : ∃ e ∈ S, p e < x) (h1 : ∃ f ∈ S, x ≤ p f) : ∃ e f, Next p S e f ∧ p e < x ∧ x ≤ p f := by
  obtain ⟨e, ⟨e1, e2⟩, e3⟩ := exists_max_image {e | e ∈ S ∧ p e < x} p (hS.subset fun _ h => h.1) h0
  obtain ⟨f, ⟨f1, f2⟩, f3⟩ := exists_min_image {e | e ∈ S ∧ x ≤ p e} p (hS.subset fun _ h => h.1) h1
  exact ⟨e, f, ⟨e1, f1, e2.trans_le f2, fun g hg => (lt_or_ge (p g) x).imp (fun h => e3 g ⟨hg, h⟩) fun h => f3 g ⟨hg, h⟩⟩, e2, f2⟩

/-- Two pairs of neighbours are equal or apart. -/
theorem Next.apart {e f e' f' : α} (h : Next p S e f) (h' : Next p S e' f') : p f ≤ p e' ∨ p f' ≤ p e ∨ p e = p e' ∧ p f = p f' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := h'
  rcases h4 _ g1 with a | a
  · rcases g4 _ h1 with b | b
    · rcases h4 _ g2 with c | c
      · exact .inr (.inl c)
      · rcases g4 _ h2 with d | d
        · exact absurd (h3.trans_le d) a.not_gt
        · exact .inr (.inr ⟨le_antisymm b a, le_antisymm c d⟩)
    · exact .inr (.inl b)
  · exact .inl a
end Order

/-! ### What is cut -/

/-- Callers which π touches. -/
def seeds (π : List Part) : Set S12.Address := {d | ∃ P ∈ π, P.home = some d ∨ ∃ a i, P.home = some a ∧ d = kid a i ∧
  (P = .bridge a i ∨ (∃ e f, P = .slice a i e f) ∨ (∃ f, P = .sweep a (.jump i) f) ∨ (∃ e, P = .sweep a e (.jump i)) ∨ P = .rest a (.jump i))}

/-- Callers with a clock of their own: the roots, the touched ones and all above them. -/
def Open (π : List Part) (a : S12.Address) : Prop := a = [] ∨ a = [0] ∨ ∃ d ∈ seeds π, a <+: d

def stops (π : List Part) (a : S12.Address) : Set Stop :=
  {e | e = .start ∨ (∃ i, e = .jump i ∧ Open π (kid a i)) ∨ ∃ (k : ℕ) (τ : ℝ≥0), e = .mark k τ ∧ ∃ P ∈ π, P.Uses k (0,a) τ}

def cuts (π : List Part) (b : S12.Address) : Set Cut := {e | e = .start ∨ e = .stop ∨ ∃ k φ, e = .mark k φ ∧ ∃ P ∈ π, P.Uses k (1,b) φ}

/-- What is used of the input: the births of a caller are apart, all callers live, and every child is born. -/
structure Grown (v : I01.SurfaceInput) : Prop where
  fine : TreeFine v
  born : ∀ a i, ∃ k τ, BornAt v a i k τ

/-- The time of a stop. -/
def tm (v : I01.SurfaceInput) (a : S12.Address) (e : Stop) : ℝ≥0 := if h : ∃ t, e.At v a t then h.choose else 0

variable {v : I01.SurfaceInput} {r : Full} {π : List Part} {a b d : S12.Address} {i : ℕ} {P Q : Part}

theorem tm_at (h : Grown v) {e : Stop} {t : ℝ≥0} (he : e.At v a t) : tm v a e = t := by
  have h1 : ∃ t, e.At v a t := ⟨t, he⟩
  unfold tm; rw [dite_eq_left h1]
  exact at_only h.fine h1.choose_spec he

theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] ∧ kid a i ≠ [0] := P1855.kid_ne a i

theorem seed_open (h : d ∈ seeds π) : Open π d := .inr (.inr ⟨d, h, List.prefix_rfl⟩)

/-- If a caller has a clock, then so has every child of a caller above it which leads to it. -/
theorem open_down (h : Open π b) (hb : kid a i <+: b) : Open π (kid a i) := by
  rcases h with rfl | rfl | ⟨d, h1, h2⟩
  · exact absurd (List.prefix_nil.1 hb) (kid_ne a i).1
  · rcases List.prefix_cons_iff.1 hb with h | ⟨t, h, h'⟩
    · exact absurd h (kid_ne a i).1
    · rw [List.prefix_nil.1 h'] at h; exact absurd h (kid_ne a i).2
  · exact .inr (.inr ⟨d, h1, hb.trans h2⟩)

theorem open_up (h : Open π (kid a i)) : Open π a := by
  rcases h with h | h | ⟨d, h1, h2⟩
  · exact absurd h (kid_ne a i).1
  · exact absurd h (kid_ne a i).2
  · by_cases ha : a = []
    · exact .inl ha
    · exact .inr (.inr ⟨d, h1, prefix_up ha h2⟩)

theorem below_prefix (c : S12.Address) : kid a i <+: below' (kid a i) c := ⟨c, by unfold below'; rw [ite_eq_right (kid_ne a i).1]⟩

/-! ### Finitely many -/

theorem open_finite (π : List Part) : {a | Open π a}.Finite := by
  have h0 : (seeds π).Finite := by
    have one : ∀ P : Part, {d | P.home = some d ∨ ∃ a i, P.home = some a ∧ d = kid a i ∧
        (P = .bridge a i ∨ (∃ e f, P = .slice a i e f) ∨ (∃ f, P = .sweep a (.jump i) f) ∨ (∃ e, P = .sweep a e (.jump i)) ∨ P = .rest a (.jump i))}.Finite := fun P => by
      have key : ∀ (a : S12.Address) (N : Set ℕ), N.Finite → ({a} ∪ kid a '' N).Finite := fun a N hN => (finite_singleton a).union (hN.image _)
      have jumps : ∀ e : Stop, {i | e = .jump i}.Finite := fun e => by
        cases e with
        | jump i => exact (finite_singleton i).subset fun j h => by cases h; rfl
        | _ => exact finite_empty.subset fun j h => by cases h
      cases P with
      | sweep a e f =>
        refine (key a _ ((jumps e).union (jumps f))).subset ?_
        rintro d (h | ⟨a', i, -, rfl, h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h⟩) <;> cases h
        · exact .inl rfl
        · exact .inr ⟨i, .inl rfl, rfl⟩
        · exact .inr ⟨i, .inr rfl, rfl⟩
      | rest a e =>
        refine (key a _ (jumps e)).subset ?_
        rintro d (h | ⟨a', i, -, rfl, h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h⟩) <;> cases h
        · exact .inl rfl
        · exact .inr ⟨i, rfl, rfl⟩
      | bridge a j =>
        refine (key a {j} (finite_singleton j)).subset ?_
        rintro d (h | ⟨a', i, -, rfl, h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h⟩) <;> cases h
        · exact .inl rfl
        · exact .inr ⟨j, rfl, rfl⟩
      | slice a j e f =>
        refine (key a {j} (finite_singleton j)).subset ?_
        rintro d (h | ⟨a', i, -, rfl, h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h⟩) <;> cases h
        · exact .inl rfl
        · exact .inr ⟨j, rfl, rfl⟩
      | central e f =>
        refine finite_empty.subset ?_
        rintro d (h | ⟨a', i, h, -⟩) <;> cases h
    refine (Set.Finite.biUnion (List.finite_toSet π) fun P _ => one P).subset ?_
    rintro d ⟨P, hP, h⟩
    exact mem_biUnion hP h
  refine (((finite_singleton ([] : S12.Address)).union (finite_singleton [0])).union (h0.biUnion fun d _ => List.finite_toSet d.inits)).subset ?_
  rintro a (h | h | ⟨d, h1, h2⟩)
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (mem_biUnion h1 ((List.mem_inits _ _).2 h2))

/-- The marks of one axis. -/
theorem marks_finite (F : Fits r π) (x : ℕ × S12.Address) : {q : ℕ × ℝ | ∃ P ∈ π, P.Uses q.1 x q.2}.Finite := by
  refine Set.Finite.of_finite_image (f := Prod.fst) ((tags_finite π).subset ?_) ?_
  · rintro _ ⟨⟨k, φ⟩, ⟨P, hP, h⟩, rfl⟩; exact ⟨P, hP, x, φ, h⟩
  · rintro ⟨k, φ⟩ ⟨P, hP, h⟩ ⟨k', φ'⟩ ⟨Q, hQ, h'⟩ e
    have e : k = k' := e
    exact Prod.ext e ((F.marks P hP Q hQ _ _ _ _ _ _ h h').1 e).2

theorem stops_finite (F : Fits r π) (a : S12.Address) : (stops π a).Finite := by
  have h1 : {i | Open π (kid a i)}.Finite := (open_finite π).preimage fun i _ j _ h => (kid_two h).2
  refine (((finite_singleton Stop.start).union (h1.image Stop.jump)).union ((marks_finite F (0,a)).image fun q => Stop.mark q.1 q.2.toNNReal)).subset ?_
  rintro e (rfl | ⟨i, rfl, h⟩ | ⟨k, τ, rfl, h⟩)
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨i, h, rfl⟩)
  · exact .inr ⟨(k,τ), h, by simp⟩

theorem cuts_finite (F : Fits r π) (b : S12.Address) : (cuts π b).Finite := by
  refine (((finite_singleton Cut.start).union (finite_singleton Cut.stop)).union ((marks_finite F (1,b)).image fun q => Cut.mark q.1 q.2)).subset ?_
  rintro e (rfl | rfl | ⟨k, φ, rfl, h⟩)
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr ⟨(k,φ), h, rfl⟩

/-! ### The inside of a part of π is not cut -/

theorem apart_symm (h : Apart v P Q) : Apart v Q P :=
  ⟨h.2.1, h.1, fun a i h1 h2 => h.2.2.1 a i h2 h1, fun b e f e' f' h1 h2 => (h.2.2.2 b e' f' e f h2 h1).symm⟩

theorem apart_mem (F : Fits r π) (hP : P ∈ π) (hQ : Q ∈ π) (hn : P ≠ Q) : Apart r.1.1 P Q :=
  by
  have : Std.Symm (Apart r.1.1) := ⟨fun _ _ h => apart_symm h⟩
  exact F.apart.forall hP hQ hn

/-- Q works on the caller a just before or just after u, and not at u. -/
def Touch (v : I01.SurfaceInput) (Q : Part) (a : S12.Address) (u : ℝ≥0) : Prop :=
  (∃ s t, s < t ∧ (u = s ∨ u = t) ∧ ∀ x, s < x → x < t → WorksAt v Q a x) ∧ ¬ WorksAt v Q a u

theorem touch_sweep (G : Grown v) {e f g : Stop} {u : ℝ≥0} (h : Proper v (.sweep a e f)) (hg : g.At v a u) (he : e = g ∨ f = g) : Touch v (.sweep a e f) a u ∧ Alive v a u := by
  obtain ⟨s, t, p, h1, h2, h3, h4, h5⟩ := h
  have hu : u = s ∨ u = t := by
    rcases he with rfl | rfl
    · exact .inl (at_only G.fine hg h2)
    · exact .inr (at_only G.fine hg h3)
  refine ⟨⟨⟨s, t, h4, hu, fun x x1 x2 => ⟨rfl, s, t, h2, h3, x1, x2⟩⟩, ?_⟩, p, h1, ?_⟩
  · rintro ⟨-, s', t', k1, k2, k3, k4⟩
    obtain rfl := at_only G.fine h2 k1
    obtain rfl := at_only G.fine h3 k2
    rcases hu with rfl | rfl
    · exact lt_irrefl _ k3
    · exact lt_irrefl _ k4
  · rcases hu with rfl | rfl
    · exact lt_trans (by exact_mod_cast h4) h5
    · exact h5

theorem touch_rest (G : Grown v) {e : Stop} {u : ℝ≥0} (h : Proper v (.rest a e)) (hg : e.At v a u) : Touch v (.rest a e) a u ∧ Alive v a u := by
  obtain ⟨s, p, h1, h2, h3, h4⟩ := h
  obtain rfl := at_only G.fine hg h2
  refine ⟨⟨⟨u, u + 1, lt_add_one u, .inl rfl, fun x x1 _ => ⟨rfl, u, h2, x1⟩⟩, ?_⟩, p, h1, h3⟩
  rintro ⟨-, s', k1, k2⟩
  exact k2.ne (at_only G.fine k1 h2)

/-- A mark on a clock. -/
theorem mark_touch (G : Grown v) {k : ℕ} {τ : ℝ≥0} (hP : Proper v P) (h : P.Uses k (0,a) τ) : (Stop.mark k τ).At v a τ ∧ Touch v P a τ ∧ Alive v a τ := by
  cases P with
  | sweep a' e f =>
    obtain ⟨σ, h1, h2, h3⟩ := h
    obtain rfl : a = a' := (Prod.mk.inj h2).2
    obtain rfl : τ = σ := by exact_mod_cast h3
    have hg : (Stop.mark k τ).At v a τ := by
      obtain ⟨s, t, p, -, k2, k3, -⟩ := hP
      rcases h1 with rfl | rfl
      · exact ⟨rfl, k2.2⟩
      · exact ⟨rfl, k3.2⟩
    exact ⟨hg, touch_sweep G hP hg h1⟩
  | rest a' e =>
    obtain ⟨σ, rfl, h2, h3⟩ := h
    obtain rfl : a = a' := (Prod.mk.inj h2).2
    obtain rfl : τ = σ := by exact_mod_cast h3
    have hg : (Stop.mark k τ).At v a τ := by
      obtain ⟨s, p, -, k2, -⟩ := hP
      exact ⟨rfl, k2.2⟩
    exact ⟨hg, touch_rest G hP hg⟩
  | bridge => exact h.elim
  | slice a' i e f => exact absurd (Prod.mk.inj h.2).1 (by decide)
  | central e f => exact absurd (Prod.mk.inj h.2).1 (by decide)

theorem works_open {u : ℝ≥0} (h : WorksAt v P a u) : ∃ s t, s < u ∧ u < t ∧ ∀ x, s < x → x < t → WorksAt v P a x := by
  cases P with
  | sweep b e f => obtain ⟨rfl, s, t, h1, h2, h3, h4⟩ := h; exact ⟨s, t, h3, h4, fun x x1 x2 => ⟨rfl, s, t, h1, h2, x1, x2⟩⟩
  | rest b e => obtain ⟨rfl, s, h1, h2⟩ := h; exact ⟨s, u + 1, h2, lt_add_one u, fun x x1 _ => ⟨rfl, s, h1, x1⟩⟩
  | bridge => exact h.elim
  | slice => exact h.elim
  | central => exact h.elim

theorem works_home {u : ℝ≥0} (h : WorksAt v P a u) : P.home = some a := by
  cases P with
  | sweep => rw [h.1]; rfl
  | rest => rw [h.1]; rfl
  | bridge => exact h.elim
  | slice => exact h.elim
  | central => exact h.elim

theorem clash (F : Fits r π) (hP : P ∈ π) (hQ : Q ∈ π) {u : ℝ≥0} (hw : WorksAt r.1.1 P a u) (ht : Touch r.1.1 Q a u) : False := by
  obtain ⟨⟨s, t, h1, h2, h3⟩, h4⟩ := ht
  have hn : P ≠ Q := fun e => h4 (e ▸ hw)
  obtain ⟨s', t', k1, k2, k3⟩ := works_open hw
  obtain ⟨x, x1, x2⟩ : ∃ x, max s s' < x ∧ x < min t t' := exists_between (by
    rcases h2 with rfl | rfl
    · exact max_lt (lt_min h1 k2) (lt_min (k1.trans h1) (k1.trans k2))
    · exact max_lt (lt_min h1 (h1.trans k2)) (lt_min k1 (k1.trans k2)))
  exact (apart_mem F hP hQ hn).1 a x (k3 x ((le_max_right _ _).trans_lt x1) (x2.trans_le (min_le_right _ _))) (.inl (h3 x ((le_max_left _ _).trans_lt x1) (x2.trans_le (min_le_left _ _))))

/-- **Nothing happens inside of a part of π**: no stop lies there. -/
theorem quiet (G : Grown r.1.1) (F : Fits r π) (hP : P ∈ π) {u : ℝ≥0} (hw : WorksAt r.1.1 P a u) {g : Stop} (hg : g ∈ stops π a) (hu : g.At r.1.1 a u) : False := by
  rcases hg with rfl | ⟨i, rfl, h⟩ | ⟨k, τ, rfl, Q, hQ, h⟩
  · obtain ⟨s, t, h1, -⟩ := works_open hw
    exact not_lt_zero (hu ▸ h1)
  · obtain ⟨k, hb⟩ := id hu
    rcases h with h | h | ⟨d, ⟨Q, hQ, h1⟩, h2⟩
    · exact (kid_ne a i).1 h
    · exact (kid_ne a i).2 h
    have under : ∀ b, Q.home = some b → kid a i <+: b → False := fun b h3 h4 => by
      have hn : P ≠ Q := by
        rintro rfl
        cases Option.some.inj ((works_home hw).symm.trans h3)
        exact kid_long h4 List.prefix_rfl
      obtain ⟨c, rfl⟩ := h4
      exact (apart_mem F hP hQ hn).1 a u hw (.inr (.inr ⟨i, k, _, c, hb, h3, by unfold below'; rw [ite_eq_right (kid_ne a i).1]⟩))
    rcases h1 with h1 | ⟨a', j, h1, rfl, h3⟩
    · exact under _ h1 h2
    rcases prefix_kid (kid_ne a i).1 h2 with h4 | h4
    · obtain ⟨rfl, rfl⟩ := kid_two h4
      have hap : (Q = .bridge a i ∨ ∃ e f, Q = .slice a i e f) → False := fun k4 => by
        have hn : P ≠ Q := by rintro rfl; rcases k4 with rfl | ⟨_, _, rfl⟩ <;> exact hw
        exact (apart_mem F hP hQ hn).1 a u hw (.inr (.inl ⟨i, k, hb, k4⟩))
      rcases h3 with h3 | h3 | ⟨f, rfl⟩ | ⟨e, rfl⟩ | rfl
      · exact hap (.inl h3)
      · exact hap (.inr h3)
      · exact clash F hP hQ hw (touch_sweep G (F.proper _ hQ) hu (.inl rfl)).1
      · exact clash F hP hQ hw (touch_sweep G (F.proper _ hQ) hu (.inr rfl)).1
      · exact clash F hP hQ hw (touch_rest G (F.proper _ hQ) hu).1
    · exact under _ h1 h4
  · obtain rfl : u = τ := hu.1
    exact clash F hP hQ hw (mark_touch G (F.proper _ hQ) h).2.1

/-! ### Rings -/

theorem uses_ring {k : ℕ} {φ : ℝ} (h : P.Uses k (1,b) φ) : ∃ e f, ArcOf P b e f ∧ (e = .mark k φ ∨ f = .mark k φ) := by
  cases P with
  | sweep => obtain ⟨_, _, h, -⟩ := h; exact absurd (Prod.mk.inj h).1 (by decide)
  | rest => obtain ⟨_, _, h, -⟩ := h; exact absurd (Prod.mk.inj h).1 (by decide)
  | bridge => exact h.elim
  | slice a i e f => exact ⟨e, f, .inl ⟨a, i, rfl, (Prod.mk.inj h.2).2⟩, h.1⟩
  | central e f => exact ⟨e, f, .inr ⟨rfl, (Prod.mk.inj h.2).2⟩, h.1⟩

theorem ring_uses {k : ℕ} {φ : ℝ} {e f : Cut} (h : ArcOf P b e f) (he : e = .mark k φ ∨ f = .mark k φ) : P.Uses k (1,b) φ := by
  rcases h with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨he, rfl⟩

theorem arc_ok {e f : Cut} (hP : Proper v P) (h : ArcOf P b e f) : CutsOk e f := by
  rcases h with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hP.2
  · exact hP

/-- An arc is given by its ring and its ends. -/
theorem arc_same {e f : Cut} (h : ArcOf P b e f) (h' : ArcOf Q b e f) : P = Q := by
  rcases h with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨a', i', rfl, h1⟩ | ⟨rfl, h1⟩
  · obtain ⟨rfl, rfl⟩ := kid_two h1; rfl
  · exact absurd h1 (kid_ne _ _).1
  · exact absurd h1.symm (kid_ne _ _).1
  · rfl

theorem arc_ends {e f e' f' : Cut} (h : ArcOf P b e f) (h' : ArcOf P b e' f') : e = e' ∧ f = f' := by
  rcases h with ⟨a, i, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨a', i', h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> exact ⟨rfl, rfl⟩

theorem cut_inner (F : Fits r π) {g : Cut} (hg : g ∈ cuts π b) : g.Inner := by
  rcases hg with rfl | rfl | ⟨k, φ, rfl, P, hP, h⟩
  · trivial
  · trivial
  · obtain ⟨e, f, h1, h2⟩ := uses_ring h
    obtain ⟨h3, h4, -⟩ := arc_ok (F.proper _ hP) h1
    rcases h2 with rfl | rfl
    · exact h3
    · exact h4

theorem inner_range {g : Cut} (h : g.Inner) : 0 ≤ g.pos ∧ g.pos ≤ 1 := by
  cases g with
  | start => exact ⟨le_rfl, zero_le_one⟩
  | stop => exact ⟨zero_le_one, le_rfl⟩
  | mark k φ => exact ⟨h.1.le, h.2.le⟩

theorem cut_inj (F : Fits r π) {g g' : Cut} (hg : g ∈ cuts π b) (hg' : g' ∈ cuts π b) (h : g.pos = g'.pos) : g = g' := by
  have i := cut_inner F hg
  have i' := cut_inner F hg'
  rcases hg with rfl | rfl | ⟨k, φ, rfl, P, hP, p⟩ <;> rcases hg' with rfl | rfl | ⟨k', φ', rfl, P', hP', p'⟩ <;> simp only [Cut.pos, Cut.Inner] at h i i'
  · rfl
  · norm_num at h
  · linarith [i'.1]
  · norm_num at h
  · rfl
  · linarith [i'.2]
  · linarith [i.1]
  · linarith [i.2]
  · subst h
    rw [(F.marks P hP P' hP' _ _ _ _ _ _ p p').2 ⟨rfl, rfl⟩]

/-- The ends of an arc of π are cuts. -/
theorem arc_mem (hP : P ∈ π) {e f : Cut} (h : ArcOf P b e f) : e ∈ cuts π b ∧ f ∈ cuts π b := by
  constructor
  · cases e with
    | start => exact .inl rfl
    | stop => exact .inr (.inl rfl)
    | mark k φ => exact .inr (.inr ⟨k, φ, rfl, P, hP, ring_uses h (.inl rfl)⟩)
  · cases f with
    | start => exact .inl rfl
    | stop => exact .inr (.inl rfl)
    | mark k φ => exact .inr (.inr ⟨k, φ, rfl, P, hP, ring_uses h (.inr rfl)⟩)

/-- **An arc of π is not cut in its inside.** -/
theorem arc_next (F : Fits r π) (hP : P ∈ π) {e f : Cut} (h : ArcOf P b e f) : Next Cut.pos (cuts π b) e f := by
  obtain ⟨m1, m2⟩ := arc_mem hP h
  obtain ⟨o1, o2, o3⟩ := arc_ok (F.proper _ hP) h
  refine ⟨m1, m2, o3, fun g hg => ?_⟩
  by_contra hn
  push Not at hn
  rcases hg with rfl | rfl | ⟨k, φ, rfl, Q, hQ, hu⟩
  · exact hn.1.not_ge (inner_range o1).1
  · exact hn.2.not_ge (inner_range o2).2
  · obtain ⟨e', f', k1, k2⟩ := uses_ring hu
    have k3 := (arc_ok (F.proper _ hQ) k1).2.2
    have hne : P ≠ Q := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := arc_ends h k1
      rcases k2 with rfl | rfl
      · exact lt_irrefl _ hn.1
      · exact lt_irrefl _ hn.2
    have k4 := (apart_mem F hP hQ hne).2.2.2 b e f e' f' h k1
    rcases k2 with rfl | rfl <;> rcases k4 with k4 | k4 <;> linarith [hn.1, hn.2]

end CriticalFK.P2149
