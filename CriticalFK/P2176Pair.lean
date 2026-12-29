import CriticalFK.P2176Tree

/-! P2176, part 3 (deterministic, two tours): the sides of `P2153.Gap1`. Two passages or remaining cells which correspond have corresponding places (`Work`), corresponding slices have corresponding rings (`ring_of_slice`). A ring which is seen in W is above a caller
exactly if its partner is above the partner of the caller (`above`). With `P2176Tree`: if P and Q have a common point, then Q works on the open side of P for both inputs or for none (`facing_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2176
open K13 (Visit)
open P1832 P1855 P2082 P1548 P2148 P2153
open P598 (BornAt nodeAt KidMatch SamePassage SameEnd)
open P1996 (span)
open P2067 (Alive)

variable {W : Window} {r r' : Full} {V V' : S12.Address → Visit} {a a' c c' h h' : S12.Address} {i i' : ℕ} {P P' Q Q' : Part} {x : Sph} {τ τ' : ℝ≥0}

theorem above (L : Link W (tt r) (tt r') V V') (R : Ring W (tt r) (tt r') V V' h h') (h0 : h ≠ []) (hN : Near W r.1.1 r'.1.1 a τ a' τ') : h <+: a ↔ h' <+: a' :=
  ⟨under_near L hN h0 (mt R.nil.2 h0) R.core, under_near L.symm hN.symm (mt R.nil.2 h0) h0 R.core.symm⟩

/-- P and P' are passages or remaining cells which correspond. -/
structure Work (W : Window) (r r' : Full) (P P' : Part) (a a' : S12.Address) : Prop where
  one : Shape r.1.1 P a
  two : Shape r'.1.1 P' a'
  bulk : bulk r'.1.1 P' = P1548.bulk r.1.1 P
  near : ∃ τ τ', Near W r.1.1 r'.1.1 a τ a' τ'

theorem Work.symm (h : Work W r r' P P' a a') : Work W r' r P' P a' a :=
  ⟨h.two, h.one, h.bulk.symm, by obtain ⟨τ, τ', h⟩ := h.near; exact ⟨τ', τ, h.symm⟩⟩

theorem shape_sweep (h : P2067.TreeFine r.1.1) {e f : Stop} {s t : ℝ≥0} (h1 : e.At r.1.1 a s) (h2 : f.At r.1.1 a t) : Shape r.1.1 (.sweep a e f) a := by
  refine ⟨rfl, Ioo s t, fun σ hσ => ⟨rfl, s, t, h1, h2, hσ.1, hσ.2⟩, ?_⟩
  rw [sweep_bulk h h1 h2]
  unfold P1996.span
  congr 1
  refine iUnion_congr fun i => iUnion_congr_Prop ⟨fun ⟨k, σ, q1, q2, q3⟩ => ⟨k, σ, ⟨q2, q3⟩, q1⟩, fun ⟨k, σ, q2, q1⟩ => ⟨k, σ, q1, q2.1, q2.2⟩⟩ fun _ => rfl

theorem shape_rest (h : P2067.TreeFine r.1.1) {e : Stop} {s : ℝ≥0} (h1 : e.At r.1.1 a s) : Shape r.1.1 (.rest a e) a := by
  refine ⟨rfl, Ioi s, fun σ hσ => ⟨rfl, s, h1, hσ⟩, ?_⟩
  rw [rest_bulk h h1]
  unfold P598.rest
  congr 1
  refine iUnion_congr fun i => iUnion_congr_Prop ⟨fun ⟨k, σ, q1, q2⟩ => ⟨k, σ, q2, q1⟩, fun ⟨k, σ, q2, q1⟩ => ⟨k, σ, q1, q2⟩⟩ fun _ => rfl

theorem work_sweep (L : Link W (tt r) (tt r') V V') {e f e' f' : Stop} (hP : Proper r.1.1 (.sweep a e f)) (hS : SamePart (points W) r r' (.sweep a e f) (.sweep a' e' f')) (hin : bulk r.1.1 (.sweep a e f) ⊆ onSphere W) :
    Work W r r' (.sweep a e f) (.sweep a' e' f') a a' := by
  obtain ⟨-, -, s, t, s', h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨s₁, t₁, p, p1, p2, p3, p4, p5⟩ := hP
  obtain rfl := at_only L.one.tree h1 p2
  obtain rfl := at_only L.one.tree h2 p3
  obtain ⟨ℓ, rfl⟩ := exists_add_of_le h3.le
  rw [add_tsub_cancel_left] at h5
  have hl : 0 < ℓ := pos_of_lt_add_right h3
  have hin : span r.1.1 a s (s + ℓ) ⊆ onSphere W := by rw [← sweep_bulk L.one.tree h1 h2]; exact hin
  refine ⟨shape_sweep L.one.tree h1 h2, shape_sweep L.two.tree h4 h5, ?_, _, _, near_in L (match_of_passage h6) ⟨p, p1, p5⟩ hin hl le_rfl (add_pos_of_nonneg_of_pos zero_le hl)⟩
  rw [sweep_bulk L.two.tree h4 h5, sweep_bulk L.one.tree h1 h2]
  exact passage_span h6 hin

theorem work_rest (L : Link W (tt r) (tt r') V V') {e e' : Stop} (hP : Proper r.1.1 (.rest a e)) (hS : SamePart (points W) r r' (.rest a e) (.rest a' e')) (hin : bulk r.1.1 (.rest a e) ⊆ onSphere W) :
    Work W r r' (.rest a e) (.rest a' e') a a' := by
  obtain ⟨-, s, s', h1, h2, h3⟩ := hS
  obtain ⟨s₁, p, p1, p2, p3, p4⟩ := hP
  obtain rfl := at_only L.one.tree h1 p2
  have hin : P598.rest .marks r.1.1 a s ⊆ onSphere W := by rw [← rest_bulk L.one.tree h1]; exact hin
  obtain ⟨ℓ, hl, ha⟩ := alive_more ⟨p, p1, p3⟩
  refine ⟨shape_rest L.one.tree h1, shape_rest L.two.tree h2, ?_, _, _, near_in L (match_of_end h3 ha) ha (rest_span.trans hin) hl le_rfl (add_pos_of_nonneg_of_pos zero_le hl)⟩
  rw [rest_bulk L.two.tree h2, rest_bulk L.one.tree h1]
  exact (end_rest h3).symm

theorem arc_loop (G : Good (tt r) V) (hp : (V h).positive = true) (φ ψ : ℝ) : arc r h φ ψ ⊆ loop (tt r) (V h) := by
  rw [arc_eq G]; rintro _ ⟨T, -, rfl⟩; exact ring_mem G hp T

theorem slice_pos (G : Good (tt r) V) {e f : Cut} (hP : Proper r.1.1 (.slice a i e f)) : (V (P598.kid a i)).positive = true := by
  obtain ⟨⟨k, τ, c, h1, h2, h3⟩, -⟩ := hP
  obtain ⟨p, p1, p2⟩ := kid_positive G (P598.kid a i)
  cases Option.some.inj (h2.symm.trans p1)
  exact p2.symm.trans h3

/-- Corresponding slices lie on corresponding rings. -/
theorem ring_of_slice (L : Link W (tt r) (tt r') V V') {e f e' f' : Cut} (hP : Proper r.1.1 (.slice a i e f)) (hS : SamePart (points W) r r' (.slice a i e f) (.slice a' i' e' f')) (hin : body r (.slice a i e f) ⊆ onSphere W) :
    Ring W (tt r) (tt r') V V' (P598.kid a i) (P598.kid a' i') := by
  have hp := slice_pos L.one.good hP
  obtain ⟨-, h1, h2, -⟩ := hS
  rw [show (nodeAt r.1.1 (P598.kid a i)).map P598.signOf = _ from L.one.good.signs _, show (nodeAt r'.1.1 (P598.kid a' i')).map P598.signOf = _ from L.two.good.signs _] at h1
  obtain ⟨h3, h4⟩ := Prod.mk.inj (Option.some.inj h1)
  refine ⟨hp, h3.symm.trans hp, iff_of_false (kid_ne a i).1 (kid_ne a' i').1, iff_of_false (kid_ne a i).2 (kid_ne a' i').2, h2, h4, ?_⟩
  have hy : P2067.ringPath r.1.1 r.2 V (P598.kid a i) e.pos ∈ body r (.slice a i e f) := by
    show _ ∈ arc r _ _ _
    rw [arc_eq L.one.good]; exact mem_image_of_mem _ (left_mem_Icc.2 hP.2.2.2.le)
  exact ⟨_, arc_loop L.one.good hp _ _ hy, hin hy⟩

/-- **One roof in r' gives one roof in r.** -/
theorem roof_back (L : Link W (tt r) (tt r') V V') (hP : Work W r r' P P' a a') (hQ : Work W r r' Q Q' c c') (hA : Apart r.1.1 P Q) (h1 : x ∈ bulk r.1.1 P) (h2 : x ∈ bulk r.1.1 Q) (hx : x ∈ onSphere W)
    (e : roof r'.1.1 a' = roof r'.1.1 c') : roof r.1.1 a = roof r.1.1 c := by
  refine roof_iff.2 fun h h0 hm => ?_
  by_contra hn
  obtain ⟨hp, hl⟩ := split L.one.good hP.one hQ.one hA h1 h2 h0 hm hn
  obtain ⟨h', R⟩ := ring_partner L hp ⟨x, hl, hx⟩
  obtain ⟨_, _, N⟩ := hP.near
  obtain ⟨_, _, N'⟩ := hQ.near
  exact hn ((above L R h0 N).trans ((roof_iff.1 e h' (mt R.nil.2 h0) ((mark_iff L.two.good).2 R.pos')).trans (above L R h0 N').symm))

theorem facing_iff {v : I01.SurfaceInput} {k : ℕ} (hQ : Q.home = some c) : Facing v P k Q ↔ Under v P k = roof v c :=
  ⟨fun ⟨d, h1, h2⟩ => by cases Option.some.inj (hQ.symm.trans h1); exact h2, fun h => ⟨c, hQ, h⟩⟩

/-- Passages and remaining cells. -/
theorem facing_work (L : Link W (tt r) (tt r') V V') (hP : Work W r r' P P' a a') (hQ : Work W r r' Q Q' c c') (hA : Apart r.1.1 P Q) (hA' : Apart r'.1.1 P' Q') (h1 : x ∈ bulk r.1.1 P) (h2 : x ∈ bulk r.1.1 Q) (hx : x ∈ onSphere W) :
    roof r.1.1 a = roof r.1.1 c ↔ roof r'.1.1 a' = roof r'.1.1 c' :=
  ⟨roof_back L.symm hP.symm hQ.symm hA' (hP.bulk ▸ h1) (hQ.bulk ▸ h2) hx, roof_back L hP hQ hA h1 h2 hx⟩

/-- Slices. -/
theorem facing_slice (L : Link W (tt r) (tt r') V V') (R : Ring W (tt r) (tt r') V V' (P598.kid a i) (P598.kid a' i')) (hP : P.home = some a) (hP' : P'.home = some a') (hQ : Work W r r' Q Q' c c') (hA : Apart r.1.1 P Q) (hA' : Apart r'.1.1 P' Q')
    (h1 : x ∈ loop (tt r) (V (P598.kid a i))) (h2 : x ∈ bulk r.1.1 Q) (hx : x ∈ onSphere W) :
    (roof r.1.1 a = roof r.1.1 c ↔ roof r'.1.1 a' = roof r'.1.1 c') ∧ (P598.kid a i = roof r.1.1 c ↔ P598.kid a' i' = roof r'.1.1 c') := by
  have h1' : x ∈ loop (tt r') (V' (P598.kid a' i')) := ((R.loops L).subset ⟨h1, hx⟩).1
  obtain ⟨g1, g2⟩ := slice_side L.one.good R.pos hP hQ.one hA h1 h2
  obtain ⟨f1, f2⟩ := slice_side L.two.good R.pos' hP' hQ.two hA' h1' (hQ.bulk ▸ h2)
  obtain ⟨_, _, N⟩ := hQ.near
  have t := above L R (kid_ne a i).1 N
  exact ⟨g1.trans ((not_congr t).trans f1.symm), g2.trans (t.trans f2.symm)⟩

/-- The central ring. -/
theorem facing_central (L : Link W (tt r) (tt r') V V') (hQ : Work W r r' Q Q' c c') (h1 : x ∈ loop (tt r) (V [])) (h2 : x ∈ bulk r.1.1 Q) (hx : x ∈ onSphere W) :
    ([] = roof r.1.1 c ↔ [] = roof r'.1.1 c') ∧ ([0] = roof r.1.1 c ↔ [0] = roof r'.1.1 c') := by
  obtain ⟨d, R⟩ := ring_partner L L.one.good.tour.tour.blue.positive ⟨x, h1, hx⟩
  obtain rfl := R.nil.1 rfl
  have h1' : x ∈ loop (tt r') (V' []) := ((R.loops L).subset ⟨h1, hx⟩).1
  obtain ⟨g1, g2⟩ := central_side L.one.good hQ.one h1 h2
  obtain ⟨f1, f2⟩ := central_side L.two.good hQ.two h1' (hQ.bulk ▸ h2)
  obtain ⟨_, _, N⟩ := hQ.near
  have t : [0] <+: c ↔ [0] <+: c' := ⟨under_near L N (by simp) (by simp) (R.other L), under_near L.symm N.symm (by simp) (by simp) (R.other L).symm⟩
  exact ⟨g1.trans ((not_congr t).trans f1.symm), g2.trans (t.trans f2.symm)⟩

/-- Q is a passage or a remaining cell. -/
def Moves : Part → Prop
  | .sweep _ _ _ | .rest _ _ => True
  | _ => False

/-- **Q works on the open side of P for both inputs or for none**, if P is no jump and Q is a passage or a remaining cell, and the two have a common point. -/
theorem facing_same (L : Link W (tt r) (tt r') V V') (hP : Proper r.1.1 P) (hQ : Proper r.1.1 Q) (hSP : SamePart (points W) r r' P P') (hSQ : SamePart (points W) r r' Q Q') (hinP : body r P ⊆ onSphere W) (hinQ : body r Q ⊆ onSphere W)
    (hA : (P = Q ∧ P' = Q') ∨ (Apart r.1.1 P Q ∧ Apart r'.1.1 P' Q')) (hb : ∀ a i, P ≠ .bridge a i) (hm : Moves Q) (h1 : x ∈ body r P) (h2 : x ∈ body r Q) {k : ℕ} : Facing r.1.1 P k Q ↔ Facing r'.1.1 P' k Q' := by
  have hx := hinP h1
  obtain ⟨c, c', wQ, hbQ⟩ : ∃ c c', Work W r r' Q Q' c c' ∧ body r Q = bulk r.1.1 Q := by
    cases Q with
    | sweep a e f => cases Q' <;> first | exact ⟨_, _, work_sweep L hQ hSQ hinQ, rfl⟩ | exact hSQ.elim
    | rest a e => cases Q' <;> first | exact ⟨_, _, work_rest L hQ hSQ hinQ, rfl⟩ | exact hSQ.elim
    | bridge => exact hm.elim
    | slice => exact hm.elim
    | central => exact hm.elim
  rw [hbQ] at h2
  rw [facing_iff wQ.one.home, facing_iff wQ.two.home]
  have same : ∀ {a a'}, Work W r r' P P' a a' → x ∈ bulk r.1.1 P → (roof r.1.1 a = roof r.1.1 c ↔ roof r'.1.1 a' = roof r'.1.1 c') := fun {a a'} wP hxP => by
    rcases hA with ⟨rfl, rfl⟩ | ⟨hA, hA'⟩
    · have e := Option.some.inj (wP.one.home.symm.trans wQ.one.home)
      have e' := Option.some.inj (wP.two.home.symm.trans wQ.two.home)
      rw [e, e']; exact iff_of_true rfl rfl
    · exact facing_work L wP wQ hA hA' hxP h2 hx
  cases P with
  | sweep a e f => cases P' <;> first | exact same (work_sweep L hP hSP hinP) h1 | exact hSP.elim
  | rest a e => cases P' <;> first | exact same (work_rest L hP hSP hinP) h1 | exact hSP.elim
  | bridge a i => exact absurd rfl (hb a i)
  | slice a i e f =>
    cases P' with
    | slice a' i' e' f' =>
      obtain ⟨hA, hA'⟩ := hA.resolve_left fun k => by obtain ⟨rfl, -⟩ := k; exact hm
      have t := facing_slice L (ring_of_slice L hP hSP hinP) rfl rfl wQ hA hA' (arc_loop L.one.good (slice_pos L.one.good hP) _ _ h1) h2 hx
      unfold Under
      by_cases hk : k = 0
      · simp only [hk, ite_true]; exact t.1
      · simp only [hk, ite_false]; exact t.2
    | _ => exact hSP.elim
  | central e f =>
    cases P' with
    | central e' f' =>
      have t := facing_central L wQ (arc_loop L.one.good L.one.good.tour.tour.blue.positive _ _ h1) h2 hx
      unfold Under
      by_cases hk : k = 0
      · simp only [hk, ite_true]; exact t.1
      · simp only [hk, ite_false]; exact t.2
    | _ => exact hSP.elim

end CriticalFK.P2176
