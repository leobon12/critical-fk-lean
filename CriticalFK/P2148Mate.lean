import CriticalFK.P2148Under

/-! P2148, part 6 (deterministic): partners of parts. `Mate W r r' V V' P P'`: the stops of P and P' are corresponding places of the two inputs, or the arcs are related by one affine map of the length. The relation is symmetric. A part in W has a partner
(`mate_exists`), a partner is the same part seen in W (`Mate.same`), it exists in r' (`Mate.proper`) and has the same places (`Mate.bulk_eq`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2148
open K13 (Visit)
open P1832 P1855 P2082 P1548
open P598 (BornAt KidMatch SameChild SamePassage SameEnd nodeAt)
open P1996 (span)
open P2067 (Alive ringPath)

/-- The tour of an input with field. -/
abbrev tt (r : Full) : Tour := (r.1.1,r.2)

variable {W : Window} {r r' : Full} {V V' : S12.Address → Visit} {a a' b b' : S12.Address}

theorem arc_eq (h : Good (tt r) V) (b : S12.Address) (φ ψ : ℝ) : arc r b φ ψ = ringPath r.1.1 r.2 V b '' Icc φ ψ := by
  have hT : P1552.Tour r V := ⟨h.tour.tour, h.tour.nodes⟩
  ext y
  constructor
  · rintro ⟨V₁, h1, h2⟩
    obtain rfl : V₁ = V := K13.tour_unique (fun n hn => (h.rim.tour.charts.charts n hn).2.1) h1.1 hT.1
    exact h2
  · exact fun hy => ⟨V, hT, hy⟩

/-! ### Stops and cuts -/

/-- Corresponding stops, at the times s and s'. -/
inductive StopMate (W : Window) (v v' : I01.SurfaceInput) (a a' : S12.Address) : ℝ≥0 → Stop → ℝ≥0 → Stop → Prop
  | start : StopMate W v v' a a' 0 .start 0 .start
  | jump {s s' : ℝ≥0} {i i' : ℕ} {k : Fin 2} : Near W v v' a s a' s' → BornAt v a i k s → BornAt v' a' i' k s' → StopMate W v v' a a' s (.jump i) s' (.jump i')
  | mark {s s' : ℝ≥0} (k : ℕ) : Near W v v' a s a' s' → (∀ i k, ¬ BornAt v a i k s) → (∀ i k, ¬ BornAt v' a' i k s') → StopMate W v v' a a' s (.mark k s) s' (.mark k s')

section Stops
variable {v v' : I01.SurfaceInput} {s s' : ℝ≥0} {e e' : Stop}

theorem StopMate.symm (h : StopMate W v v' a a' s e s' e') : StopMate W v' v a' a s' e' s e := by
  cases h with
  | start => exact .start
  | jump h1 h2 h3 => exact .jump h1.symm h3 h2
  | mark k h1 h2 h3 => exact .mark k h1.symm h3 h2

theorem StopMate.at (h : StopMate W v v' a a' s e s' e') : e.At v a s := by
  cases h with
  | start => exact rfl
  | jump h1 h2 h3 => exact ⟨_, h2⟩
  | mark k h1 h2 h3 => exact ⟨rfl, h1.pos.1, h2⟩

theorem StopMate.same (h : StopMate W v v' a a' s e s' e') : SameStop e e' := by
  cases h with
  | start => exact trivial
  | jump h1 h2 h3 => exact trivial
  | mark k h1 h2 h3 => exact rfl

theorem at_only (h : P2067.TreeFine v) {t : ℝ≥0} (h1 : e.At v a s) (h2 : e.At v a t) : s = t := by
  cases e with
  | start => exact Eq.trans h1 (Eq.symm h2)
  | jump i => obtain ⟨k, h1⟩ := h1; obtain ⟨k', h2⟩ := h2; exact h.once _ _ _ _ _ _ h1 h2
  | mark k τ => exact h1.1.trans h2.1.symm

/-- A stop at a place with a partner. -/
theorem stop_mate (h : e.At v a s) (h0 : s = 0 → s' = 0) (hN : 0 < s → Near W v v' a s a' s') : ∃ e', StopMate W v v' a a' s e s' e' := by
  cases e with
  | start =>
    obtain rfl : s = 0 := h
    rw [h0 rfl]; exact ⟨_, .start⟩
  | jump i =>
    obtain ⟨k, h⟩ := h
    have hN := hN (born_alive h).1
    obtain ⟨i', h', -⟩ := hN.born h
    exact ⟨_, .jump hN h h'⟩
  | mark k τ =>
    obtain ⟨rfl, h1, h2⟩ := h
    have hN := hN h1
    exact ⟨_, .mark k hN h2 fun i k h => by obtain ⟨i', h', -⟩ := hN.symm.born h; exact h2 _ _ h'⟩
end Stops

theorem end_symm {v v' : I01.SurfaceInput} {s s' : ℝ≥0} (h : SameEnd .marks v a s v' a' s') : SameEnd .marks v' a' s' v a s := by
  obtain ⟨p, p', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨p', p, h2, h1, h3.symm, h4.symm, fun k => (h5 (h4.2 k)).symm, fun u => (h6 u).symm, fun k u hu => (h7 k u ((h6 u).2 hu)).symm, fun k => (h8 k).symm, h9.symm,
    fun u k hu => ⟨fun i hi => by obtain ⟨i', g1, g2⟩ := (h10 u k hu).2 i hi; exact ⟨i', g1, SameChild.symm g2⟩, fun i hi => by obtain ⟨i', g1, g2⟩ := (h10 u k hu).1 i hi; exact ⟨i', g1, SameChild.symm g2⟩⟩⟩

/-- Corresponding arcs. -/
structure ArcMate (W : Window) (r r' : Full) (V V' : S12.Address → Visit) (κ d : ℝ) (b : S12.Address) (e f : Cut) (b' : S12.Address) (e' f' : Cut) : Prop where
  ring : Ring W (tt r) (tt r') V V' b b'
  red : b ≠ [0]
  pos : 0 < κ
  first : SameCut e e'
  last : SameCut f f'
  ok : CutsOk e f
  ok' : CutsOk e' f'
  begins : e'.pos = κ * e.pos + d
  ends : f'.pos = κ * f.pos + d
  path : ∀ T ∈ Icc e.pos f.pos, ringPath r'.1.1 r'.2 V' b' (κ * T + d) = ringPath r.1.1 r.2 V b T
  inside : ringPath r.1.1 r.2 V b '' Icc e.pos f.pos ⊆ onSphere W

theorem cut_mem {e : Cut} (h : e.Inner) : e.pos ∈ Icc (0 : ℝ) 1 := by
  cases e with
  | start => exact ⟨le_rfl, zero_le_one⟩
  | stop => exact ⟨zero_le_one, le_rfl⟩
  | mark k φ => exact ⟨h.1.le, h.2.le⟩

theorem sameCut_symm {e e' : Cut} (h : SameCut e e') : SameCut e' e := by
  cases e <;> cases e' <;> first | exact trivial | exact h.elim | exact Eq.symm h

theorem affine_image {κ d : ℝ} (hκ : 0 < κ) (x y : ℝ) : (fun T => κ * T + d) '' Icc x y = Icc (κ * x + d) (κ * y + d) := by
  rw [show (fun T => κ * T + d) = (fun T => T + d) ∘ fun T => κ * T from rfl, image_comp, image_mul_left_Icc' hκ, image_add_const_Icc]

/-- Smaller arcs. -/
theorem ArcMate.image {κ d : ℝ} {e f e' f' : Cut} (h : ArcMate W r r' V V' κ d b e f b' e' f') {x y : ℝ} (hx : e.pos ≤ x) (hy : y ≤ f.pos) :
    ringPath r'.1.1 r'.2 V' b' '' Icc (κ * x + d) (κ * y + d) = ringPath r.1.1 r.2 V b '' Icc x y := by
  rw [← affine_image h.pos, image_image]
  exact image_congr fun T hT => h.path T ⟨hx.trans hT.1, hT.2.trans hy⟩

theorem ArcMate.symm {κ d : ℝ} {e f e' f' : Cut} (L : Link W (tt r) (tt r') V V') (h : ArcMate W r r' V V' κ d b e f b' e' f') : ArcMate W r' r V' V κ⁻¹ (-(κ⁻¹ * d)) b' e' f' b e f := by
  have inv : ∀ T, κ⁻¹ * (κ * T + d) + -(κ⁻¹ * d) = T := fun T => by have := h.pos.ne'; field_simp; ring
  refine ⟨h.ring.symm L, mt h.ring.red.2 h.red, inv_pos.2 h.pos, sameCut_symm h.first, sameCut_symm h.last, h.ok', h.ok, by rw [h.begins, inv], by rw [h.ends, inv], fun T hT => ?_, ?_⟩
  · rw [h.begins, h.ends, ← affine_image h.pos] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    dsimp only
    rw [inv, h.path T hT]
  · rw [h.begins, h.ends, h.image le_rfl le_rfl]; exact h.inside

theorem ArcMate.arcs {κ d : ℝ} {e f e' f' : Cut} (L : Link W (tt r) (tt r') V V') (h : ArcMate W r r' V V' κ d b e f b' e' f') : SameArc r r' b b' e f e' f' := by
  refine ⟨h.first, h.last, fun u w h0 h1 h2 => ?_⟩
  have hl := h.ok.2.2
  rw [arc_eq L.one.good, arc_eq L.two.good]
  have e1 : ∀ u, e'.pos + u * (f'.pos - e'.pos) = κ * (e.pos + u * (f.pos - e.pos)) + d := fun u => by rw [h.begins, h.ends]; ring
  rw [e1, e1]
  exact (h.image (by nlinarith) (by nlinarith)).symm

/-- Arcs with partners. -/
def slope (W : Window) (r r' : Full) (V V' : S12.Address → Visit) (b b' : S12.Address) : ℝ :=
  if h : Ring W (tt r) (tt r') V V' b b' ∧ b ≠ [0] ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ ≤ 1 → ringPath r.1.1 r.2 V b '' Icc φ ψ ⊆ onSphere W →
      ∃ d, (∀ T ∈ Icc φ ψ, κ * T + d ∈ Icc (0 : ℝ) 1 ∧ ringPath r'.1.1 r'.2 V' b' (κ * T + d) = ringPath r.1.1 r.2 V b T) ∧ (φ = 0 ↔ κ * φ + d = 0) ∧ (ψ = 1 ↔ κ * ψ + d = 1) then h.2.2.choose else 1

def placeOf (r : Full) (V : S12.Address → Visit) (b : S12.Address) (y : Sph) : ℝ := if h : ∃ T ∈ Ioo (0 : ℝ) 1, ringPath r.1.1 r.2 V b T = y then h.choose else 0

/-- **The countable set of affine maps.** -/
def maps (W : Window) (r r' : Full) (V V' : S12.Address → Visit) : Set (ℝ × ℝ) := (fun σ => (1,σ)) '' P2068.shifts r.1.1 r'.1.1 ∪
  range fun i : S12.Address × S12.Address × ℚ => (slope W r r' V V' i.1 i.2.1, placeOf r' V' i.2.1 (ringPath r.1.1 r.2 V i.1 i.2.2) - slope W r r' V V' i.1 i.2.1 * i.2.2)

theorem maps_countable : (maps W r r' V V').Countable := ((P2068.shifts_countable _ _).image _).union (countable_range _)

theorem slope_pos : 0 < slope W r r' V V' b b' := by
  unfold slope; split_ifs with h
  · exact h.2.2.choose_spec.1
  · exact one_pos

theorem maps_ne : ∀ c ∈ maps W r r' V V', c.1 ≠ 0 := by
  rintro c (⟨σ, -, rfl⟩ | ⟨i, rfl⟩)
  · exact one_ne_zero
  · exact slope_pos.ne'

/-- **The partner of an arc.** -/
theorem arc_mate (L : Link W (tt r) (tt r') V V') (hp : (V b).positive = true) (h0 : b ≠ [0]) {e f : Cut} (ho : CutsOk e f) (hin : ringPath r.1.1 r.2 V b '' Icc e.pos f.pos ⊆ onSphere W) :
    ∃ b' κ d e' f', (κ,d) ∈ maps W r r' V V' ∧ ArcMate W r r' V V' κ d b e f b' e' f' := by
  have hl := ho.2.2
  obtain ⟨b', hR⟩ := ring_partner L hp ⟨_, ring_mem L.one.good hp e.pos, hin (mem_image_of_mem _ (left_mem_Icc.2 hl.le))⟩
  have hm : Ring W (tt r) (tt r') V V' b b' ∧ b ≠ [0] ∧ _ := ⟨hR, h0, hR.maps L h0⟩
  have hκ := (slope_pos : 0 < slope W r r' V V' b b')
  obtain ⟨d, h1, h2, h3⟩ : ∃ d, (∀ T ∈ Icc e.pos f.pos, slope W r r' V V' b b' * T + d ∈ Icc (0 : ℝ) 1 ∧ ringPath r'.1.1 r'.2 V' b' (slope W r r' V V' b b' * T + d) = ringPath r.1.1 r.2 V b T) ∧
      (e.pos = 0 ↔ slope W r r' V V' b b' * e.pos + d = 0) ∧ (f.pos = 1 ↔ slope W r r' V V' b b' * f.pos + d = 1) := by
    have e1 : slope W r r' V V' b b' = hm.2.2.choose := by unfold slope; exact dite_eq_left hm
    rw [e1]
    exact hm.2.2.choose_spec.2 _ _ (cut_mem ho.1).1 hl (cut_mem ho.2.1).2 hin
  set κ := slope W r r' V V' b b' with hκ'
  -- the shift is read at one rational place
  have hd : (κ,d) ∈ maps W r r' V V' := by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn hl
    refine .inr ⟨(b,b',q), ?_⟩
    dsimp only
    rw [← hκ']
    have g := h1 q ⟨q1.le, q2.le⟩
    have m : κ * (q : ℝ) + d ∈ Ioo (0 : ℝ) 1 := ⟨(h1 _ (left_mem_Icc.2 hl.le)).1.1.trans_lt (by linarith [mul_lt_mul_of_pos_left q1 hκ]), lt_of_lt_of_le (by linarith [mul_lt_mul_of_pos_left q2 hκ]) (h1 _ (right_mem_Icc.2 hl.le)).1.2⟩
    have hx : ∃ T ∈ Ioo (0 : ℝ) 1, ringPath r'.1.1 r'.2 V' b' T = ringPath r.1.1 r.2 V b q := ⟨_, m, g.2⟩
    have : placeOf r' V' b' (ringPath r.1.1 r.2 V b q) = κ * q + d := by
      unfold placeOf
      rw [dite_eq_left hx]
      exact ring_once L.two.good hR.pos' _ hx.choose_spec.1 _ (Ioo_subset_Icc_self m) (hx.choose_spec.2.trans g.2.symm)
    rw [this, add_sub_cancel_left]
  have le := h1 _ (left_mem_Icc.2 hl.le)
  have re := h1 _ (right_mem_Icc.2 hl.le)
  have lt : κ * e.pos + d < κ * f.pos + d := by linarith [mul_lt_mul_of_pos_left hl hκ]
  obtain ⟨e', k1, k2, k3⟩ : ∃ e' : Cut, SameCut e e' ∧ e'.Inner ∧ e'.pos = κ * e.pos + d := by
    cases e with
    | start => exact ⟨.start, trivial, trivial, (h2.1 rfl).symm⟩
    | stop => exact absurd hl (not_lt.2 (cut_mem ho.2.1).2)
    | mark k φ => exact ⟨.mark k (κ * φ + d), rfl, ⟨le.1.1.lt_of_ne fun k => ho.1.1.ne' (h2.2 k.symm), lt.trans_le re.1.2⟩, rfl⟩
  obtain ⟨f', l1, l2, l3⟩ : ∃ f' : Cut, SameCut f f' ∧ f'.Inner ∧ f'.pos = κ * f.pos + d := by
    cases f with
    | start => exact absurd hl (not_lt.2 (cut_mem ho.1).1)
    | stop => exact ⟨.stop, trivial, trivial, (h3.1 rfl).symm⟩
    | mark k φ => exact ⟨.mark k (κ * φ + d), rfl, ⟨le.1.1.trans_lt lt, re.1.2.lt_of_ne fun k => ho.2.1.2.ne (h3.2 k)⟩, rfl⟩
  exact ⟨b', κ, d, e', f', hd, hR, h0, hκ, k1, l1, ho, ⟨k2, l2, by rw [k3, l3]; exact lt⟩, k3, l3, fun T hT => (h1 T hT).2, hin⟩

/-! ### Partners of parts -/

inductive Mate (W : Window) (r r' : Full) (V V' : S12.Address → Visit) : Part → Part → Prop
  | sweep {a a' : S12.Address} {e f e' f' : Stop} {s ℓ s' : ℝ≥0} : 0 < ℓ → StopMate W r.1.1 r'.1.1 a a' s e s' e' → StopMate W r.1.1 r'.1.1 a a' (s + ℓ) f (s' + ℓ) f' →
      SamePassage .marks (points W) r.1.1 a s (s + ℓ) r'.1.1 a' s' → Alive r.1.1 a (s + ℓ) → span r.1.1 a s (s + ℓ) ⊆ onSphere W → Mate W r r' V V' (.sweep a e f) (.sweep a' e' f')
  | rest {a a' : S12.Address} {e e' : Stop} {s s' : ℝ≥0} : StopMate W r.1.1 r'.1.1 a a' s e s' e' → SameEnd .marks r.1.1 a s r'.1.1 a' s' → Alive r.1.1 a s → P598.rest .marks r.1.1 a s ⊆ onSphere W →
      Mate W r r' V V' (.rest a e) (.rest a' e')
  | bridge {a a' : S12.Address} {i i' : ℕ} {k : Fin 2} {τ τ' : ℝ≥0} : Near W r.1.1 r'.1.1 a τ a' τ' → BornAt r.1.1 a i k τ → BornAt r'.1.1 a' i' k τ' → KidMatch .marks (points W) r.1.1 (P598.kid a i) r'.1.1 (P598.kid a' i') →
      (V (P598.kid a i)).positive = false → (V' (P598.kid a' i')).positive = false → Mate W r r' V V' (.bridge a i) (.bridge a' i')
  | slice {a a' : S12.Address} {i i' : ℕ} {e f e' f' : Cut} (κ d : ℝ) : ArcMate W r r' V V' κ d (P598.kid a i) e f (P598.kid a' i') e' f' → Mate W r r' V V' (.slice a i e f) (.slice a' i' e' f')
  | central {e f e' f' : Cut} (κ d : ℝ) : ArcMate W r r' V V' κ d [] e f [] e' f' → Mate W r r' V V' (.central e f) (.central e' f')

theorem end_alive {v v' : I01.SurfaceInput} {s s' : ℝ≥0} (h : SameEnd .marks v a s v' a' s') (ha : Alive v a s) : Alive v' a' s' := by
  obtain ⟨p, p', h1, h2, -, -, -, h6, -⟩ := h
  obtain ⟨q, q1, q2⟩ := ha
  cases Option.some.inj (h1.symm.trans q1)
  have := (h6 0).1 (by rwa [add_zero])
  rw [add_zero] at this; exact ⟨p', h2, this⟩

theorem end_rest {v v' : I01.SurfaceInput} {s s' : ℝ≥0} (h : SameEnd .marks v a s v' a' s') : P598.rest .marks v a s = P598.rest .marks v' a' s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := h; exact h

theorem passage_span {v v' : I01.SurfaceInput} {s ℓ s' : ℝ≥0} (h : SamePassage .marks (points W) v a s (s + ℓ) v' a' s') (hin : span v a s (s + ℓ) ⊆ onSphere W) : span v' a' s' (s' + ℓ) = span v a s (s + ℓ) := by
  have := (match_of_passage h).span_eq (m := 0) le_rfl (by rw [add_zero]; exact hin)
  rwa [add_zero, add_zero] at this

theorem Mate.symm (L : Link W (tt r) (tt r') V V') {P P' : Part} (h : Mate W r r' V V' P P') : Mate W r' r V' V P' P := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 => exact .sweep h0 h1.symm h2.symm (passage_symm h3 h4) (match_of_passage h3).alive (by rw [passage_span h3 h5]; exact h5)
  | rest h1 h2 h3 h4 => exact .rest h1.symm (end_symm h2) (end_alive h2 h3) (by rw [← end_rest h2]; exact h4)
  | bridge h1 h2 h3 h4 h5 h6 => exact .bridge h1.symm h3 h2 (KidMatch.symm h4) h6 h5
  | slice κ d h => exact .slice _ _ (h.symm L)
  | central κ d h => exact .central _ _ (h.symm L)

theorem sweep_bulk (h : P2067.TreeFine r.1.1) {e f : Stop} {s t : ℝ≥0} (h1 : e.At r.1.1 a s) (h2 : f.At r.1.1 a t) : bulk r.1.1 (.sweep a e f) = span r.1.1 a s t := by
  ext z
  constructor
  · rintro ⟨s₁, t₁, g1, g2, g3⟩; rw [at_only h h1 g1, at_only h h2 g2]; exact g3
  · exact fun hz => ⟨s, t, h1, h2, hz⟩

theorem rest_bulk (h : P2067.TreeFine r.1.1) {e : Stop} {s : ℝ≥0} (h1 : e.At r.1.1 a s) : bulk r.1.1 (.rest a e) = P598.rest .marks r.1.1 a s := by
  ext z
  constructor
  · rintro ⟨s₁, g1, g3⟩; rw [at_only h h1 g1]; exact g3
  · exact fun hz => ⟨s, h1, hz⟩

theorem bridge_body (h : P2067.TreeFine r.1.1) {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h1 : BornAt r.1.1 a i k τ) : body r (.bridge a i) = turn r.1.1 a τ := by
  ext z
  constructor
  · rintro ⟨k', τ', g1, g3⟩; rw [h.once _ _ _ _ _ _ h1 g1]; exact g3
  · exact fun hz => ⟨k, τ, h1, hz⟩

/-- **Partners have the same places.** -/
theorem Mate.bulk_eq (L : Link W (tt r) (tt r') V V') {P P' : Part} (h : Mate W r r' V V' P P') : bulk r'.1.1 P' = bulk r.1.1 P := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 => rw [sweep_bulk L.one.tree h1.at h2.at, sweep_bulk L.two.tree h1.symm.at h2.symm.at, passage_span h3 h5]
  | rest h1 h2 h3 h4 => rw [rest_bulk L.one.tree h1.at, rest_bulk L.two.tree h1.symm.at, end_rest h2]
  | bridge => rfl
  | slice => rfl
  | central => rfl

theorem Mate.bulk_in (L : Link W (tt r) (tt r') V V') {P P' : Part} (h : Mate W r r' V V' P P') : bulk r.1.1 P ⊆ onSphere W := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 => rw [sweep_bulk L.one.tree h1.at h2.at]; exact h5
  | rest h1 h2 h3 h4 => rw [rest_bulk L.one.tree h1.at]; exact h4
  | bridge => exact empty_subset _
  | slice => exact empty_subset _
  | central => exact empty_subset _

theorem kid_positive (h : Good (tt r) V) (b : S12.Address) : ∃ c, nodeAt r.1.1 b = some c ∧ c.2.1 = (V b).positive := ⟨_, h.ready.at_nd b, (h.ready.signs b).1⟩

/-- **A partner is a part of the other input.** -/
theorem Mate.proper (L : Link W (tt r) (tt r') V V') {P P' : Part} (h : Mate W r r' V V' P P') : Proper r'.1.1 P' := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 =>
    obtain ⟨p, p1, p2⟩ := (match_of_passage h3).alive
    exact ⟨_, _, p, p1, h1.symm.at, h2.symm.at, lt_add_of_pos_right _ h0, p2⟩
  | rest h1 h2 h3 h4 =>
    obtain ⟨p, p1, p2⟩ := end_alive h2 h3
    obtain ⟨q, q1, -, q2⟩ := L.two.tree.live _
    cases Option.some.inj (p1.symm.trans q1)
    exact ⟨_, p, p1, h1.symm.at, p2, q2⟩
  | bridge h1 h2 h3 h4 h5 h6 =>
    obtain ⟨c, c1, c2⟩ := kid_positive L.two.good _
    exact ⟨_, _, c, h3, c1, c2.trans h6⟩
  | slice κ d h =>
    obtain ⟨c, c1, c2⟩ := kid_positive L.two.good _
    obtain ⟨k, τ, hb⟩ := P2082.birth L.two.good _ _
    exact ⟨⟨k, τ, c, hb, c1, c2.trans h.ring.pos'⟩, h.ok'⟩
  | central κ d h => exact h.ok'

/-- **A partner is the same part, seen in W.** -/
theorem Mate.same (L : Link W (tt r) (tt r') V V') {P P' : Part} (h : Mate W r r' V V' P P') : SamePart (points W) r r' P P' := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 =>
    refine ⟨h1.same, h2.same, _, _, _, h1.at, h2.at, lt_add_of_pos_right _ h0, h1.symm.at, ?_, h3⟩
    rw [add_tsub_cancel_left]; exact h2.symm.at
  | rest h1 h2 h3 h4 => exact ⟨h1.same, _, _, h1.at, h1.symm.at, h2⟩
  | bridge h1 h2 h3 h4 h5 h6 => exact ⟨⟨_, _, _, h2, h3, h4⟩, by rw [bridge_body L.one.tree h2, bridge_body L.two.tree h3]; exact h1.turn_eq L⟩
  | @slice a a' i i' e f e' f' κ d h =>
    refine ⟨fun k => ?_, ?_, h.ring.core, h.arcs L⟩
    · have hb : base (tt r) (V (P598.kid a i)) ∈ onSphere W := by
        have z := ring_zero L.one.good h.ring.pos
        rcases k with rfl | rfl
        · rw [← z.1]; exact h.inside (mem_image_of_mem _ (left_mem_Icc.2 h.ok.2.2.le))
        · rw [← z.2]; exact h.inside (mem_image_of_mem _ (right_mem_Icc.2 h.ok.2.2.le))
      obtain ⟨k, τ, a₁, i₁, τ', e1, h1, h2, -, h3⟩ := h.ring.birth L hb
      obtain ⟨rfl, rfl⟩ := kid_two e1
      exact ⟨k, τ, τ', h1, h2, h3⟩
    · rw [L.one.good.signs, L.two.good.signs, h.ring.pos, h.ring.pos', h.ring.up]
  | central κ d h => exact h.arcs L

/-- A mark of a part, its partner, and the map. -/
inductive Corr (W : Window) (r r' : Full) (V V' : S12.Address → Visit) : ℕ × S12.Address → ℝ → ℕ × S12.Address → ℝ → Prop
  | clock {a a' : S12.Address} {τ τ' : ℝ≥0} : Near W r.1.1 r'.1.1 a τ a' τ' → Corr W r r' V V' (0,a) τ (0,a') τ'
  | ring {b b' : S12.Address} {φ φ' : ℝ} : Ring W (tt r) (tt r') V V' b b' → φ ∈ Ioo (0 : ℝ) 1 → φ' ∈ Ioo (0 : ℝ) 1 → ringPath r'.1.1 r'.2 V' b' φ' = ringPath r.1.1 r.2 V b φ → Corr W r r' V V' (1,b) φ (1,b') φ'

theorem Corr.symm (L : Link W (tt r) (tt r') V V') {x x' : ℕ × S12.Address} {φ φ' : ℝ} (h : Corr W r r' V V' x φ x' φ') : Corr W r' r V' V x' φ' x φ := by
  cases h with
  | clock h => exact .clock h.symm
  | ring h h1 h2 h3 => exact .ring (h.symm L) h2 h1 h3.symm

theorem Corr.only (L : Link W (tt r) (tt r') V V') {x x' y' : ℕ × S12.Address} {φ φ' ψ' : ℝ} (h : Corr W r r' V V' x φ x' φ') (h' : Corr W r r' V V' x φ y' ψ') : x' = y' ∧ φ' = ψ' := by
  cases h with
  | @clock a a' τ τ' h =>
    generalize hz : (τ : ℝ) = z at h'
    cases h' with
    | clock h' =>
      obtain rfl := NNReal.coe_injective hz
      obtain ⟨rfl, rfl⟩ := h.only L.two.uniq h'
      exact ⟨rfl, rfl⟩
  | ring h h1 h2 h3 =>
    cases h' with
    | ring h' g1 g2 g3 =>
      obtain rfl := h.only L h'
      exact ⟨rfl, ring_once L.two.good h.pos' _ h2 _ (Ioo_subset_Icc_self g2) (h3.trans g3.symm)⟩

theorem Corr.iff (L : Link W (tt r) (tt r') V V') {x x' y y' : ℕ × S12.Address} {φ φ' ψ ψ' : ℝ} (h : Corr W r r' V V' x φ x' φ') (h' : Corr W r r' V V' y ψ y' ψ') : (x = y ∧ φ = ψ) ↔ x' = y' ∧ φ' = ψ' := by
  constructor
  · rintro ⟨rfl, rfl⟩; exact h.only L h'
  · rintro ⟨rfl, rfl⟩; exact (h.symm L).only L.symm (h'.symm L)

theorem stop_mark {v v' : I01.SurfaceInput} {s s' : ℝ≥0} {e e' : Stop} (h : StopMate W v v' a a' s e s' e') {k : ℕ} {τ' : ℝ≥0} (he : e' = .mark k τ') : ∃ τ, e = .mark k τ ∧ Near W v v' a τ a' τ' := by
  cases h with
  | start => cases he
  | jump => cases he
  | mark k h1 h2 h3 => cases he; exact ⟨_, rfl, h1⟩

theorem arc_mark {κ d : ℝ} {e f e' f' : Cut} (h : ArcMate W r r' V V' κ d b e f b' e' f') {k : ℕ} {φ' : ℝ} (he : e' = .mark k φ' ∨ f' = .mark k φ') :
    ∃ φ, (e = .mark k φ ∨ f = .mark k φ) ∧ φ' = κ * φ + d ∧ Corr W r r' V V' (1,b) φ (1,b') φ' := by
  rcases he with rfl | rfl
  · have h1 := h.first
    have h2 := h.ok.1
    have h3 := h.begins
    have h4 := h.path _ (left_mem_Icc.2 h.ok.2.2.le)
    cases e with
    | start => exact h1.elim
    | stop => exact h1.elim
    | mark k₁ φ =>
      obtain rfl : k₁ = k := h1
      exact ⟨φ, .inl rfl, h3, .ring h.ring h2 h.ok'.1 (by rw [show φ' = _ from h3]; exact h4)⟩
  · have h1 := h.last
    have h2 := h.ok.2.1
    have h3 := h.ends
    have h4 := h.path _ (right_mem_Icc.2 h.ok.2.2.le)
    cases f with
    | start => exact h1.elim
    | stop => exact h1.elim
    | mark k₁ φ =>
      obtain rfl : k₁ = k := h1
      exact ⟨φ, .inr rfl, h3, .ring h.ring h2 h.ok'.2.1 (by rw [show φ' = _ from h3]; exact h4)⟩

/-- **Marks of a partner.** -/
theorem Mate.uses {P P' : Part} (h : Mate W r r' V V' P P') {k : ℕ} {x' : ℕ × S12.Address} {φ' : ℝ} (hu : P'.Uses k x' φ') : ∃ x φ, P.Uses k x φ ∧ Corr W r r' V V' x φ x' φ' := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 =>
    obtain ⟨τ', he | he, rfl, rfl⟩ := hu
    · obtain ⟨τ, g1, g2⟩ := stop_mark h1 he; exact ⟨_, _, ⟨τ, .inl g1, rfl, rfl⟩, .clock g2⟩
    · obtain ⟨τ, g1, g2⟩ := stop_mark h2 he; exact ⟨_, _, ⟨τ, .inr g1, rfl, rfl⟩, .clock g2⟩
  | rest h1 h2 h3 h4 =>
    obtain ⟨τ', he, rfl, rfl⟩ := hu
    obtain ⟨τ, g1, g2⟩ := stop_mark h1 he; exact ⟨_, _, ⟨τ, g1, rfl, rfl⟩, .clock g2⟩
  | bridge => exact hu.elim
  | slice κ d h =>
    obtain ⟨he, rfl⟩ := hu
    obtain ⟨φ, g1, -, g3⟩ := arc_mark h he; exact ⟨_, φ, ⟨g1, rfl⟩, g3⟩
  | central κ d h =>
    obtain ⟨he, rfl⟩ := hu
    obtain ⟨φ, g1, -, g3⟩ := arc_mark h he; exact ⟨_, φ, ⟨g1, rfl⟩, g3⟩

end CriticalFK.P2148
