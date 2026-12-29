import CriticalFK.P2148Fits
import CriticalFK.P2147Solid

/-! P2152, part 1 (deterministic, one tour): a finite family of parts which covers an open set B of the sphere. Jumps and arcs are closed and have no inner points (`thin`), so every open set in B meets a passage or a remaining cell of the family (`solid_in`);
an open set in a cell of the tree is met by a part which works when the cell, or a cell above it, is cut off, or which belongs to a caller behind it (`work_of`). Near a place of a route in B one part of the family works just before (`before`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2152
open K13 (Visit)
open P1832 P1855 P2082 P1548 P2148
open P598 (BornAt nodeAt)
open P1996 (span)
open P2067 (Alive ringPath)
open P2147 (IsBulk)

theorem below_max {F : Set ℝ≥0} (hF : F.Finite) {s τ : ℝ≥0} (h : s < τ) : ∃ s₁, s ≤ s₁ ∧ s₁ < τ ∧ ∀ x ∈ F, x < τ → x ≤ s₁ := by
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (insert s (F ∩ Iio τ)) id ((hF.inter_of_left _).insert s) ⟨s, mem_insert _ _⟩
  refine ⟨m, hmax s (mem_insert _ _), ?_, fun x hx hl => hmax x (mem_insert_of_mem _ ⟨hx, hl⟩)⟩
  rcases hm with rfl | hm
  exacts [h, hm.2]

theorem births_finite {v : I01.SurfaceInput} (F : P2067.TreeFine v) (a : S12.Address) {I : Set ℕ} (hI : I.Finite) : {σ | ∃ i ∈ I, ∃ k, BornAt v a i k σ}.Finite := by
  refine (hI.biUnion (t := fun i => {σ | ∃ k, BornAt v a i k σ}) fun i _ => Set.Subsingleton.finite ?_).subset ?_
  · rintro x ⟨k, hx⟩ y ⟨k', hy⟩; exact F.once a i k k' x y hx hy
  · rintro σ ⟨i, hi, k, h⟩; exact mem_iUnion₂.2 ⟨i, hi, k, h⟩

/-- The times at which a part begins or stops. -/
def ends (v : I01.SurfaceInput) : Part → Set ℝ≥0
  | .sweep a e f => {t | e.At v a t} ∪ {t | f.At v a t}
  | .rest a e => {t | e.At v a t}
  | _ => ∅

theorem ends_finite {v : I01.SurfaceInput} (F : P2067.TreeFine v) (P : Part) : (ends v P).Finite := by
  have key : ∀ (a : S12.Address) (e : Stop), {t | e.At v a t}.Finite := fun a e => Set.Subsingleton.finite fun x hx y hy => at_only F hx hy
  cases P with
  | sweep a e f => exact (key a e).union (key a f)
  | rest a e => exact key a e
  | _ => exact finite_empty

variable {r : Full} {V : S12.Address → Visit} {a b d : S12.Address} {τ : ℝ≥0}

/-- **A jump shows one point.** -/
theorem tip_turn (h : Fine (tt r) V) (h0 : 0 < τ) (ha : Alive r.1.1 a τ) : P2067.tip r.1.1 a τ = turn r.1.1 a τ := by
  have hp : turn r.1.1 a τ = {point (tt r) V a τ} := turn_point h h0 ha
  rw [hp]
  refine Subset.antisymm (fun p hx => ?_) (singleton_subset_iff.2 (mem_iInter₂.2 fun s hs => P1996.trunk_span a s τ (point_trunk h hs ha (le_of_lt hs) le_rfl)))
  refine (P2067.track_only h.good.facts h.good.tour h0 ha p).1 fun s t h1 h2 _ => mem_iInter₂.2 fun ε hε => ?_
  obtain ⟨s₁, q1, q2, q3⟩ := below_max (births_finite h.tree a (h.tree.big a (ε / 2) (half_pos hε))) h1
  refine closure_mono (biUnion_mono ?_ fun _ _ => subset_rfl) (mem_iInter₂.1 hx s₁ q2)
  rintro i ⟨k, σ, g1, g2, g3⟩
  obtain ⟨p, c, f1, f2, -⟩ := id g1
  refine ⟨k, σ, c, g1, q1.trans_lt g2, g3.trans h2, f2, ?_⟩
  by_contra hn
  exact absurd (q3 σ ⟨i, ⟨c, f2, by linarith [not_lt.1 hn, show (0 : ℝ) < ε from hε]⟩, k, g1⟩ g3) (not_le.2 g2)

/-- **Jumps and arcs are thin.** -/
theorem thin (h : Fine (tt r) V) {P : Part} (hP : Proper r.1.1 P) (hb : ¬ IsBulk P) : IsClosed (body r P) ∧ interior (body r P) = ∅ := by
  have ring : ∀ {b : S12.Address} (φ ψ : ℝ), (V b).positive = true → IsClosed (arc r b φ ψ) ∧ interior (arc r b φ ψ) = ∅ := fun {b} φ ψ hp => by
    rw [arc_eq h.good]
    refine ⟨(isCompact_Icc.image (ring_cont h.good hp)).isClosed, subset_empty_iff.1 ?_⟩
    have hc : IsClosed (K13.core r.1.1 b) := by rw [show K13.core r.1.1 b = _ from h.good.core b]; exact isClosed_closure
    rw [← interior_frontier hc]
    refine interior_mono ?_
    rw [show frontier (K13.core r.1.1 b) = _ from loop_frontier h.good hp]
    rintro _ ⟨T, -, rfl⟩
    exact ring_mem h.good hp T
  cases P with
  | sweep _ _ _ => exact absurd trivial hb
  | rest _ _ => exact absurd trivial hb
  | bridge a i =>
    obtain ⟨k, τ, c, h1, -⟩ := hP
    have hal := born_alive h1
    rw [bridge_body h.tree h1, show turn r.1.1 a τ = _ from turn_point h hal.1 hal.2]
    refine ⟨isClosed_singleton, not_nonempty_iff_eq_empty.1 fun hn => P2104.two_points hn fun z hz z' hz' => hz.trans hz'.symm⟩
  | slice a i e f =>
    obtain ⟨⟨k, τ, c, h1, h2, h3⟩, h4⟩ := hP
    obtain ⟨c', c1, c2⟩ := kid_positive h.good (P598.kid a i)
    cases Option.some.inj (h2.symm.trans c1)
    exact ring _ _ (c2.symm.trans h3)
  | central e f => exact ring _ _ h.good.tour.tour.blue.positive

theorem body_bulk {P : Part} (hb : IsBulk P) : body r P = bulk r.1.1 P := by cases P <;> first | rfl | exact hb.elim

section cover
variable (h : Fine (tt r) V) {π : List Part} (hp : ∀ P ∈ π, Proper r.1.1 P) {B : Set ST1.Sphere} (hB : B ⊆ ⋃ P ∈ π, body r P)
include h hp hB

/-- **Open sets in B meet a passage or a remaining cell.** -/
theorem solid_in {O : Set ST1.Sphere} (o1 : IsOpen O) (o2 : O.Nonempty) (o3 : O ⊆ B) : ∃ P ∈ π, IsBulk P ∧ (O ∩ bulk r.1.1 P).Nonempty := by
  have key : ∀ l : List Part, (∀ P ∈ l, Proper r.1.1 P) → ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ P ∈ l, ¬ IsBulk P → Disjoint O' (body r P) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨O, subset_rfl, o1, o2, by simp⟩
    | cons P l ih =>
      intro hl
      obtain ⟨O', q1, q2, q3, q4⟩ := ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)
      by_cases hb : IsBulk P
      · refine ⟨O', q1, q2, q3, fun Q hQ hn => ?_⟩
        rcases List.mem_cons.1 hQ with rfl | hQ
        exacts [absurd hb hn, q4 Q hQ hn]
      · obtain ⟨t1, t2⟩ := thin h (hl P List.mem_cons_self) hb
        refine ⟨O' \ body r P, sdiff_subset.trans q1, q2.sdiff t1, ?_, fun Q hQ hn => ?_⟩
        · by_contra hn
          have : O' ⊆ interior (body r P) := interior_maximal (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 hn)) q2
          rw [t2] at this
          exact absurd (this q3.some_mem) (notMem_empty _)
        · rcases List.mem_cons.1 hQ with rfl | hQ
          exacts [disjoint_sdiff_left, (q4 Q hQ hn).mono_left sdiff_subset]
  obtain ⟨O', q1, q2, ⟨z, hz⟩, q4⟩ := key π hp
  obtain ⟨P, hP, hz'⟩ := mem_iUnion₂.1 (hB (o3 (q1 hz)))
  by_cases hb : IsBulk P
  · exact ⟨P, hP, hb, z, q1 hz, body_bulk hb ▸ hz'⟩
  · exact absurd hz' (disjoint_left.1 (q4 P hP hb) hz)

/-- **A cell which meets B**: a part works when it or a cell above it is cut off, or a part belongs to a caller behind it. -/
theorem work_of (hb : b ≠ []) (hb0 : b ≠ [0]) {O : Set ST1.Sphere} (o1 : IsOpen O) (o2 : O.Nonempty) (o3 : O ⊆ B) (o4 : O ⊆ cell (tt r) (V b)) :
    ∃ P ∈ π, (∃ d i k σ, WorksAt r.1.1 P d σ ∧ BornAt r.1.1 d i k σ ∧ P598.kid d i <+: b) ∨ ∃ c, P.home = some c ∧ b <+: c := by
  obtain ⟨P, hP, hs, z, z1, z2⟩ := solid_in h hp hB o1 o2 o3
  refine ⟨P, hP, ?_⟩
  -- one child of the caller of P
  have key : ∀ {c : S12.Address} {i : ℕ} {k : Fin 2} {σ : ℝ≥0}, P.home = some c → WorksAt r.1.1 P c σ → BornAt r.1.1 c i k σ → (O ∩ P598.core .marks r.1.1 (P598.kid c i)).Nonempty →
      (∃ d i k σ, WorksAt r.1.1 P d σ ∧ BornAt r.1.1 d i k σ ∧ P598.kid d i <+: b) ∨ ∃ c, P.home = some c ∧ b <+: c := by
    rintro c i k σ hh hw hk ⟨y, y1, y2⟩
    have y3 : y ∈ closure (cell (tt r) (V (P598.kid c i))) := (h.good.core (P598.kid c i)).subset y2
    obtain ⟨y', y4, y5⟩ := mem_closure_iff.1 y3 O o1 y1
    rcases position h.good.nest hb hb0 (P598.kid c i) with g | g | g
    · rcases prefix_kid hb g with rfl | g
      · exact .inl ⟨c, i, k, σ, hw, hk, List.prefix_rfl⟩
      · exact .inr ⟨c, hh, g⟩
    · obtain ⟨j, g⟩ := g
      exact .inl ⟨c, i, k, σ, hw, hk, prefix_up (kid_ne c i).1 g⟩
    · exact absurd (o4 y4) (disjoint_left.1 g y5)
  cases P with
  | sweep c e f =>
    obtain ⟨s, t, h1, h2, hz⟩ := z2
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hz O o1 z1
    obtain ⟨i, ⟨k, σ, g1, g2, g3⟩, y3⟩ := mem_iUnion₂.1 y2
    exact key rfl ⟨rfl, s, t, h1, h2, g2, g3⟩ g1 ⟨y, y1, y3⟩
  | rest c e =>
    obtain ⟨s, h1, hz⟩ := z2
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hz O o1 z1
    obtain ⟨i, ⟨k, σ, g1, g2⟩, y3⟩ := mem_iUnion₂.1 y2
    exact key rfl ⟨rfl, s, h1, g2⟩ g1 ⟨y, y1, y3⟩
  | _ => exact hs.elim

/-- **Just before a place in B a part works**, or the caller lies behind a child which a part cuts off. -/
theorem before {W : Window} (hO : IsOpen B) (hW : B ⊆ onSphere W) (h0 : 0 < τ) (ha : Alive r.1.1 a τ) (hin : point (tt r) V a τ ∈ B) :
    ∃ P ∈ π, (∃ s < τ, ∀ σ, s < σ → σ < τ → WorksAt r.1.1 P a σ) ∨ ∃ d i k σ, WorksAt r.1.1 P d σ ∧ BornAt r.1.1 d i k σ ∧ P598.kid d i <+: a := by
  let X : Window := ⟨pt ⁻¹' B, hO.preimage OnePoint.continuous_coe⟩
  have hX : onSphere X = B := by
    change pt '' (pt ⁻¹' B) = B
    refine image_preimage_eq_of_subset (hW.trans ?_)
    rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩
  obtain ⟨s, u, ℓ, rfl, h1, h2, h3, -, h5, -⟩ := around (W := X) h h0 ha (by rw [hX]; exact hin)
  rw [hX] at h5
  -- children behind which a part of the family lies, and the ends of the parts
  have f1 : {m : ℕ | ∃ P ∈ π, ∃ c, P.home = some c ∧ P598.kid a m <+: c}.Finite := by
    refine ((List.finite_toSet π).biUnion (t := fun P => {m : ℕ | ∃ c, P.home = some c ∧ P598.kid a m <+: c}) fun P _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro m ⟨c, c1, c2⟩ m' ⟨c', c1', c2'⟩
      cases Option.some.inj (c1.symm.trans c1')
      have hl : (P598.kid a m).length = (P598.kid a m').length := by
        by_cases k : a = []
        · subst k; rfl
        · rw [show P598.kid a m = a ++ [m] from kid_of k m, show P598.kid a m' = a ++ [m'] from kid_of k m']; simp
      exact (kid_two ((List.prefix_of_prefix_length_le c2 c2' hl.le).eq_of_length hl)).2
    · rintro m ⟨P, hP, h⟩; exact mem_iUnion₂.2 ⟨P, hP, h⟩
  have f2 : {t | ∃ P ∈ π, t ∈ ends r.1.1 P}.Finite :=
    ((List.finite_toSet π).biUnion (t := fun P => ends r.1.1 P) fun P _ => ends_finite h.tree P).subset (by rintro t ⟨P, hP, h⟩; exact mem_iUnion₂.2 ⟨P, hP, h⟩)
  obtain ⟨s₁, q1, q2, q3⟩ := below_max ((births_finite h.tree a f1).union f2) (lt_add_of_pos_right s h1)
  obtain ⟨m, -, k, -, σ, -, -, p1, p2, p3, -⟩ := two_kids h q2 ha
  have hc : cell (tt r) (V (P598.kid a m)) ⊆ B := by
    refine Subset.trans ?_ (((P1996.kid_span p1 (q1.trans_lt p2) p3)).trans h5)
    exact subset_closure.trans (h.good.core (P598.kid a m)).superset
  obtain ⟨P, hP, hw⟩ := work_of h hp hB (kid_ne a m).1 (kid_ne a m).2 (h.good.nest.opens _) (cell_ne h.good.tour.tour _) hc subset_rfl
  refine ⟨P, hP, ?_⟩
  rcases hw with ⟨d, i, k', σ', w1, w2, w3⟩ | ⟨c, w1, w2⟩
  · rcases prefix_kid (kid_ne d i).1 w3 with e | e
    · obtain ⟨rfl, rfl⟩ := kid_two e
      obtain rfl := h.tree.once _ _ _ _ _ _ w2 p1
      refine .inl ⟨s₁, q2, fun ρ r1 r2 => ?_⟩
      cases P with
      | sweep c e f =>
        obtain ⟨rfl, x, y, x1, x2, x3, x4⟩ := w1
        refine ⟨rfl, x, y, x1, x2, (q3 x (.inr ⟨_, hP, .inl x1⟩) (x3.trans p3)).trans_lt r1, r2.trans_le (not_lt.1 fun k => ?_)⟩
        exact absurd (q3 y (.inr ⟨_, hP, .inr x2⟩) k) (not_le.2 (p2.trans x4))
      | rest c e =>
        obtain ⟨rfl, x, x1, x3⟩ := w1
        exact ⟨rfl, x, x1, (q3 x (.inr ⟨_, hP, x1⟩) (x3.trans p3)).trans_lt r1⟩
      | _ => exact w1.elim
    · exact .inr ⟨d, i, k', σ', w1, w2, e⟩
  · exact absurd (q3 σ (.inl ⟨m, ⟨P, hP, c, w1, w2⟩, k, p1⟩) p3) (not_le.2 p2)

end cover
end CriticalFK.P2152
