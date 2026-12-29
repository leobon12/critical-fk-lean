import CriticalFK.P2148Edge
import CriticalFK.P2082Match
import CriticalFK.P2081Side
import CriticalFK.P2067Names
import CriticalFK.P1548Defs

/-! P2148, part 3 (deterministic): the rings of two exploration tours which look alike in W. `Link`: what is used of the two; it is symmetric. `Ring b b'`: the positive addresses b and b' have the same closed cell in W, the same
signs, and a point of the loop lies in W. The partner is unique (`Ring.only`: loops do not touch), and arcs in W correspond by affine maps of the length (`Ring.arcs`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2148
open K13 P1832 P1855 P2082
open P598 (Passages Ends)
open P2067 (ringPath turned)
open P2110 (Once)
open S04 (boundaryCircle CircleLength boundaryLabel)

/-- What is used of one tour. -/
structure Fine (r : Tour) (V : S12.Address → Visit) : Prop where
  good : Good r V
  uniq : P1996.Unique r.1
  tree : P2067.TreeFine r.1

/-- What is used of two tours. -/
structure Link (W : Window) (r r' : Tour) (V V' : S12.Address → Visit) : Prop where
  one : Fine r V
  two : Fine r' V'
  pass : (r.1,r'.1) ∈ Passages .marks (points W)
  pass' : (r'.1,r.1) ∈ Passages .marks (points W)
  ends : (r.1,r'.1) ∈ Ends .marks (points W)
  ends' : (r'.1,r.1) ∈ Ends .marks (points W)
  rings : (r.1,r'.1) ∈ P598.Rings .marks (points W)
  rings' : (r'.1,r.1) ∈ P598.Rings .marks (points W)
  field : restrictField W r.2.1.1.2.1 = restrictField W r'.2.1.1.2.1
  root : P1548.SameRoot W r.2 r'.2

theorem Link.symm {W : Window} {r r' : Tour} {V V' : S12.Address → Visit} (h : Link W r r' V V') : Link W r' r V' V :=
  ⟨h.two, h.one, h.pass', h.pass, h.ends', h.ends, h.rings', h.rings, h.field.symm, fun k => (h.root k.symm).symm⟩

/-! ### One tour -/
section One
variable {r : Tour} {V : S12.Address → Visit}

theorem loop_frontier (h : Good r V) {a : S12.Address} (ha : (V a).positive = true) : frontier (K13.core r.1 a) = loop r (V a) := by
  obtain ⟨X, t, -, g2, g3, g4, -⟩ := wall h ha
  rw [h.core, g3, P2081.frontier_closed g2, g4]

theorem core_inside (h : Good r V) {a : S12.Address} (ha : (V a).positive = true) : interior (K13.core r.1 a) = cell r (V a) := by
  obtain ⟨X, t, -, g2, g3, g4, -⟩ := wall h ha
  rw [h.core, g3, P2081.interior_closed (P209.sides g2 t)]

theorem loop_core (h : Good r V) {a : S12.Address} (ha : (V a).positive = true) : loop r (V a) ⊆ K13.core r.1 a := by
  rw [← loop_frontier h ha, h.core]; exact isClosed_closure.frontier_subset

/-- **Rims do not touch.** -/
theorem touch_one (h : Good r V) {a b : S12.Address} (ha : (V a).positive = true) (hb : (V b).positive = true) {y : Sph} (h1 : y ∈ loop r (V a)) (h2 : y ∈ loop r (V b)) (hn : a = [] ↔ b = []) : a = b := by
  obtain ⟨X, t, g1, -, -, g4, -⟩ := wall h ha
  obtain ⟨Y, u, f1, -, -, f4, -⟩ := wall h hb
  obtain rfl := P2081.touch h.rim.sound.fine.seen g1 f1 (g4 ▸ h1) (f4 ▸ h2)
  exact unique h ha hb (g4.trans f4.symm) hn

theorem ring_zero (h : Good r V) {b : S12.Address} (hb : (V b).positive = true) : ringPath r.1 r.2 V b 0 = base r (V b) ∧ ringPath r.1 r.2 V b 1 = base r (V b) := by
  obtain ⟨s, hs, H⟩ := h.rim.tour.length (visit_met h.tour.tour b)
  have hc := (fresh h hb).2.2
  have e0 : boundaryLabel (rim r.2.1 (V b).caller) (V b).touch 0 = (V b).touch := by
    have := P91.label_cdf hs H hc (left_mem_Icc.2 zero_le_one)
    rw [P91.cdf_zero] at this; rw [this]; simp [S04.circleFrom]
  have e1 : boundaryLabel (rim r.2.1 (V b).caller) (V b).touch 1 = (V b).touch := by
    rw [← P91.label_fract, Int.fract_one, e0]
  unfold P2067.ringPath P1480.turnTo base
  split_ifs <;> simp [e0, e1]

theorem ring_cont (h : Good r V) {b : S12.Address} (hb : (V b).positive = true) : Continuous (ringPath r.1 r.2 V b) := by
  obtain ⟨s, hs, H⟩ := h.rim.tour.length (visit_met h.tour.tour b)
  refine (quantum r.2.1 (V b).caller).continuous_embed.comp ((P91.label_cont hs H (fresh h hb).2.2).comp ?_)
  unfold P1480.turnTo; split_ifs <;> fun_prop

/-- Cells of a caller, in the chart. -/
theorem cell_points (h : Good r V) {b : S12.Address} (hb : (V b).positive = true) : points (caller r.2.1 (V b).caller).node.domain = pt ⁻¹' cell r (V b) := by
  ext w
  have f := P231.fits_slot (h.rim.tour.charts.charts _ (visit_met h.tour.tour b))
  rw [mem_preimage, (P1551.whole h.tour.tour b hb).2.1]
  exact f.mem_iff.symm

/-- **Addresses above.** A cell inside the cell of d lies below d. -/
theorem inside (h : Good r V) {d b : S12.Address} (hd : d ≠ []) (hs : (cell r (V b) ∩ K13.core r.1 d).Nonempty) (ho : ¬ Over b d) : d <+: b ∨ d = [0] ∧ b = [] := by
  rw [h.core] at hs
  have hs : (cell r (V b) ∩ cell r (V d)).Nonempty := by
    obtain ⟨y, y1, y2⟩ := hs
    exact mem_closure_iff.1 y2 _ (h.nest.opens b) y1
  by_cases h1 : d = [0]
  · subst h1
    cases b with
    | nil => exact .inr ⟨rfl, rfl⟩
    | cons k t =>
      cases k with
      | zero => exact .inl ⟨t, rfl⟩
      | succ k =>
        exfalso
        have e : cell r (V ((k + 1) :: t)) ⊆ closure (cell r (V [])) :=
          (cell_below h.nest (a := [k + 1]) (by simp) t).trans (closure_minimal (h.nest.sub [] k) isClosed_closure)
        obtain ⟨y, y1, y2⟩ := hs
        exact disjoint_left.1 (h.nest.roots.closure_left (h.nest.opens _)) (e y1) y2
  · rcases position h.nest hd h1 b with k | k | k
    · exact .inl k
    · exact absurd k ho
    · obtain ⟨y, hy⟩ := hs
      exact absurd hy.2 (disjoint_left.1 k hy.1)

/-- The same for a whole cell. -/
theorem inside_all (h : Good r V) {d b : S12.Address} (hd : d ≠ []) (hs : cell r (V b) ⊆ K13.core r.1 d) : d <+: b ∨ d = [0] ∧ b = [] := by
  have hn := cell_ne h.tour.tour b
  refine inside h hd (hn.mono fun y hy => ⟨hy, hs hy⟩) fun ⟨j, e, hj⟩ => ?_
  obtain ⟨z, hz⟩ := cell_ne h.tour.tour (kid b (j + 1))
  rw [h.core] at hs
  have h1 : closure (cell r (V b)) ⊆ closure (cell r (V (kid b j))) :=
    closure_minimal (hs.trans (closure_minimal (hj ▸ cell_below h.nest (kid_ne b j).1 e) isClosed_closure)) isClosed_closure
  exact disjoint_left.1 ((h.nest.apart b (j + 1) j (by omega)).closure_right (h.nest.opens _)) hz (h1 (h.nest.sub b _ hz))
end One

/-! ### Two tours -/

/-- The rings over b and b' look alike in W. -/
structure Ring (W : Window) (r r' : Tour) (V V' : S12.Address → Visit) (b b' : S12.Address) : Prop where
  pos : (V b).positive = true
  pos' : (V' b').positive = true
  nil : b = [] ↔ b' = []
  red : b = [0] ↔ b' = [0]
  core : K13.core r.1 b ∩ onSphere W = K13.core r'.1 b' ∩ onSphere W
  up : (V b).up = (V' b').up
  meet : (loop r (V b) ∩ onSphere W).Nonempty

variable {W : Window} {r r' : Tour} {V V' : S12.Address → Visit} {b b' b₁ : S12.Address}

/-- Loops agree in W if the closed cells do. -/
theorem loops_eq (L : Link W r r' V V') (hp : (V b).positive = true) (hp' : (V' b').positive = true) (hc : K13.core r.1 b ∩ onSphere W = K13.core r'.1 b' ∩ onSphere W) :
    loop r (V b) ∩ onSphere W = loop r' (V' b') ∩ onSphere W := by
  have hO : IsOpen (onSphere W) := P223.open_on W
  rw [← loop_frontier L.one.good hp, ← loop_frontier L.two.good hp', ← frontier_inter_open_inter hO, hc, frontier_inter_open_inter hO]

theorem Ring.loops (L : Link W r r' V V') (h : Ring W r r' V V' b b') : loop r (V b) ∩ onSphere W = loop r' (V' b') ∩ onSphere W := loops_eq L h.pos h.pos' h.core

theorem Ring.cells (L : Link W r r' V V') (h : Ring W r r' V V' b b') : cell r (V b) ∩ onSphere W = cell r' (V' b') ∩ onSphere W := by
  have hO : IsOpen (onSphere W) := P223.open_on W
  rw [← core_inside L.one.good h.pos, ← core_inside L.two.good h.pos', ← hO.interior_eq, ← interior_inter, ← interior_inter, h.core]

theorem Ring.symm (L : Link W r r' V V') (h : Ring W r r' V V' b b') : Ring W r' r V' V b' b :=
  ⟨h.pos', h.pos, h.nil.symm, h.red.symm, h.core.symm, h.up.symm, h.loops L ▸ h.meet⟩

/-- **The partner of a ring.** -/
theorem ring_partner (L : Link W r r' V V') (hp : (V b).positive = true) (hm : (loop r (V b) ∩ onSphere W).Nonempty) : ∃ b', Ring W r r' V V' b b' := by
  have hs := L.one.good.signs b
  obtain ⟨p, p1, p2⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨b', p', q1, q2, q3, q4, q5⟩ := L.rings b p p1 ((congrArg Prod.fst p2).trans hp) (hm.mono fun y hy => ⟨loop_core L.one.good hp hy.1, hy.2⟩)
  have hs' := L.two.good.signs b'
  rw [show P598.nodeAt r'.1 b' = some p' from q1, Option.map_some, ← q2, p2] at hs'
  have hs' := Prod.mk.inj (Option.some.inj hs')
  exact ⟨b', hp, hs'.1.symm.trans hp, q4, q5, q3, hs'.2, hm⟩

/-- **It is the only one.** -/
theorem Ring.only (L : Link W r r' V V') (h : Ring W r r' V V' b b') (h1 : Ring W r r' V V' b b₁) : b' = b₁ := by
  obtain ⟨y, hy⟩ := h.meet
  exact touch_one L.two.good h.pos' h1.pos' (h.loops L ▸ hy).1 (h1.loops L ▸ hy).1 (h.nil.symm.trans h1.nil)

theorem Ring.only' (L : Link W r r' V V') (h : Ring W r r' V V' b b') (h1 : Ring W r r' V V' b₁ b') : b = b₁ := (h.symm L).only L.symm (h1.symm L)

theorem Ring.turned (L : Link W r r' V V') (h : Ring W r r' V V' b b') : turned r.1 b = turned r'.1 b' := by
  rw [turned_up L.one.good, turned_up L.two.good, h.up]
  by_cases k : b = []
  · rw [ite_eq_left k, ite_eq_left (h.nil.1 k)]
  · rw [ite_eq_right k, ite_eq_right (mt h.nil.2 k)]

/-- A common point of a ring which is not its first point. -/
theorem ring_point (h : Good r V) (hp : (V b).positive = true) {y : Sph} (hy : y ∈ loop r (V b)) (hn : y ≠ base r (V b)) : ∃ T ∈ Ioo (0 : ℝ) 1, ringPath r.1 r.2 V b T = y := by
  rw [← ring_all h hp] at hy
  obtain ⟨T, hT, rfl⟩ := hy
  have z := ring_zero h hp
  exact ⟨T, ⟨hT.1.lt_of_ne fun k => hn (k ▸ z.1), hT.2.lt_of_ne fun k => hn (k ▸ z.2)⟩, rfl⟩

theorem turn_image (l : Bool) (f : ℝ → Sph) (S T : ℝ) : (fun c => f (P1480.turnTo l c)) '' Icc S T = f '' Icc (if l then 1 - T else S) (if l then 1 - S else T) := by
  cases l
  · rfl
  show (fun c => f (1 - c)) '' Icc S T = f '' Icc (1 - T) (1 - S)
  rw [show (fun c => f (1 - c)) = f ∘ fun c => 1 - c from rfl, image_comp, image_const_sub_Icc]

/-- **Arcs in W correspond by affine maps**, if the first points agree as soon as one of them lies in W. The slope depends on the rings only. -/
theorem Ring.arcs (L : Link W r r' V V') (h : Ring W r r' V V' b b') (hb : base r (V b) ∈ onSphere W ∨ base r' (V' b') ∈ onSphere W → base r (V b) = base r' (V' b')) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ ≤ 1 → ringPath r.1 r.2 V b '' Icc φ ψ ⊆ onSphere W →
      ∃ d, (∀ T ∈ Icc φ ψ, κ * T + d ∈ Icc (0 : ℝ) 1 ∧ ringPath r'.1 r'.2 V' b' (κ * T + d) = ringPath r.1 r.2 V b T) ∧ (φ = 0 ↔ κ * φ + d = 0) ∧ (ψ = 1 ↔ κ * ψ + d = 1) := by
  have g := L.one.good
  have g' := L.two.good
  have m := visit_met g.tour.tour b
  have m' := visit_met g'.tour.tour b'
  obtain ⟨s, hs, H⟩ := g.rim.tour.length m
  obtain ⟨s', hs', H'⟩ := g'.rim.tour.length m'
  have hx := (fresh g h.pos).2.2
  have hx' := (fresh g' h.pos').2.2
  have f := P231.fits_slot (g.rim.tour.charts.charts _ m)
  have f' := P231.fits_slot (g'.rim.tour.charts.charts _ m')
  have hO : points (caller r.2.1 (V b).caller).node.domain ∩ points W = points (caller r'.2.1 (V' b').caller).node.domain ∩ points W := by
    rw [cell_points g h.pos, cell_points g' h.pos']
    ext w
    have := Set.ext_iff.1 (h.cells L) (pt w)
    have hw : pt w ∈ onSphere W ↔ w ∈ points W := OnePoint.coe_injective.mem_set_image
    rw [mem_inter_iff, mem_inter_iff, hw] at this
    exact this
  set ρ := ringPath r.1 r.2 V b with hρ
  set ρ' := ringPath r'.1 r'.2 V' b' with hρ'
  have z := ring_zero g h.pos
  have z' := ring_zero g' h.pos'
  have o := ring_once g h.pos
  have o' := ring_once g' h.pos'
  -- both rings, with the labels
  set l := P2067.turned r.1 b with hl
  have e : ρ = fun c => turnPath (quantum r.2.1 (V b).caller) (V b).touch (P1480.turnTo l c) := rfl
  have e' : ρ' = fun c => turnPath (quantum r'.2.1 (V' b').caller) (V' b').touch (P1480.turnTo l c) := by rw [hl, h.turned L]; rfl
  refine ⟨s / s', div_pos hs hs', fun φ ψ h0 h1 h2 hin => ?_⟩
  have hκ := div_pos hs hs'
  have A : ∃ d, ∀ T ∈ Icc φ ψ, s / s' * T + d ∈ Icc (0 : ℝ) 1 ∧ ρ' (s / s' * T + d) = ρ T := ?_
  swap
  · refine arc_partner (ρ := ρ) (ρ' := ρ') (κ := s / s') (ring_cont g h.pos).continuousOn (ring_cont g' h.pos').continuousOn o o' h0 h1 h2 (fun T hT => ?_)
      (fun S T S' T' a1 a2 a3 a4 a5 a6 q => ?_) fun S T c a1 a2 a3 q => ?_
    · have hy : ρ T ∈ loop r (V b) ∩ onSphere W := ⟨ring_mem g h.pos T, hin (mem_image_of_mem _ (Ioo_subset_Icc_self hT))⟩
      refine ring_point g' h.pos' (h.loops L ▸ hy).1 fun k => ?_
      have := o T ⟨h0.trans_lt hT.1, hT.2.trans_le h2⟩ 0 ⟨le_rfl, zero_le_one⟩ (k.trans ((hb (.inr (k ▸ hy.2))).symm.trans z.1.symm))
      linarith [hT.1]
    · have hin' : ρ '' Icc S T ⊆ onSphere W := (image_mono (Icc_subset_Icc a1.le a3.le)).trans hin
      rw [e, turn_image] at q hin'
      rw [e', turn_image] at q
      rw [div_mul_eq_mul_div, eq_div_iff hs'.ne', mul_comm, eq_comm]
      have key := arc_same f f' hO hs H hx hs' H' hx' (g.rim.tour.charts.charts _ m).2.2 (g'.rim.tour.charts.charts _ m').2.2 L.field (g.rim.disks _ m) (g'.rim.disks _ m') (S := if l then 1 - T else S) (T := if l then 1 - S else T)
        (S' := if l then 1 - T' else S') (T' := if l then 1 - S' else T') (by split_ifs <;> linarith) (by split_ifs <;> linarith) (by split_ifs <;> linarith) (by split_ifs <;> linarith) (by split_ifs <;> linarith)
        (by split_ifs <;> linarith) q hin'
      split_ifs at key <;> linarith
    · have hi : ∀ u ∈ Ioo S T, ρ u ∈ onSphere W := fun u hu => hin (mem_image_of_mem _ ⟨(a1.trans hu.1).le, (hu.2.trans a3).le⟩)
      rw [e] at q hi
      rw [e'] at q
      cases hc : l
      · rw [hc] at q hi
        exact not_reversed f f' hO hs H hx hs' H' hx' hκ (h0.trans_lt a1) a2 (a3.trans_le h2) hi q
      · rw [hc] at q hi
        refine not_reversed (S := 1 - T) (T := 1 - S) (c := 1 - c + s / s') f f' hO hs H hx hs' H' hx' hκ (by linarith) (by linarith) (by linarith) (fun u hu => ?_) fun u hu => ?_
        · have := hi (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          simp only [P1480.turnTo, ite_true, sub_sub_cancel] at this; exact this
        · obtain ⟨q1, q2⟩ := q (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have e3 : 1 - (c - s / s' * (1 - u)) = 1 - c + s / s' - s / s' * u := by ring
          simp only [P1480.turnTo, ite_true, sub_sub_cancel] at q2
          rw [e3] at q2
          exact ⟨⟨by linarith [q1.2], by linarith [q1.1]⟩, q2⟩
  · obtain ⟨d, hd⟩ := A
    refine ⟨d, hd, ⟨fun k => ?_, fun k => ?_⟩, fun k => ?_, fun k => ?_⟩
    · have q := hd φ (left_mem_Icc.2 h1.le)
      have b0 : base r (V b) = ρ φ := by rw [k]; exact z.1.symm
      have b1 : base r (V b) ∈ onSphere W := b0 ▸ hin (mem_image_of_mem _ (left_mem_Icc.2 h1.le))
      have b2 : ρ' (s / s' * φ + d) = ρ' 0 := q.2.trans (b0.symm.trans ((hb (.inl b1)).trans z'.1.symm))
      by_contra hn
      have q2 := hd ψ (right_mem_Icc.2 h1.le)
      have lt : s / s' * φ + d < 1 := lt_of_lt_of_le (by linarith [mul_lt_mul_of_pos_left h1 hκ]) q2.1.2
      exact hn (o' _ ⟨lt_of_le_of_ne q.1.1 (Ne.symm hn), lt⟩ 0 ⟨le_rfl, zero_le_one⟩ b2)
    · have q := hd φ (left_mem_Icc.2 h1.le)
      rw [k] at q
      have b1 : base r' (V' b') = ρ φ := z'.1.symm.trans q.2
      have b2 : base r' (V' b') ∈ onSphere W := b1 ▸ hin (mem_image_of_mem _ (left_mem_Icc.2 h1.le))
      by_contra hn
      exact hn (o _ ⟨lt_of_le_of_ne h0 (Ne.symm hn), h1.trans_le h2⟩ 0 ⟨le_rfl, zero_le_one⟩ (b1.symm.trans ((hb (.inr b2)).symm.trans z.1.symm)))
    · have q := hd ψ (right_mem_Icc.2 h1.le)
      have b0 : base r (V b) = ρ ψ := by rw [k]; exact z.2.symm
      have b1 : base r (V b) ∈ onSphere W := b0 ▸ hin (mem_image_of_mem _ (right_mem_Icc.2 h1.le))
      have b2 : ρ' (s / s' * ψ + d) = ρ' 1 := q.2.trans (b0.symm.trans ((hb (.inl b1)).trans z'.2.symm))
      by_contra hn
      have q2 := hd φ (left_mem_Icc.2 h1.le)
      have lt : 0 < s / s' * ψ + d := lt_of_le_of_lt q2.1.1 (by linarith [mul_lt_mul_of_pos_left h1 hκ])
      exact hn (o' _ ⟨lt, lt_of_le_of_ne q.1.2 hn⟩ 1 ⟨zero_le_one, le_rfl⟩ b2)
    · have q := hd ψ (right_mem_Icc.2 h1.le)
      rw [k] at q
      have b1 : base r' (V' b') = ρ ψ := z'.2.symm.trans q.2
      have b2 : base r' (V' b') ∈ onSphere W := b1 ▸ hin (mem_image_of_mem _ (right_mem_Icc.2 h1.le))
      by_contra hn
      exact hn (o _ ⟨h0.trans_lt h1, lt_of_le_of_ne h2 hn⟩ 1 ⟨zero_le_one, le_rfl⟩ (b1.symm.trans ((hb (.inr b2)).symm.trans z.2.symm)))

end CriticalFK.P2148
