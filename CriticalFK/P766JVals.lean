import CriticalFK.P766JTyp
import CriticalFK.P468Circle

/-! Copy of `P470Vals` for the path `jumpReadout` (P766).
P470, part 23: the lengths of the two views at the separation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P112 (Cht Marks)
open P100 (Fine2 Cuts state)
open P230 (rawT size posi qT)
open S04 (turn)

theorem toBool_other (a : Bool) : ∃ s : S07.Side, toBool s = a := by cases a; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]

theorem lens_pos {h : HField} {d : MarkedD} {g : Geometry} (G : Good h d g) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) (i : Bool) :
    0 < sideValue ((pinchRun 2 d g).lengths.val t) i := by
  have := G.reg.2.2.2.1 t ht
  cases i
  exacts [this.1, this.2]

/-- The arc on which the other target lies: `true` is the arc clockwise from the source to the target. -/
def armSide (x y y' : ℂ) : Bool := decide (¬ turn x y' < turn x y)

/-- The two targets differ. -/
theorem Fork.marks_ne {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n : ℕ} {ch : PinchDisk S05.D} {t : ℝ≥0}
    (F : Fork D x y y' J n ch t) (V : Views D x y y' J) : y ≠ y' := by
  obtain ⟨e1, c1, -, -, -⟩ := F.region_eq V
  intro h
  refine Cuts.target_off c1 V.marks' V.fin'.fair.1 ?_
  rw [e1]; show y' ∈ _; rw [← h]
  exact target_close (d := ((D, x), y)) V.marks V.fin.fair.1 _

/-- The side of the cut at the separation. -/
theorem Fork.side {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}
    (F : Fork D x y y' J n ch t) (F₂ : Fork D x y' y J n₂ ch₂ t₂) (V : Views D x y y' J) : ch₂.side = armSide x y y' := by
  have hne := Fork.marks_ne F V
  obtain ⟨e2, c2, b2, -, -⟩ := F₂.region_eq V.symm
  obtain ⟨φ, h0, ht, h1, h2, h3⟩ := F.clockA
  have hb : (birthTime ((D, x), y) (geo 0 x y J) (rationalPoint n₂)).toNNReal = t := by rw [b2, ENNReal.toNNReal_coe, F.time_eq F₂ V]
  obtain ⟨-, -, r3, r4, -⟩ := raw_state F₂.cut
  have := side_mark (d := ((D, x), y)) V.marks V.fin.gen (q₀ := rationalPoint n₂) (q := y') ⟨c2.2.2.1, c2.2.2.2⟩
    V.marks'.2.1 (by rw [e2]; exact target_close (d := ((D, x), y')) V.marks' V.fin'.fair.1 _) (Ne.symm V.marks'.2.2) hne.symm
    (by
      rw [hb]
      intro s hs
      obtain ⟨r, hr, rfl⟩ := h2 s hs
      rw [← (h3 r hr).1]; exact P112.trace_ne V.marks' V.fin'.fair.1 r)
    (by
      rw [hb, ← F.time_eq F₂ V]
      rintro ⟨m, a, hm⟩
      have := F₂.neg
      rw [r4, decide_eq_false_iff_not] at this
      exact this ⟨m, a, _, hm, rfl⟩)
  rw [r3]
  unfold armSide
  rw [Bool.eq_iff_iff, this, decide_eq_true_iff]

theorem armSide_symm {x y y' : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (h : y ≠ y') : armSide x y' y = !armSide x y y' := by
  have hne : turn x y ≠ turn x y' := fun e => h (by
    rw [← P91.circleFrom_turn (x := x) (z := y) hx hy, e, P91.circleFrom_turn (x := x) (z := y') hx hy'])
  unfold armSide
  rcases lt_or_gt_of_ne hne with k | k
  · simp [k, not_lt.2 k.le]
  · simp [k, not_lt.2 k.le]

/-- The values before a time, from the left. -/
theorem pre_left (v : LengthPath) (i : Bool) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun s => sideValue (v.val s) i) (𝓝[<] t) (𝓝 (sideValue (pre v t) i)) := by
  obtain ⟨l, hl⟩ := v.2.tendsto_nhdsLT t
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have e : pre v t = l := by unfold pre; exact leftLim_eq_of_tendsto hl
  rw [e]; exact ((continuous_side i).tendsto l).comp hl

theorem jump_side {d : MarkedD} {g : Geometry} (a : S07.Side) {t : ℝ≥0} (ht : 0 < t) :
    sideJump (lenPath d g) a t = sideValue ((pinchRun 2 d g).lengths.val t) (toBool a) - sideValue (pre (pinchRun 2 d g).lengths t) (toBool a) := by
  unfold sideJump sideLeft
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have e : sidePath (lenPath d g) a = fun s => sideValue ((pinchRun 2 d g).lengths.val s) (toBool a) := funext fun s => lens_path d g a s
  rw [e, leftLim_eq_of_tendsto (pre_left _ (toBool a) ht)]

/-- At a cut the other side does not jump, and the side of the cut jumps by the perimeter. -/
theorem cut_vals {h : HField} {d : MarkedD} {g : Geometry} (G : Good h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    0 < qT d g n ∧ (qT d g n : ℝ≥0∞) < duration 2 d g ∧
      sideValue ((pinchRun 2 d g).lengths.val (qT d g n)) x.side - sideValue (pre (pinchRun 2 d g).lengths (qT d g n)) x.side =
        (if x.positive then x.perimeter else - x.perimeter) ∧
      sideValue ((pinchRun 2 d g).lengths.val (qT d g n)) (!x.side) = sideValue (pre (pinchRun 2 d g).lengths (qT d g n)) (!x.side) := by
  obtain ⟨a, h1, h2, h3⟩ := cut_jump G.clk.matched hx
  refine ⟨h2.1, h2.2.1, ?_, ?_⟩
  · rw [h1, ← h3, jump_side a h2.1]
  · have h4 := G.reg.2.2.2.2.2.2 (qT d g n)
    have h5 := h2.2.2
    dsimp only at h5
    rw [h1]
    cases a
    · have := h4.resolve_left h5
      rw [jump_side _ h2.1] at this
      exact sub_eq_zero.1 this
    · have := h4.resolve_right h5
      rw [jump_side _ h2.1] at this
      exact sub_eq_zero.1 this

/-- The lengths of a view. -/
abbrev len (D : S04.DiskState) (x y : ℂ) (J : Fld dWin) : LengthPath := (pinchRun 2 ((D, x), y) (geo 0 x y J)).lengths

section Sep
variable {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}

/-- Arcs with a common origin. -/
theorem arcL_sub {ν : Measure ℂ} [IsFiniteMeasure ν] {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : turn a b ≤ turn a c) :
    arcL ν b c = arcL ν a c - arcL ν a b := by
  unfold arcL S04.arcMeasure
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ, P468.arc_change ha hb hc, ite_eq_left h,
    measure_sdiff (P91.arc_mono a h) (P91.measurableSet_arc _ _).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (P91.arc_mono a h)) (measure_ne_top _ _)]

/-- The other target is a point of the boundary of the disk cut off, not visited before. -/
theorem cutVal_of (V : Views D x y y' J) (F : Fork D x y y' J n ch t) (F₂ : Fork D x y' y J n₂ ch₂ t₂) (H : CutVal ((D, x), y) (geo 0 x y J)) :
    (ch₂.side = false → ((len D x y J).val (qT ((D, x), y) (geo 0 x y J) n₂)).1 = arcL (D.2.2 : Measure ℂ) ch₂.root y ∧
      ch₂.perimeter - arcL (ch₂.disk.1.2.2 : Measure ℂ) (Fork.disk D x y' y J ch₂).1.2 (Fork.disk D x y' y J ch₂).2 = arcL (D.2.2 : Measure ℂ) y' ch₂.root ∧
      arcL (D.2.2 : Measure ℂ) y' y = arcL (D.2.2 : Measure ℂ) y' ch₂.root + arcL (D.2.2 : Measure ℂ) ch₂.root y) ∧
    (ch₂.side = true → ((len D x y J).val (qT ((D, x), y) (geo 0 x y J) n₂)).2 = arcL (D.2.2 : Measure ℂ) y ch₂.root ∧
      arcL (ch₂.disk.1.2.2 : Measure ℂ) (Fork.disk D x y' y J ch₂).1.2 (Fork.disk D x y' y J ch₂).2 = arcL (D.2.2 : Measure ℂ) ch₂.root y' ∧
      arcL (D.2.2 : Measure ℂ) y y' = arcL (D.2.2 : Measure ℂ) y ch₂.root + arcL (D.2.2 : Measure ℂ) ch₂.root y') := by
  obtain ⟨e2, -, -, -, -⟩ := F₂.region_eq V.symm
  obtain ⟨φ, -, -, -, h2, h3⟩ := F.clockA
  refine H n₂ ch₂ F₂.cut F₂.neg y' V.marks'.2.1 (Ne.symm V.marks'.2.2) (Fork.marks_ne F V).symm ?_ fun r hr => ?_
  · rw [e2]; exact target_close (d := ((D, x), y')) V.marks' V.fin'.fair.1 _
  · rw [F.time_eq F₂ V] at hr
    obtain ⟨s, hs, rfl⟩ := h2 r hr
    rw [← (h3 s hs).1]; exact P112.trace_ne V.marks' V.fin'.fair.1 s

end Sep

/-- Everything which is known, point by point, of two views and of the disks they cut off. -/
structure Pair (h h' : HField) (D : S04.DiskState) (x y y' : ℂ) (J : Fld dWin) (n n₂ : ℕ) (ch ch₂ : PinchDisk S05.D) (t t₂ : ℝ≥0) : Prop where
  view : Views D x y y' J
  good : Good h ((D, x), y) (geo 0 x y J)
  good' : Good h' ((D, x), y') (geo 0 x y' J)
  fine : P158.Fine D
  fork : Fork D x y y' J n ch t
  fork' : Fork D x y' y J n₂ ch₂ t₂
  fin : Fine2 (Fork.geom D x y y' J ch)
  early : ∀ r : ℝ≥0, 0 < r → ∃ n ∈ posi (Fork.disk D x y y' J ch) (Fork.geom D x y y' J ch),
    0 < rawT (Fork.disk D x y y' J ch) (Fork.geom D x y y' J ch) n ∧ rawT (Fork.disk D x y y' J ch) (Fork.geom D x y y' J ch) n < r
  /-- the path starts at the split of the disk -/
  own : (len D x y J).val 0 = ownSplit ((D, x), y)
  own' : (len D x y' J).val 0 = ownSplit ((D, x), y')
  vals : CutVal ((D, x), y) (geo 0 x y J)
  vals' : CutVal ((D, x), y') (geo 0 x y' J)

namespace Pair
variable {h h' : HField} {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}
variable (P : Pair h h' D x y y' J n n₂ ch ch₂ t t₂)
include P

/-- The quantum time of the separation. -/
theorem base_eq : base ((D, x), y) (geo 0 x y J) t = base ((D, x), y') (geo 0 x y' J) ch.time := Fork.base_eq P.fork P.view P.good P.good'

theorem time_eq : ch₂.time = t := P.fork.time_eq P.fork' P.view
theorem time_eq' : ch.time = t₂ := P.fork'.time_eq P.fork P.view.symm

theorem ne : y ≠ y' := Fork.marks_ne P.fork P.view

theorem start : (base ((D, x), y) (geo 0 x y J) t : ℝ≥0∞) < duration 2 ((D, x), y) (geo 0 x y J) ∧
    completeAt 2 ((D, x), y) (geo 0 x y J) (base ((D, x), y) (geo 0 x y J) t) = t := by
  obtain ⟨a, ha, Q⟩ := P.fork.linkB P.view P.fin
  exact link_start Q (P.good.raw P.fine) P.early

theorem side : ch₂.side = armSide x y y' := Fork.side P.fork P.fork' P.view
theorem side' : ch.side = !armSide x y y' := by
  rw [Fork.side P.fork' P.fork P.view.symm, armSide_symm (x := x) P.view.marks.1 P.view.marks.2.1 P.view.marks'.2.1 P.ne]

theorem qT_eq : qT ((D, x), y) (geo 0 x y J) n₂ = base ((D, x), y) (geo 0 x y J) t := by
  have := (raw_state P.fork'.cut).2.2.2.2.1
  rw [P.time_eq] at this; rw [this]; rfl
theorem qT_eq' : qT ((D, x), y') (geo 0 x y' J) n = base ((D, x), y) (geo 0 x y J) t := by
  have := (raw_state P.fork.cut).2.2.2.2.1
  rw [P.base_eq, this]; rfl

/-- Before the separation the lengths differ by a constant. -/
theorem before {s : ℝ≥0} (hs : s < base ((D, x), y) (geo 0 x y J) t) (i : Bool) :
    sideValue ((len D x y J).val s) i - sideValue ((len D x y J).val 0) i =
      sideValue ((len D x y' J).val s) i - sideValue ((len D x y' J).val 0) i := by
  obtain ⟨φ, ht, Q, -⟩ := Fork.base_before P.fork P.view P.good P.good'
  obtain ⟨a, rfl⟩ := toBool_other i
  have hs' : s < base ((D, x), y') (geo 0 x y' J) ch.time := by rwa [← P.base_eq]
  obtain ⟨r, hr, hr'⟩ := base_left P.good'.clk hs'
  have hd : ((base ((D, x), y') (geo 0 x y' J) 0 + s : ℝ≥0) : ℝ≥0∞) < duration 2 ((D, x), y') (geo 0 x y' J) := by
    rw [base_zero, zero_add]
    exact (ENNReal.coe_lt_coe.2 hr').trans (clock_lt P.good'.clk r)
  have hX : (completeAt 2 ((D, x), y') (geo 0 x y' J) (base ((D, x), y') (geo 0 x y' J) 0 + s) : ℝ≥0∞) < ch.time := by
    refine ENNReal.coe_lt_coe.2 (lt_of_le_of_lt (complete_le ?_) hr)
    rw [base_zero, zero_add, ← base_coe P.good'.clk]; exact_mod_cast hr'
  have := link_len Q P.good' P.good (not_tour_zero _) hd hX a
  rw [base_zero, zero_add] at this
  simp only [lens_path] at this
  exact this.symm

/-- The roots of the two disks are the same point. -/
theorem root_eq : ch.root = ch₂.root := by
  obtain ⟨φ, -, ht, -, -, h3⟩ := P.fork.clockA
  have e1 : ch.root = S05.parentTrace ((D, x), y') (geo 0 x y' J) ch.time := by
    obtain ⟨-, -, a3⟩ := P100.raw_iff.1 P.fork.cut
    rw [a3]; rfl
  have e2 : ch₂.root = S05.parentTrace ((D, x), y) (geo 0 x y J) ch₂.time := by
    obtain ⟨-, -, a3⟩ := P100.raw_iff.1 P.fork'.cut
    rw [a3]; rfl
  rw [e1, e2, P.time_eq, (h3 _ le_rfl).1, ht]

/-- **The lengths at the separation are the arcs of the disk cut off.** For the path of P470 this is the definition of the path; for the path of the
jumps it follows from `CutVal` in the two views. -/
theorem val_split : (len D x y J).val (base ((D, x), y) (geo 0 x y J) t) =
    ((S04.arcMeasure (ch.disk.1.2.2 : Measure ℂ) (Fork.disk D x y y' J ch).1.2 (Fork.disk D x y y' J ch).2 univ).toReal,
      ((ch.disk.1.2.2 : Measure ℂ) univ).toReal -
        (S04.arcMeasure (ch.disk.1.2.2 : Measure ℂ) (Fork.disk D x y y' J ch).1.2 (Fork.disk D x y y' J ch).2 univ).toReal) := by
  obtain ⟨A1, A2⟩ := cutVal_of P.view P.fork P.fork' P.vals
  obtain ⟨B1, B2⟩ := cutVal_of P.view.symm P.fork' P.fork P.vals'
  obtain ⟨a1, -, a3, a4⟩ := cut_vals P.good P.fork'.cut
  obtain ⟨-, -, b3, b4⟩ := cut_vals P.good' P.fork.cut
  rw [P.qT_eq] at A1 A2 a1 a3 a4
  rw [P.qT_eq'] at B1 B2 b3 b4
  rw [P.root_eq] at B1 B2
  rw [P.side'] at B1 B2 b3 b4
  rw [P.side] at A1 A2 a3 a4
  rw [P.fork.neg, ite_eq_right (by simp)] at b3
  have hper : ch.perimeter = ((ch.disk.1.2.2 : Measure ℂ) univ).toReal := (raw_state P.fork.cut).2.1
  have hbef := fun (i : Bool) (s : ℝ≥0) (hs : s < base ((D, x), y) (geo 0 x y J) t) => P.before hs i
  have hq := P.own
  have hq' := P.own'
  set e := base ((D, x), y) (geo 0 x y J) t with he
  have : (𝓝[<] e).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, a1⟩
  have hpre : ∀ i, sideValue (pre (len D x y J) e) i = sideValue (pre (len D x y' J) e) i + (sideValue ((len D x y J).val 0) i - sideValue ((len D x y' J).val 0) i) := by
    intro i
    refine tendsto_nhds_unique (pre_left (len D x y J) i a1) (((pre_left (len D x y' J) i a1).add_const _).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := hbef i s hs
    linarith
  rw [hq, hq'] at hpre
  have h1 := hpre false
  have h2 := hpre true
  change (pre (len D x y J) e).1 = (pre (len D x y' J) e).1 + (arcL (D.2.2 : Measure ℂ) x y - arcL (D.2.2 : Measure ℂ) x y') at h1
  change (pre (len D x y J) e).2 = (pre (len D x y' J) e).2 + (((D.2.2 : Measure ℂ) univ).toReal - arcL (D.2.2 : Measure ℂ) x y -
    (((D.2.2 : Measure ℂ) univ).toReal - arcL (D.2.2 : Measure ℂ) x y')) at h2
  have m := P.view.marks
  have m' := P.view.marks'
  show _ = (arcL (ch.disk.1.2.2 : Measure ℂ) (Fork.disk D x y y' J ch).1.2 (Fork.disk D x y y' J ch).2,
    ((ch.disk.1.2.2 : Measure ℂ) univ).toReal - arcL (ch.disk.1.2.2 : Measure ℂ) (Fork.disk D x y y' J ch).1.2 (Fork.disk D x y y' J ch).2)
  rw [← hper]
  rcases hs : armSide x y y' with _ | _
  · rw [hs] at A1 a3 a4 B2 b3 b4
    have ht : turn x y' < turn x y := by simpa [armSide] using hs
    have k := arcL_sub (ν := (D.2.2 : Measure ℂ)) m.1 m'.2.1 m.2.1 ht.le
    obtain ⟨c1, -, c3⟩ := A1 rfl
    obtain ⟨d1, d2, -⟩ := B2 rfl
    change ((len D x y J).val e).2 = (pre (len D x y J) e).2 at a4
    change ((len D x y' J).val e).2 - (pre (len D x y' J) e).2 = _ at b3
    refine Prod.ext (c1.trans d2.symm) ?_
    show ((len D x y J).val e).2 = _
    linarith
  · rw [hs] at A2 a3 a4 B1 b3 b4
    have ht : turn x y ≤ turn x y' := by simpa [armSide] using hs
    have k := arcL_sub (ν := (D.2.2 : Measure ℂ)) m.1 m.2.1 m'.2.1 ht
    obtain ⟨c1, -, c3⟩ := A2 rfl
    obtain ⟨d1, d2, -⟩ := B1 rfl
    change ((len D x y J).val e).1 = (pre (len D x y J) e).1 at a4
    change ((len D x y' J).val e).1 - (pre (len D x y' J) e).1 = _ at b3
    refine Prod.ext ?_ ?_
    · show ((len D x y J).val e).1 = _
      linarith
    · show ((len D x y J).val e).2 = _
      linarith

/-- **The values at the separation.** -/
theorem values (hz : total ((len D x y J).val 0) = total ((len D x y' J).val 0)) {e : ℝ≥0} (he : e = base ((D, x), y) (geo 0 x y J) t)
    {i : Bool} (hi : i = armSide x y y') {c : ℝ} (hc : c = sideValue ((len D x y J).val 0) i - sideValue ((len D x y' J).val 0) i) :
    0 < e ∧ (e : ℝ≥0∞) < duration 2 ((D, x), y') (geo 0 x y' J) ∧
    (∀ s < e, sideValue ((len D x y J).val s) i = sideValue ((len D x y' J).val s) i + c ∧
      sideValue ((len D x y J).val s) (!i) = sideValue ((len D x y' J).val s) (!i) - c) ∧
    sideValue ((len D x y J).val e) i = c - sideValue ((len D x y' J).val e) (!i) ∧
    sideValue ((len D x y J).val e) (!i) = sideValue (pre (len D x y' J) e) (!i) - c := by
  have q := P.qT_eq
  have q' := P.qT_eq'
  rw [← he] at q q'
  obtain ⟨a1, a2, a3, a4⟩ := cut_vals P.good P.fork'.cut
  obtain ⟨b1, b2, b3, b4⟩ := cut_vals P.good' P.fork.cut
  rw [q, P.side, ← hi] at a3 a4
  rw [q', P.side', ← hi] at b3 b4
  rw [q'] at b1 b2
  have htot : ∀ z : Split, total z = sideValue z i + sideValue z (!i) := fun z => by
    cases i <;> simp [total, sideValue, add_comm]
  have hbef : ∀ s < e, sideValue ((len D x y J).val s) i = sideValue ((len D x y' J).val s) i + c ∧
      sideValue ((len D x y J).val s) (!i) = sideValue ((len D x y' J).val s) (!i) - c := fun s hs => by
    have h1 := P.before (s := s) (he ▸ hs) i
    have h2 := P.before (s := s) (he ▸ hs) (!i)
    rw [htot, htot] at hz
    constructor <;> linarith
  have : (𝓝[<] e).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, b1⟩
  have hpre : sideValue (pre (len D x y J) e) (!i) = sideValue (pre (len D x y' J) e) (!i) - c := by
    refine tendsto_nhds_unique (pre_left (len D x y J) (!i) b1) (((pre_left (len D x y' J) (!i) b1).sub_const c).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using ((hbef s hs).2).symm
  have hv : sideValue ((len D x y J).val e) (!i) = sideValue (pre (len D x y' J) e) (!i) - c := a4.trans hpre
  refine ⟨b1, b2, hbef, ?_, hv⟩
  have hper : total ((len D x y J).val e) = ch.perimeter := by
    rw [he, P.val_split, (raw_state P.fork.cut).2.1]; unfold total; ring
  rw [P.fork.neg] at b3
  rw [htot] at hper
  change sideValue ((len D x y' J).val e) (!i) - sideValue (pre (len D x y' J) e) (!i) = _ at b3
  rw [ite_eq_right (by simp)] at b3
  linarith

/-- The separation is the first passage of the side with the other target below the arc behind it, in both views. -/
theorem isHit (hz : total ((len D x y J).val 0) = total ((len D x y' J).val 0)) {e : ℝ≥0} (he : e = base ((D, x), y) (geo 0 x y J) t)
    {i : Bool} (hi : i = armSide x y y') {r r' : ℝ} (hr : r * sideValue ((len D x y J).val 0) i = sideValue ((len D x y J).val 0) i - sideValue ((len D x y' J).val 0) i)
    (hr' : r' * sideValue ((len D x y' J).val 0) (!i) = sideValue ((len D x y J).val 0) i - sideValue ((len D x y' J).val 0) i) :
    IsHit i r (len D x y J) e ∧ IsHit (!i) r' (len D x y' J) e := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := P.values hz he hi rfl
  have hd : (e : ℝ≥0∞) < duration 2 ((D, x), y) (geo 0 x y J) := he ▸ P.start.1
  have p1 := lens_pos P.good' h1 (!i)
  have p2 := lens_pos P.good hd i
  refine ⟨⟨by rw [hr]; linarith, fun s hs => ?_⟩, ⟨by rw [hr']; linarith, fun s hs => ?_⟩⟩
  · rw [hr, (h2 s hs).1]
    have := lens_pos P.good' ((ENNReal.coe_lt_coe.2 hs).trans h1) i
    linarith
  · rw [hr']
    have := lens_pos P.good ((ENNReal.coe_lt_coe.2 hs).trans hd) (!i)
    rw [(h2 s hs).2] at this
    linarith

end Pair
end CriticalFK.P766.J
