import CriticalFK.P1863Caller

/-! P1863, part 6: at time 0 the label minus the source number is the length from source to target; touching point, source number and labels
determine source and targets of a fresh visit. Deterministic. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1863
open I01 P704 K13 P1832
open S04 (DiskAut autMap boundaryCircle lengthTurn initialArc turn CircleLength)

/-- A tour whose callers are all good. -/
structure GoodTour (r : Tour) : Prop where
  shows : Realizes r.1 r.2
  fair : ∀ n k, Met r.2.1 n → Fair (seen r.2.1 n k)

variable {r r' : Tour} {n n' : ℕ}

theorem GoodTour.length (h : GoodTour r) (m : Met r.2.1 n) : ∃ s, 0 < s ∧ CircleLength (rim r.2.1 n) s := (h.fair n 0 m).disk.ok.len

theorem GoodTour.source_mem (h : GoodTour r) (m : Met r.2.1 n) : source r.2.1 n ∈ boundaryCircle := (h.fair n 0 m).marks.1
theorem GoodTour.target_mem (h : GoodTour r) (m : Met r.2.1 n) (i : ℕ) : target r.2.1 n i ∈ boundaryCircle := (h.fair n i m).marks.2.1
theorem GoodTour.target_ne (h : GoodTour r) (m : Met r.2.1 n) (i : ℕ) : source r.2.1 n ≠ target r.2.1 n i := (h.fair n i m).marks.2.2

theorem GoodTour.charts (h : GoodTour r) : GoodCharts r where
  real := h.shows.real
  charts := h.shows.charts
  disks n m := by
    have f := (h.fair n 0 m).disk
    have o := f.ok.rootOK
    exact ⟨o.1, f.ar, f.ok.form, o.4, o.3⟩

theorem arc_turn {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) (x y : ℂ) : arc ν x y = s * lengthTurn ν x y := by
  rw [arc_val, P91.coord_eq hs H, P91.cdf]; field_simp

theorem turn_self {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x : ℂ} (hx : x ∈ boundaryCircle) : lengthTurn ν x x = 0 := by
  rw [P468.coord_change hs H (a := x) hx hx hx, sub_self, Int.fract_zero]

theorem turn_inj {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {a x y : ℂ} (ha : a ∈ boundaryCircle) (hx : x ∈ boundaryCircle)
    (hy : y ∈ boundaryCircle) (h : lengthTurn ν a x = lengthTurn ν a y) : x = y := by
  rw [← P468.label_coord hs H ha hx, h, P468.label_coord hs H ha hy]

theorem turn_pos {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x y : ℂ} (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle)
    (h : x ≠ y) : lengthTurn ν x y ∈ Ioo (0 : ℝ) 1 := by
  have h1 := P468.coord_mem hs H (a := x) hx y
  refine ⟨lt_of_le_of_ne h1.1 fun h0 => h ?_, h1.2⟩
  exact turn_inj hs H hx hx hy ((turn_self hs H hx).trans h0)

theorem inf_zero (f : ℝ≥0 → ℝ) : sInf (f '' Iic 0) = f 0 := by
  have : Iic (0 : ℝ≥0) = {0} := by ext x; simp
  rw [this, image_singleton, csInf_singleton]

/-- **At time 0 the place of a target is its length from the source.** -/
theorem spot_start (h : GoodTour r) {V : Visit} (m : Met r.2.1 V.caller) (hg : V.goal = 0) (h0 : V.start = 0) {s : ℝ} (hs : 0 < s)
    (H : CircleLength (rim r.2.1 V.caller) s) (i : ℕ) :
    V.spot r.2.1 i = some (s * lengthTurn (rim r.2.1 V.caller) (source r.2.1 V.caller) (target r.2.1 V.caller i)) ∧
      V.len r.2.1 .left V.start + V.len r.2.1 .right V.start = s := by
  have hx := h.source_mem m
  have hy := h.target_mem m 0
  have hz := h.target_mem m i
  have z0 := (h.fair V.caller 0 m).cut.zero
  set ν := rim r.2.1 V.caller
  set x := source r.2.1 V.caller
  set y := target r.2.1 V.caller 0
  set z := target r.2.1 V.caller i
  have a1 := turn_pos hs H hx hy (h.target_ne m 0)
  have b1 := turn_pos hs H hx hz (h.target_ne m i)
  have c0 := turn_self hs H hx
  have hl : V.len r.2.1 .left 0 = arc ν x y := by
    have := congrArg Prod.fst z0
    unfold Visit.len Visit.path Visit.branch
    rw [hg]; exact this
  have hr : V.len r.2.1 .right 0 = arc ν y x := by
    have := congrArg Prod.snd z0
    unfold Visit.len Visit.path Visit.branch
    rw [hg]; exact this
  have e1 : lengthTurn ν y x = 1 - lengthTurn ν x y := by
    rw [P468.coord_change hs H hx hy hx, c0, zero_sub, Int.fract_neg (by rw [Int.fract_eq_self.2 ⟨a1.1.le, a1.2⟩]; exact a1.1.ne'),
      Int.fract_eq_self.2 ⟨a1.1.le, a1.2⟩]
  have e2 := P468.coord_change hs H hx hy hz
  have e3 := P468.coord_change hs H hx hz hy
  have hR : V.height r.2.1 .right i = s * lengthTurn ν y z := by unfold Visit.height; rw [hg]; exact arc_turn hs H _ _
  have hL : V.height r.2.1 .left i = s * lengthTurn ν z y := by unfold Visit.height; rw [hg]; exact arc_turn hs H _ _
  rw [arc_turn hs H] at hl hr
  rw [e1] at hr
  unfold Visit.spot
  rw [h0, inf_zero, inf_zero, hl, hr, hR, hL]
  refine ⟨?_, by ring⟩
  set a := lengthTurn ν x y
  set b := lengthTurn ν x z
  rcases le_or_gt a b with hab | hab
  · have e : Int.fract (b - a) = b - a := Int.fract_eq_self.2 ⟨by linarith, by linarith [a1.1, b1.2]⟩
    rw [e2, e, ite_eq_left (mul_lt_mul_of_pos_left (by linarith [b1.2]) hs)]
    congr 1; ring
  · have e : Int.fract (b - a) = b - a + 1 := by
      rw [← Int.fract_add_one]; exact Int.fract_eq_self.2 ⟨by linarith [b1.1, a1.2], by linarith⟩
    have e' : Int.fract (a - b) = a - b := Int.fract_eq_self.2 ⟨by linarith, by linarith [a1.2, b1.1]⟩
    rw [e2, e, e3, e', ite_eq_right (not_lt.2 (mul_le_mul_of_nonneg_left (by linarith [b1.1]) hs.le)),
      ite_eq_left (mul_lt_mul_of_pos_left (by linarith [b1.1]) hs)]
    congr 1; ring

/-- **Label minus source number is the length from source to target.** -/
theorem label_start (h : GoodTour r) {V : Visit} (m : Met r.2.1 V.caller) (hg : V.goal = 0) (h0 : V.start = 0) (i : ℕ) :
    Int.fract (V.label r.2.1 i - V.sourceNumber r.2.1) =
      lengthTurn (rim r.2.1 V.caller) (source r.2.1 V.caller) (target r.2.1 V.caller i) := by
  obtain ⟨s, hs, H⟩ := h.length m
  obtain ⟨h1, h2⟩ := spot_start h m hg h0 hs H i
  have b1 := turn_pos hs H (h.source_mem m) (h.target_mem m i) (h.target_ne m i)
  unfold Visit.label
  rw [h1]
  simp only
  rw [h2, mul_div_cancel_left₀ _ hs.ne']
  set b := lengthTurn (rim r.2.1 V.caller) (source r.2.1 V.caller) (target r.2.1 V.caller i)
  set c := V.sourceNumber r.2.1
  have e : Int.fract (c + b) - c = b - ⌊c + b⌋ := by unfold Int.fract; ring
  rw [e, Int.fract_sub_intCast]
  exact Int.fract_eq_self.2 ⟨b1.1.le, b1.2⟩

/-- **Source and targets of a fresh visit are determined.** -/
theorem same_start (h : GoodTour r) (h' : GoodTour r') (e : realField r.1 = realField r'.1) : SameStart r r' := by
  intro V V' hf hf' hg hg' h0 h0' hc ht hn hl
  obtain ⟨A, hA, hr, -⟩ := exists_move h.charts h'.charts e hc
  have m := hc.1
  have m' := hc.2.1
  obtain ⟨s, hs, H⟩ := h.length m
  have hν' : rim r'.2.1 V'.caller boundaryCircleᶜ = 0 := (h'.charts.disks _ m').rim.1
  have hturn : ∀ x y, x ∈ boundaryCircle → y ∈ boundaryCircle →
      lengthTurn (rim r.2.1 V.caller) (autMap A x) (autMap A y) = lengthTurn (rim r'.2.1 V'.caller) x y := fun x y hx hy => by
    unfold S04.lengthTurn
    rw [arc_move hr hν' hx hy]
    congr 2
    rw [hr, Measure.map_apply (P88.measurable_autMap A) MeasurableSet.univ, preimage_univ]
  have t := point_move h.charts m hA ht
  have hs' := h'.source_mem m'
  have key : source r.2.1 V.caller = autMap A (source r'.2.1 V'.caller) := by
    refine turn_inj hs H ht.1 (h.source_mem m) (P88.autMap_circle A hs') ?_
    unfold Visit.sourceNumber at hn
    rw [ite_eq_left hf, ite_eq_left hf'] at hn
    rw [hn]
    conv_rhs => rw [t]
    exact (hturn _ _ ht.2.1 hs').symm
  have point : ∀ x y, x ∈ boundaryCircle → y ∈ boundaryCircle → x = autMap A y → SamePoint r r' V.caller V'.caller x y := fun x y hx hy exy =>
    ⟨hx, hy, by rw [hA y (circle_closed hy), exy]⟩
  refine ⟨point _ _ (h.source_mem m) hs' key, fun i => ?_⟩
  have hy' := h'.target_mem m' i
  refine point _ _ (h.target_mem m i) hy' (turn_inj hs H (h.source_mem m) (h.target_mem m i) (P88.autMap_circle A hy') ?_)
  have h1 := hl i
  rw [label_start h m hg h0, label_start h' m' hg' h0'] at h1
  rw [h1]
  conv_rhs => rw [key]
  exact (hturn _ _ hs' hy').symm

end CriticalFK.P1863
