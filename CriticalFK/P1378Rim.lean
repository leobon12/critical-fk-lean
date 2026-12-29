import CriticalFK.P1230Null
import CriticalFK.P660Plan

/-! P1378: small cells of the limit fan sit densely along the rim of the root. A jump passes almost every height (`P1230.lost_null`), so some
child inherits a part of every interval of the window; cells of great depth are small (`S48.FanMesh`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1378
open S48 S07 P660

theorem back_lt {R : Rim} (hR : 0 < R.rate) {q p : ℝ} : R.back q < p ↔ q < R.own p := by
  unfold Rim.back Rim.own
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hR]

theorem lt_back {R : Rim} (hR : 0 < R.rate) {q p : ℝ} : p < R.back q ↔ R.own p < q := by
  unfold Rim.back Rim.own
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hR]

theorem own_back {R : Rim} (hR : 0 < R.rate) (q : ℝ) : R.own (R.back q) = q := by
  unfold Rim.back Rim.own; field_simp; ring

theorem own_mono {R : Rim} (hR : 0 < R.rate) {p q : ℝ} (h : p ≤ q) : R.own p ≤ R.own q :=
  mul_le_mul_of_nonneg_right (sub_le_sub_right h _) hR.le

theorem own_strict {R : Rim} (hR : 0 < R.rate) {p q : ℝ} (h : p < q) : R.own p < R.own q :=
  mul_lt_mul_of_pos_right (sub_lt_sub_right h _) hR

/-- The window lies in the rim of its disk. -/
def Inside (R : Rim) : Prop := 0 < R.rate ∧ 0 ≤ R.own R.lo ∧ R.own R.hi ≤ 1

theorem pick_height {S : Set ℝ} (hS : volume S = 0) {a b : ℝ} (hab : a < b) : ∃ h ∈ Ioo a b, h ∉ S := by
  by_contra hn
  push Not at hn
  have h1 : volume (Ioo a b) ≤ 0 := hS ▸ measure_mono hn
  rw [Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- The place on the rim (from the source) of the height `h` of the side `a`. -/
def seat (v : CornerPath) (a : Side) (h : ℝ) : ℝ :=
  match a with | .left => sidePath v .left 0 - h | .right => sidePath v .left 0 + h

/-- The window after a jump which passes the height of `p`. -/
theorem pass_window {R : Rim} (hR : Inside R) {v : CornerPath} (hv : CornerRegular v) {t : ℝ≥0} {a : Side} (ht : 0 < t) {p h : ℝ}
    (hp : p ∈ Ioo R.lo R.hi) (h1 : sidePath v a t < h) (h2 : h < lowest v a t)
    (hh : R.own p = seat v a h) (b : List ℕ) :
    sideJump v a t < 0 ∧ (R.pass v t a b).birth = R.birth ∧ Inside (R.pass v t a b) ∧ p ∈ Ioo (R.pass v t a b).lo (R.pass v t a b).hi := by
  have hnn : ∀ a t, 0 ≤ sidePath v a t := (pathGood_of hv).1
  have hbdd : BddBelow (sidePath v a '' {s | s < t}) := ⟨0, by rintro _ ⟨s, -, rfl⟩; exact hnn a s⟩
  have hl : lowest v a t ≤ sideLeft v a t :=
    P143.le_leftLim_of (P142.cadlag_side v a) ht fun y hy => csInf_le hbdd ⟨y, hy.2, rfl⟩
  have hJ : sideJump v a t < 0 := by unfold sideJump; linarith
  have habs : |sideJump v a t| = sideLeft v a t - sidePath v a t := by rw [abs_of_neg hJ]; unfold sideJump; ring
  have hpos : 0 < |sideJump v a t| := abs_pos.2 hJ.ne
  obtain ⟨r0, r1, r2⟩ := hR
  refine ⟨hJ, ?_⟩
  -- a new window with ends above `w₁` and below `w₂`, seen from `w₃`
  have key : ∀ w1 w2 w3 : ℝ, w1 < R.own p → R.own p < w2 → w3 ≤ w1 → w2 - w3 ≤ |sideJump v a t| →
      max R.lo (R.back w1) < min R.hi (R.back w2) ∧
      Inside ⟨R.birth, max R.lo (R.back w1), min R.hi (R.back w2), R.back w3, R.rate / |sideJump v a t|⟩ ∧
      p ∈ Ioo (max R.lo (R.back w1)) (min R.hi (R.back w2)) := by
    intro w1 w2 w3 k1 k2 k3 k4
    have c1 : max R.lo (R.back w1) < p := max_lt hp.1 ((back_lt r0).2 k1)
    have c2 : p < min R.hi (R.back w2) := lt_min hp.2 ((lt_back r0).2 k2)
    have e : ∀ x y : ℝ, (x - R.back y) * R.rate = R.own x - y := fun x y => by
      unfold Rim.own Rim.back; field_simp; ring
    refine ⟨c1.trans c2, ⟨div_pos r0 hpos, ?_, ?_⟩, c1, c2⟩
    · change 0 ≤ (max R.lo (R.back w1) - R.back w3) * (R.rate / |sideJump v a t|)
      rw [← mul_div_assoc, e]
      refine div_nonneg ?_ hpos.le
      have := own_mono r0 (le_max_right R.lo (R.back w1))
      rw [own_back r0] at this
      linarith
    · change (min R.hi (R.back w2) - R.back w3) * (R.rate / |sideJump v a t|) ≤ 1
      rw [← mul_div_assoc, e, div_le_one hpos]
      have := own_mono r0 (min_le_right R.hi (R.back w2))
      rw [own_back r0] at this
      linarith
  cases a with
  | left =>
    obtain ⟨c1, c2, c3⟩ := key (sidePath v .left 0 - lowest v .left t) (sidePath v .left 0 - sidePath v .left t)
      (sidePath v .left 0 - sideLeft v .left t) (by rw [hh]; dsimp only [seat]; linarith) (by rw [hh]; dsimp only [seat]; linarith) (by linarith)
      (by rw [habs]; linarith)
    unfold Rim.pass
    dsimp only
    rw [ite_eq_left c1]
    exact ⟨rfl, c2, c3⟩
  | right =>
    obtain ⟨c1, c2, c3⟩ := key (sidePath v .left 0 + sidePath v .right t) (sidePath v .left 0 + lowest v .right t)
      (sidePath v .left 0 + sidePath v .right t) (by rw [hh]; dsimp only [seat]; linarith) (by rw [hh]; dsimp only [seat]; linarith) le_rfl
      (by rw [habs]; linarith)
    unfold Rim.pass
    dsimp only
    rw [ite_eq_left c1]
    exact ⟨rfl, c2, c3⟩

/-- Every interval of the window goes on in some child. -/
theorem child_meets {R : Rim} (hR : Inside R) {v : CornerPath} (hv : CornerRegular v) (h1 : perimeter v 0 = 1)
    (ho : ∀ n, (jumpEnumeration v n).isSome → ∃ i, bySize v i = n) (hL : ∀ s, volume {h : ℝ | (h, v) ∈ P1230.Lost s} = 0)
    {p1 p2 : ℝ} (hp : p1 < p2) (hlo : R.lo ≤ p1) (hhi : p2 ≤ R.hi) :
    ∃ i, ∀ b, (R.child v i b).birth = R.birth ∧ Inside (R.child v i b) ∧ ∃ p ∈ Ioo p1 p2, p ∈ Ioo (R.child v i b).lo (R.child v i b).hi := by
  obtain ⟨r0, r1, r2⟩ := id hR
  have hnn : ∀ a t, 0 ≤ sidePath v a t := (pathGood_of hv).1
  have e1 : sidePath v .left 0 + sidePath v .right 0 = 1 := h1
  have q1 := own_mono r0 hlo
  have q2 := own_mono r0 hhi
  have q3 := own_strict r0 hp
  obtain ⟨a, h, p, hp', hh, hsw⟩ : ∃ (a : Side) (h p : ℝ), p ∈ Ioo p1 p2 ∧
      R.own p = seat v a h ∧ P1230.Swallow v a h := by
    by_cases hc : R.own p1 < sidePath v .left 0
    · obtain ⟨h, ⟨k1, k2⟩, k3⟩ := pick_height (hL .left) (a := sidePath v .left 0 - min (R.own p2) (sidePath v .left 0))
        (b := sidePath v .left 0 - R.own p1) (sub_lt_sub_left (lt_min q3 hc) _)
      have m1 := min_le_left (R.own p2) (sidePath v .left 0)
      have m2 := min_le_right (R.own p2) (sidePath v .left 0)
      refine ⟨.left, h, R.back (sidePath v .left 0 - h), ⟨(lt_back r0).2 (by linarith), (back_lt r0).2 (by linarith)⟩, own_back r0 _, ?_⟩
      by_contra hn
      exact k3 ⟨by change 0 < h; linarith, by change h < sidePath v .left 0; linarith, hn⟩
    · have hc := not_lt.1 hc
      obtain ⟨h, ⟨k1, k2⟩, k3⟩ := pick_height (hL .right) (a := R.own p1 - sidePath v .left 0) (b := R.own p2 - sidePath v .left 0)
        (sub_lt_sub_right q3 _)
      refine ⟨.right, h, R.back (sidePath v .left 0 + h), ⟨(lt_back r0).2 (by linarith), (back_lt r0).2 (by linarith)⟩, own_back r0 _, ?_⟩
      by_contra hn
      exact k3 ⟨by change 0 < h; linarith, by change h < sidePath v .right 0; linarith, hn⟩
  obtain ⟨n, hn, hs, h3, h4⟩ := hsw
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hn
  have ej : jumpAt v n = j := by simp [jumpAt, hj]
  have hJ : IsJump v j := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
  rw [ej] at hs h3 h4
  subst hs
  rw [← P908.lowest_eq hnn _ hJ.1] at h4
  obtain ⟨i, hi⟩ := ho n hn
  refine ⟨i, fun b => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := pass_window hR hv hJ.1 (p := p) ⟨hlo.trans_lt hp'.1, hp'.2.trans_le hhi⟩ h3 h4 hh b
  have e : R.child v i b = R.pass v j.1 j.2 b := by
    unfold Rim.child
    rw [hi, hj]
    exact ite_eq_right (not_lt.2 c1.le)
  rw [e]
  exact ⟨c2, c3, p, hp', c4⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What is used of one sample of the limit fan. -/
structure Fine (Φ : FanSpace T Z) (z : Z) : Prop where
  side : P661.GoodSide Φ z
  step : ∀ a, GoodStep T (Φ.node z a)
  onto : Onto Φ z
  lost : ∀ a s, volume {h : ℝ | (h, Φ.path z a) ∈ P1230.Lost s} = 0
  mesh : ∀ ε > 0, {a | ε ≤ Metric.diam (Φ.view z a '' Metric.closedBall 0 1)}.Finite

theorem fine_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] (hM : S48.FanMesh) {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Fine Φ z := by
  have hT := h.1
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a s, volume {h : ℝ | (h, Φ.path z a) ∈ P1230.Lost s} = 0 := by
    have hq : IsProbabilityMeasure (uniformSplitLaw 1) := by
      rw [← (P488.path_law hT).map_eq]
      have := hT.1
      exact (Measure.isProbabilityMeasure_map_iff hT.2.2.1.aemeasurable).2 this
    have h5 : ∀ᵐ v ∂uniformSplitLaw 1, ∀ s, volume {h : ℝ | (h, v) ∈ P1230.Lost s} = 0 := by
      filter_upwards [P1230.lost_null .left, P1230.lost_null .right] with v h1 h2 s
      cases s
      · exact h1
      · exact h2
    rw [← (P488.path_law hT).map_eq] at h5
    exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((node_law h a).ae_le (ae_of_ae_map hT.2.2.1.aemeasurable h5))
  filter_upwards [P661.side_good P661.fanNodes h, onto_ae h, h1, hM Ω Z T Φ h] with z a1 a2 a3 a4
  exact ⟨a1.1, a1.2, a2, a3, a4⟩

/-- In every generation some cell keeps a part of a given interval of the first rim. -/
theorem deep_window {Φ : FanSpace T Z} {z : Z} (h0 : Φ.start = none) (hz : Fine Φ z) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∀ d : ℕ, ∃ a : List ℕ, a.length = d ∧ (Φ.rim z a).birth = [] ∧ Inside (Φ.rim z a) ∧
      ∃ p ∈ Ioo u v, p ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi
  | 0 => by
    have e : Φ.rim z [] = Rim.whole [] := by change startRim Φ.start = _; rw [h0]; rfl
    refine ⟨[], rfl, by rw [e]; rfl, ?_, ?_⟩
    · rw [e]; refine ⟨one_pos, ?_, ?_⟩ <;> simp [Rim.whole, Rim.own]
    · rw [e]
      refine ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · change (0 : ℝ) < (u + v) / 2; linarith
      · change (u + v) / 2 < (1 : ℝ); linarith
  | d + 1 => by
    obtain ⟨a, h1, h2, h3, p, h4, h5⟩ := deep_window h0 hz hu huv hv d
    obtain ⟨i, hi⟩ := child_meets h3 (hz.side.regular a) (hz.side.one a) (hz.onto a) (hz.lost a)
      (p1 := max u (Φ.rim z a).lo) (p2 := min v (Φ.rim z a).hi) (lt_min (max_lt h4.1 h5.1 |>.trans h4.2) (max_lt h4.1 h5.1 |>.trans h5.2))
      (le_max_right _ _) (min_le_right _ _)
    obtain ⟨k1, k2, q, k3, k4⟩ := hi (a ++ [i])
    refine ⟨a ++ [i], by simp [h1], ?_, ?_, q, ⟨(le_max_left _ _).trans_lt k3.1, k3.2.trans_le (min_le_left _ _)⟩, ?_⟩ <;> rw [rim_snoc]
    · exact k1.trans h2
    · exact k2
    · exact k4

/-- **Small cells with a listed target are dense along the first rim.** -/
theorem small_window {Φ : FanSpace T Z} {z : Z} (h0 : Φ.start = none) (hz : Fine Φ z) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ (a : List ℕ) (n : ℕ), (Φ.rim z a).birth = [] ∧ Metric.diam (Φ.view z a '' Metric.closedBall 0 1) < ε ∧
      Φ.marks z [] (n + 1) ∈ Ioo u v ∧ Φ.marks z [] (n + 1) ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by
  obtain ⟨N, hN⟩ := ((hz.mesh ε hε).image List.length).bddAbove
  obtain ⟨a, h1, h2, -, p, h3, h4⟩ := deep_window h0 hz hu huv hv (N + 1)
  obtain ⟨n, hn⟩ := hz.side.dense [] (max u (Φ.rim z a).lo) (min v (Φ.rim z a).hi) (hu.trans (le_max_left _ _))
    (lt_min (max_lt h3.1 h4.1 |>.trans h3.2) (max_lt h3.1 h4.1 |>.trans h4.2)) ((min_le_left _ _).trans hv)
  refine ⟨a, n, h2, ?_, ⟨(le_max_left _ _).trans_lt hn.1, hn.2.trans_le (min_le_left _ _)⟩,
    ⟨(le_max_right _ _).trans_lt hn.1, hn.2.trans_le (min_le_right _ _)⟩⟩
  by_contra h8
  have := hN ⟨a, not_lt.1 h8, rfl⟩
  omega

/-- The same for the places on the rim of the disk, counted from its root. -/
theorem small_place {Φ : FanSpace T Z} {z : Z} (h0 : Φ.start = none) (hz : Fine Φ z) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ (a : List ℕ) (n : ℕ), (Φ.rim z a).birth = [] ∧ Metric.diam (Φ.view z a '' Metric.closedBall 0 1) < ε ∧
      placeAt Φ z [] n ∈ Ioo u v ∧ Φ.marks z [] (n + 1) ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by
  have hb : (Φ.rim z []).birth = [] := by change (startRim Φ.start).birth = _; rw [h0]; rfl
  have e : ∀ n, placeAt Φ z [] n = Int.fract (Φ.marks z [] (n + 1) + Φ.marks z [] 0) := fun n => by
    unfold placeAt entryAt
    rw [ite_eq_left (show Φ.Fresh z [] from ⟨hb, fun _ => h0⟩), hb]
  obtain ⟨m0, m1⟩ := hz.side.marks.1 [] 0
  set s := Φ.marks z [] 0 with hs
  by_cases hc : s < v
  · obtain ⟨a, n, h1, h2, h3, h4⟩ := small_window h0 hz (u := max u s - s) (v := v - s) (sub_nonneg.2 (le_max_right _ _))
      (sub_lt_sub_right (max_lt huv hc) _) (by linarith) hε
    refine ⟨a, n, h1, h2, ?_, h4⟩
    have h5 := le_max_left u s
    have h6 : Int.fract (Φ.marks z [] (n + 1) + s) = Φ.marks z [] (n + 1) + s :=
      Int.fract_eq_self.2 ⟨by linarith [(hz.side.marks.1 [] (n + 1)).1], by linarith [h3.2]⟩
    rw [e, h6]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · have hc := not_lt.1 hc
    obtain ⟨a, n, h1, h2, h3, h4⟩ := small_window h0 hz (u := u + 1 - s) (v := v + 1 - s) (by linarith) (by linarith) (by linarith) hε
    refine ⟨a, n, h1, h2, ?_, h4⟩
    have h6 : Int.fract (Φ.marks z [] (n + 1) + s) = Φ.marks z [] (n + 1) + s - 1 := by
      rw [← Int.fract_sub_one]
      exact Int.fract_eq_self.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    rw [e, h6]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

end CriticalFK.P1378
#print axioms CriticalFK.P1378.fine_ae
#print axioms CriticalFK.P1378.small_place
