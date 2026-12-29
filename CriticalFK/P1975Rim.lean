import CriticalFK.S48DefsFan
import CriticalFK.P228Empty
import CriticalFK.P1067
import CriticalFK.P1068Inj

/-! P1975: **one branch, heights and rim.** A negative piece has an interval of the old rim exactly if the side after the jump is lower than all values before it;
and the cut of `S44.Q13_fork` jumps over the height of the second target. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1975
open S07 P228 P933

variable {p : CutSample} {z : ℝ × ℝ}

theorem side_nn (hS : Start p z) (a : S07.Side) (t : ℝ≥0) : 0 ≤ sidePath (branchPath (cutReadout 2 p)) a t := by
  have hR := hS.regular
  by_cases ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 p)).1
  · have := hR.2.2.2.1 t ht
    cases a
    exacts [this.1.le, this.2.le]
  · have := hR.2.2.2.2.2.1 t (not_lt.1 ht)
    cases a
    · exact (congrArg Prod.fst this).ge
    · exact (congrArg Prod.snd this).ge

theorem low_le (hS : Start p z) (a : S07.Side) {s t : ℝ≥0} (hs : s < t) :
    S48.lowest (branchPath (cutReadout 2 p)) a t ≤ sidePath (branchPath (cutReadout 2 p)) a s :=
  csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact side_nn hS a r⟩ ⟨s, hs, rfl⟩

theorem low_left (hS : Start p z) (a : S07.Side) {t : ℝ≥0} (ht : 0 < t) :
    S48.lowest (branchPath (cutReadout 2 p)) a t ≤ sideLeft (branchPath (cutReadout 2 p)) a t := by
  have h1 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine ge_of_tendsto ((P164.coord_cadlag a (branchPath (cutReadout 2 p)).2).tendsto_nhdsLT_leftLim t) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using low_le hS a hs

/-- An untouched height is not above the lowest value. -/
theorem untouched_low (hS : Start p z) {a : S07.Side} {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) < (branchPath (cutReadout 2 p)).1) {h : ℝ}
    (hh : h ∈ Ioo 0 (coordinate a z)) (H : Untouched (branchPath (cutReadout 2 p)) a T (coordinate a z) h) :
    h ≤ S48.lowest (branchPath (cutReadout 2 p)) a T := by
  set v := branchPath (cutReadout 2 p)
  refine le_csInf ⟨_, 0, h0, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have htip := (P142.height_tips (a := a) hS.regular ((ENNReal.coe_lt_coe.2 ht).trans hT)).2
  have hA := after_lt_before (v := v) a ht
  have hA1 : 1 ≤ contourAfter v a t := by
    have h6 := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) t
    have h8 := P142.B_le_A (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) P142.Wc_summable t
    rw [← P142.contourAfter_eq] at h8
    have h7 : (0 : ℝ) ≤ t := t.2
    linarith
  have := H (contourAfter v a t) ⟨((div_lt_one (hS.parent.coordinate_pos a)).2 hh.2).le.trans hA1, hA.le⟩
  rwa [htip] at this

section
variable (hS : Start p z) {k : ℕ} {c : S05.PinchDisk S05.D} (hk : (cutReadout 2 p).exploration.offspring k = some c) (hneg : c.positive = false)
  {a : S07.Side} (hs : c.side = toBool a)
include hS hk hneg hs

/-- The data of the jump. -/
theorem jump_of : IsJump (branchPath (cutReadout 2 p)) (c.time, a) ∧ c.perimeter = |sideJump (branchPath (cutReadout 2 p)) a c.time| ∧
    (c.positive = true ↔ 0 < sideJump (branchPath (cutReadout 2 p)) a c.time) ∧ jumpComponent (cutReadout 2 p) c.time a = some c ∧
    c.perimeter = sideLeft (branchPath (cutReadout 2 p)) a c.time - sidePath (branchPath (cutReadout 2 p)) a c.time := by
  obtain ⟨b, b1, hj, hper, hp, hc⟩ := jump_child hS.matched hk
  obtain rfl : b = a := P230.toBool_inj (b1.trans hs)
  have hn : sideJump (branchPath (cutReadout 2 p)) b c.time < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) hj.2.2
    rw [hp.2 h'] at hneg; exact absurd hneg (by simp)
  refine ⟨hj, hper, hp, hc, ?_⟩
  rw [hper, abs_of_neg hn]; unfold sideJump; ring

/-- Heights in the window are points of the piece. -/
theorem window_point {u : ℝ} (h1 : sidePath (branchPath (cutReadout 2 p)) a c.time < u) (h2 : u < S48.lowest (branchPath (cutReadout 2 p)) a c.time) :
    u ∈ Ioo 0 (coordinate a z) ∧ (parentComponent p.1).point (toBool a) u ∈ frontier (c.chart '' IGBlueprint.D) := by
  obtain ⟨hj, hper, hp, hc, hq⟩ := jump_of hS hk hneg hs
  have l1 := low_left hS a hj.1
  have hu : u ∈ Ioo 0 (coordinate a z) := by
    refine ⟨(side_nn hS a _).trans_lt h1, h2.trans_le ?_⟩
    have := low_le hS a hj.1
    rwa [hS.init a] at this
  refine ⟨hu, ?_⟩
  have hC : Crossing (branchPath (cutReadout 2 p)) a u c.time := ⟨hj, h1, h2.trans_le l1, fun r hr => h2.trans_le (low_le hS a hr)⟩
  have hU : Untouched (branchPath (cutReadout 2 p)) a c.time (coordinate a z) u := fun s hs' =>
    P1067.height_before hS.regular hC (hS.parent.coordinate_pos a) (hS.init a) hs'
  have hm : u - sidePath (branchPath (cutReadout 2 p)) a c.time ∈ Ioo 0 c.perimeter := ⟨by linarith, by rw [hq]; linarith⟩
  have e := (image_eq_point_iff hS hk hneg hj hper hp hc hm hu).2 ⟨rfl, by ring, hU⟩
  rw [frontier_child hS.toGood hk (hS.parent.point_mem a u), ← e]
  exact mem_image_of_mem _ ⟨hm.1.le, hm.2.le⟩

/-- **Old rim on the piece, in heights.** -/
theorem rim_empty : S10.originalTargets p.1.1.2 (S10.childDomain c) = ∅ ↔
    ¬ sidePath (branchPath (cutReadout 2 p)) a c.time < S48.lowest (branchPath (cutReadout 2 p)) a c.time := by
  have P := hS.parent
  have hx := P.source
  constructor
  · intro he h
    obtain ⟨m, h1, h2⟩ := exists_between h
    obtain ⟨m', h3, h4⟩ := exists_between h2
    have hin : ∀ u ∈ Icc m m', u ∈ Ioo 0 (coordinate a z) ∧ (parentComponent p.1).point (toBool a) u ∈ frontier (c.chart '' IGBlueprint.D) :=
      fun u hu => window_point hS hk hneg hs (h1.trans_le hu.1) (hu.2.trans_lt h4)
    obtain ⟨l, r, -, hlr, hcar⟩ := arc_interval hx (f := fun h => (parentComponent p.1).point (toBool a) h) h3 (P.point_cont a).continuousOn
      (fun h _ => P.point_mem a h) (fun h hh => P.point_ne_source a (hin h hh).1)
      ((P.point_inj a).mono (show Icc m m' ⊆ Ioo 0 (z.1 + z.2) from fun h hh => ⟨(hin h hh).1.1, (hin h hh).1.2.trans (P.coordinate_lt a)⟩))
    have k1 := P91.turn_mem p.1.1.2 l
    have k2 := P91.turn_mem p.1.1.2 r
    obtain ⟨t, ht⟩ := exists_between hlr
    have : S04.circleFrom p.1.1.2 t ∈ S10.originalTargets p.1.1.2 (S10.childDomain c) := by
      refine ⟨_, _, k1.1, hlr, k2.2.le, ⟨t, ht, rfl⟩, ?_⟩
      rintro _ ⟨s, hs', rfl⟩
      have hc : S04.circleFrom p.1.1.2 s ∈ S04.boundaryCircle := P91.circleFrom_mem hx s
      have e := P91.turn_circleFrom hx (u := s) ⟨k1.1.trans hs'.1.le, hs'.2.trans k2.2⟩
      obtain ⟨h, hh, e'⟩ := (hcar _ hc).1 (by rw [e]; exact hs')
      rw [e']
      exact (hin h ⟨hh.1.le, hh.2.le⟩).2
    rw [he] at this; exact this
  · intro h
    by_contra hne
    obtain ⟨w, α, β, hα, hαβ, hβ, -, hsub⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨hj, hper, hp, hc, hq⟩ := jump_of hS hk hneg hs
    have hJ := (hS.jumps k c hk).1
    have hinf : (Ioo α β).Infinite := Ioo_infinite hαβ
    obtain ⟨t, ht, hbad⟩ := hinf.exists_notMem_finite (toFinite ({S04.turn p.1.1.2 (c.image 0), S04.turn p.1.1.2 p.1.2} : Set ℝ))
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hbad
    have e := P91.turn_circleFrom hx (u := t) ⟨hα.trans ht.1.le, ht.2.trans_le hβ⟩
    set y := S04.circleFrom p.1.1.2 t
    have hy : y ∈ S04.boundaryCircle := P91.circleFrom_mem hx t
    have n1 : y ≠ c.image 0 := fun h' => hbad.1 (by rw [← h', e])
    have n2 : y ≠ p.1.2 := fun h' => hbad.2 (by rw [← h', e])
    have n3 : y ≠ p.1.1.2 := fun h' => by
      have h1 : S04.turn p.1.1.2 p.1.1.2 = 0 := by simp [S04.turn, div_self (P91.circle_ne hx)]
      rw [h', h1] at e; linarith [ht.1]
    obtain ⟨q, hq', e1⟩ := (frontier_child hS.toGood hk hy).1 (hsub ⟨t, ht, rfl⟩)
    have q0 : 0 < q := lt_of_le_of_ne hq'.1 fun h' => n1 (by rw [← e1, ← h'])
    have q1 : q < c.perimeter := lt_of_le_of_ne hq'.2 fun h' => n1 (by rw [← e1, h', hJ.2.2.1])
    obtain ⟨a', u, hu, e2⟩ := P.exists_height hy n3 n2
    obtain ⟨rfl, e3, hU⟩ := (image_eq_point_iff hS hk hneg hj hper hp hc ⟨q0, q1⟩ hu).1 (e1.trans e2.symm)
    exact h (lt_of_lt_of_le (by linarith) (untouched_low hS hj.1 hj.2.1 hu hU))
end

/-- **The cut of the fork** jumps over the height of the second target. -/
theorem cross_of_fork {d : S05.MarkedD} {J : Fld dWin} (hS : Start (S44.signedSample 0 (d,J)) z) {a : S07.Side} {u : ℝ} (hu : u ∈ Ioo 0 (coordinate a z))
    (hF : P474.ForkAtMarks 0 (d.1.2,d.2,(parentComponent d).point (toBool a) u) J) : ∃ t, IsJump (branchPath (S44.branchInField d 0 J)) (t,a) ∧
      sidePath (branchPath (S44.branchInField d 0 J)) a t < u ∧ u ≤ S48.lowest (branchPath (S44.branchInField d 0 J)) a t := by
  have P : Parent d z := hS.parent
  obtain ⟨n, f₀, hf₀, hpos, -, start, -, hcont⟩ := hF
  obtain ⟨hcut, hindex, rfl⟩ := P100.raw_iff.1 hf₀
  let g := S44.geo 0 d.1.2 d.2 J
  have hf : S05.rawCut 2 d g n = some (P100.recd 2 d g (S05.rationalPoint n)) := P100.raw_iff.2 ⟨hcut, hindex, rfl⟩
  set c := S05.pinchChild 2 d g (P100.recd 2 d g (S05.rationalPoint n)) with hc
  have hk : (cutReadout 2 (S44.signedSample 0 (d,J))).exploration.offspring n = some c := by
    show (S05.rawCut 2 d g n).map (S05.pinchChild 2 d g) = some c
    rw [hf]; rfl
  have hneg : c.positive = false := hpos
  obtain ⟨⟨m1, m2, m3⟩, hq, -⟩ := hcont
  obtain ⟨b, b1, hj, hper, hp, hcomp⟩ := jump_child hS.matched hk
  obtain ⟨hC, -⟩ := child_spec hS.toGood hk
  have hJ := (hS.jumps n c hk).1
  have hinj := P1068.chart_injOn hS.marks ⟨hS.tame, hS.start⟩ hk hJ (circleGood_of_length (hS.child n c hk))
  set y := (parentComponent d).point (toBool a) u
  have hy : y ∈ S04.boundaryCircle := P.point_mem a u
  set q := S05.primePreimage (P100.recd 2 (S07.geometricMarks d.1.2 d.2) (S44.geo 0 d.1.2 d.2 J) (S05.rationalPoint n)).chart y
  have hq' : c.chart q = y := hq
  have hcl : y ∈ closure (c.chart '' IGBlueprint.D) := by
    rw [show c.chart '' IGBlueprint.D = _ from hC.bij.image_eq, ← hC.img]
    exact ⟨q, mem_closedBall_zero_iff.2 (le_of_eq m2), hq'⟩
  have hin : c.chart '' IGBlueprint.D ⊆ IGBlueprint.D :=
    (P149.offspring_inside_parent hk ⟨hC.cont, hC.diff, hC.bij.injOn⟩).1
  rw [closure_child hS.toGood hk] at hcl
  have hoff : y ∉ c.chart '' IGBlueprint.D := fun h => by
    have : ‖y‖ < 1 := mem_ball_zero_iff.1 (hin h)
    rw [show ‖y‖ = 1 from hy] at this; exact lt_irrefl _ this
  obtain ⟨s, hs, es⟩ := hcl.resolve_left hoff
  have h0 : c.image 0 ≠ y := fun h => by
    have e : c.prime 0 = c.disk.2 := by
      rw [P474.offspring_prime hk]; simp [P114.label_zero]
    have h1 : c.chart c.disk.2 = c.chart q := by rw [hq', ← h, ← e]; rfl
    exact m3 (hinj m1 m2 h1)
  have s0 : 0 < s := lt_of_le_of_ne hs.1 fun h' => h0 (by rw [h', es])
  have s1 : s < c.perimeter := lt_of_le_of_ne hs.2 fun h' => h0 (by rw [hJ.2.2.1, ← h', es])
  obtain ⟨rfl, e3, hU⟩ := (image_eq_point_iff hS hk hneg hj hper hp hcomp ⟨s0, s1⟩ hu).1 es
  exact ⟨c.time, hj, lt_of_lt_of_eq (lt_add_of_pos_right _ s0) e3.symm, untouched_low hS hj.1 hj.2.1 hu hU⟩

end CriticalFK.P1975
