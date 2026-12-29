import CriticalFK.P1991Clock
import CriticalFK.P230Count
import CriticalFK.P488Jumps

/-! P2057, part 1: **the clock of ONE branch**, without probability. A branch with matched jumps, finite life and an injective trunk, in which every cut is followed at once by further cuts, stops at each
cut, and the times of its cuts are dense (`stops`, `dense`). The clock is a limit of counts (`S05.recoveredClock`) which is junk where the counts do not converge; since the trunk is injective, its
proper values are dense, and the counts are monotone; so they converge at every cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2057
open S05
open S07 (branchPath sideJump IsJump toBool MatchedJumps cutReadout Side)
open P1991 (qt)

variable {d : MarkedD} {g : Geometry}

/-- The hypotheses on one branch. -/
structure Rich (d : MarkedD) (g : Geometry) : Prop where
  matched : MatchedJumps (cutReadout 2 (d,g))
  dies : duration 2 d g < ⊤
  inj : InjOn (completeAt 2 d g) {u : ℝ≥0 | (u : ℝ≥0∞) < duration 2 d g}
  more : ∀ n x, rawCut 2 d g n = some x → ∀ s, x.time < s → ∃ m y, rawCut 2 d g m = some y ∧ x.time < y.time ∧ y.time < s

/-- The counts whose limit is the clock. -/
def cnt (d : MarkedD) (g : Geometry) (s : ℝ≥0) (n : ℕ) : ℝ := positiveCount (rawCut 2 d g) 0 s ((1 / 2 : ℝ) ^ n) / countRate 2 ((1 / 2 : ℝ) ^ n)

/-- The counts converge. -/
def Conv (d : MarkedD) (g : Geometry) (s : ℝ≥0) : Prop := ∃ l, Tendsto (cnt d g s) atTop (𝓝 l)

/-- The value of the clock where the counts do not converge. -/
def junk (d : MarkedD) (g : Geometry) : ℝ := if h : ∃ s, ¬Conv d g s then quantumClock 2 d g h.choose else 0

theorem clock_junk {s : ℝ≥0} (h : ¬Conv d g s) : quantumClock 2 d g s = junk d g := by
  have hx : ∃ s, ¬Conv d g s := ⟨s, h⟩
  rw [junk, dite_eq_left hx]
  exact P230.limUnder_junk h hx.choose_spec

theorem Conv.lim {s : ℝ≥0} (h : Conv d g s) : Tendsto (cnt d g s) atTop (𝓝 (quantumClock 2 d g s)) := tendsto_nhds_limUnder h

theorem rate_pos (n : ℕ) : 0 < countRate 2 ((1 / 2 : ℝ) ^ n) := by rw [P230.rate_two]; positivity

theorem cnt_nonneg (s : ℝ≥0) (n : ℕ) : 0 ≤ cnt d g s n := div_nonneg (Nat.cast_nonneg _) (rate_pos n).le

namespace Rich
variable (h : Rich d g)
include h

theorem jump {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : ∃ a, toBool a = x.side ∧ IsJump (branchPath (cutReadout 2 (d,g))) (qt d g x,a) ∧
    x.perimeter = |sideJump (branchPath (cutReadout 2 (d,g))) a (qt d g x)| := by
  obtain ⟨a, h1, h2, h3, -⟩ := h.matched.1 n _ (P1991.child_of rfl hx)
  exact ⟨a, h1, h2, h3⟩

theorem qt_lt {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : 0 < qt d g x ∧ (qt d g x : ℝ≥0∞) < duration 2 d g := by
  obtain ⟨a, -, h2, -⟩ := h.jump hx
  exact ⟨h2.1, h2.2.1⟩

/-- A cut is known from its quantum time and its side. -/
theorem same {n m : ℕ} {x y : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hy : rawCut 2 d g m = some y) (hq : qt d g x = qt d g y) (hs : x.side = y.side) : n = m := by
  obtain ⟨a, h1, h2, -⟩ := h.jump hx
  exact (h.matched.2 _ h2).unique ⟨_, P1991.child_of rfl hx, rfl, h1.symm⟩ ⟨_, P1991.child_of rfl hy, hq.symm, hs.symm.trans h1.symm⟩

theorem finite (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {n | ∃ x, rawCut 2 d g n = some x ∧ x.positive = true ∧ InWindow 0 s ε (2 * ε) x}.Finite := by
  let r : PinchDisk S05.D → ℝ≥0 × Side := fun x => (qt d g x,if x.side then .right else .left)
  have ht : ∀ x : PinchDisk S05.D, toBool (if x.side then Side.right else Side.left) = x.side := fun x => by cases x.side <;> rfl
  refine Finite.of_finite_image (f := fun n => (rawCut 2 d g n).map r) (((P488.big_finite (branchPath (cutReadout 2 (d,g))) (duration 2 d g).toNNReal hε).image some).subset ?_) ?_
  · rintro _ ⟨n, ⟨x, hx, -, -, h3⟩, rfl⟩
    obtain ⟨a, h4, h5, h6⟩ := h.jump hx
    refine ⟨r x, ⟨h5.1, ?_, ?_⟩, by simp [hx]⟩
    · exact ENNReal.le_toNNReal_of_coe_le (h.qt_lt hx).2.le h.dies.ne
    · have e : (r x).2 = a := P1991.toBool_inj ((ht x).trans h4.symm)
      rw [e]
      show ε ≤ |sideJump _ a (qt d g x)|
      rw [← h6]; exact h3.1.le
  · rintro n ⟨x, hx, -⟩ m ⟨y, hy, -⟩ e
    simp only [hx, hy, Option.map_some, Option.some.injEq] at e
    refine h.same hx hy (congrArg Prod.fst e) ?_
    rw [← ht x, ← ht y]
    exact congrArg toBool (congrArg Prod.snd e)

theorem cnt_mono {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : cnt d g s n ≤ cnt d g t n := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (ncard_le_ncard ?_ (h.finite t (by positivity)))) (rate_pos n).le
  rintro m ⟨x, h1, h2, h3, h4⟩
  exact ⟨x, h1, h2, ⟨h3.1, h3.2.trans hst⟩, h4⟩

theorem clock_mono {s t : ℝ≥0} (hs : Conv d g s) (ht : Conv d g t) (hst : s ≤ t) : quantumClock 2 d g s ≤ quantumClock 2 d g t :=
  le_of_tendsto_of_tendsto' hs.lim ht.lim (h.cnt_mono hst)

omit h in
theorem _root_.CriticalFK.P2057.clock_nonneg {s : ℝ≥0} (hs : Conv d g s) : 0 ≤ quantumClock 2 d g s := ge_of_tendsto' hs.lim (cnt_nonneg s)

theorem clock_le (s : ℝ≥0) : quantumClock 2 d g s ≤ (duration 2 d g).toReal := by
  refine (Real.le_coe_toNNReal _).trans ?_
  exact NNReal.coe_le_coe.2 (ENNReal.le_toNNReal_of_coe_le (le_iSup (fun s => ENNReal.ofReal (quantumClock 2 d g s)) s) h.dies.ne)

omit h in
theorem _root_.CriticalFK.P2057.reach {u : ℝ≥0} (hu : (u : ℝ≥0∞) < duration 2 d g) : {s | (u : ℝ) < quantumClock 2 d g s}.Nonempty := by
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hu
  rw [← ENNReal.ofReal_coe_nnreal] at hs
  exact ⟨s, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).1 hs⟩

/-- **The clock takes values everywhere.** -/
theorem value {u v : ℝ≥0} (huv : u < v) (hv : (v : ℝ≥0∞) < duration 2 d g) : ∃ s, (u : ℝ) < quantumClock 2 d g s ∧ quantumClock 2 d g s ≤ v := by
  have hu : (u : ℝ≥0∞) < duration 2 d g := (ENNReal.coe_lt_coe.2 huv).trans hv
  have h1 : completeAt 2 d g u ≤ completeAt 2 d g v :=
    csInf_le_csInf (OrderBot.bddBelow _) (reach hv) fun s hs => lt_trans (NNReal.coe_lt_coe.2 huv) hs
  have h2 : completeAt 2 d g u < completeAt 2 d g v := lt_of_le_of_ne h1 fun e => huv.ne (h.inj hu hv e)
  obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt (reach hu) h2
  exact ⟨s, hs, not_lt.1 fun k => absurd (csInf_le (OrderBot.bddBelow _) (show s ∈ {s | (v : ℝ) < quantumClock 2 d g s} from k)) (not_le.2 hlt)⟩

/-- **The proper values of the clock are dense.** -/
theorem proper {u v : ℝ≥0} (huv : u < v) (hv : (v : ℝ≥0∞) < duration 2 d g) : ∃ s, Conv d g s ∧ (u : ℝ) < quantumClock 2 d g s ∧ quantumClock 2 d g s ≤ v := by
  obtain ⟨m, h1, h2⟩ := exists_between huv
  obtain ⟨s, s1, s2⟩ := h.value h1 ((ENNReal.coe_lt_coe.2 h2).trans hv)
  obtain ⟨t, t1, t2⟩ := h.value h2 hv
  by_cases hs : Conv d g s
  · exact ⟨s, hs, s1, s2.trans (NNReal.coe_le_coe.2 h2.le)⟩
  · refine ⟨t, by_contra fun ht => ?_, (NNReal.coe_lt_coe.2 h1).trans t1, t2⟩
    rw [clock_junk hs] at s2; rw [clock_junk ht] at t1
    exact absurd t1 (not_lt.2 s2)

/-- Right after a cut there is one whose quantum time is not a given number. -/
theorem other {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (e : ℝ≥0) {s : ℝ≥0} (hs : x.time < s) :
    ∃ m y, rawCut 2 d g m = some y ∧ x.time < y.time ∧ y.time < s ∧ qt d g y ≠ e := by
  obtain ⟨m₁, y₁, a1, a2, a3⟩ := h.more n x hx s hs
  obtain ⟨m₂, y₂, b1, b2, b3⟩ := h.more n x hx _ a2
  obtain ⟨m₃, y₃, c1, c2, c3⟩ := h.more n x hx _ b2
  by_contra k
  push Not at k
  have q1 := k _ _ a1 a2 a3
  have q2 := k _ _ b1 b2 (b3.trans a3)
  have q3 := k _ _ c1 c2 (c3.trans (b3.trans a3))
  have ne : ∀ {i j : ℕ} {y z : PinchDisk S05.D}, rawCut 2 d g i = some y → rawCut 2 d g j = some z → qt d g y = e → qt d g z = e → y.time < z.time → y.side ≠ z.side :=
    fun {i j y z} hy hz e1 e2 hlt hs => by
      have := h.same hy hz (e1.trans e2.symm) hs
      subst this
      rw [hy] at hz
      cases hz
      exact lt_irrefl _ hlt
  have d1 := ne b1 a1 q2 q1 b3
  have d2 := ne c1 b1 q3 q2 c3
  have d3 := ne c1 a1 q3 q1 (c3.trans b3)
  revert d1 d2 d3
  generalize y₁.side = i
  generalize y₂.side = j
  generalize y₃.side = l
  revert i j l; decide

/-- **The counts converge below a proper value of the clock.** -/
theorem conv_below {s t : ℝ≥0} (ht : Conv d g t) (hst : s ≤ t) (hL : quantumClock 2 d g t < (duration 2 d g).toReal) : Conv d g s := by
  have up : IsBoundedUnder (· ≤ ·) atTop (cnt d g s) := ht.lim.isBoundedUnder_le.mono_le (Eventually.of_forall (h.cnt_mono hst))
  refine tendsto_of_no_upcrossings dense_univ ?_ up (isBoundedUnder_of ⟨0, cnt_nonneg s⟩)
  rintro α - β - hαβ ⟨h1, h2⟩
  have hα : 0 < α := by obtain ⟨n, hn⟩ := h1.exists; exact (cnt_nonneg s n).trans_lt hn
  have hβ : β ≤ quantumClock 2 d g t := by
    by_contra k
    obtain ⟨n, h3, h4⟩ := (h2.and_eventually (ht.lim.eventually_lt_const (not_le.1 k))).exists
    exact absurd (h3.trans_le (h.cnt_mono hst n)) h4.asymm
  have hm : (α + β) / 2 < β := by linarith
  obtain ⟨r, hr, r1, r2⟩ := h.proper (u := α.toNNReal) (v := ((α + β) / 2).toNNReal) ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith)) (by
    rw [← ENNReal.coe_toNNReal h.dies.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith)]
    exact hm.trans (hβ.trans_lt hL))
  rw [Real.coe_toNNReal _ hα.le] at r1
  rw [Real.coe_toNNReal _ (by linarith)] at r2
  rcases le_total r s with k | k
  · obtain ⟨n, h3, h4⟩ := (h1.and_eventually (hr.lim.eventually_const_lt r1)).exists
    exact absurd (h4.trans_le (h.cnt_mono k n)) h3.asymm
  · obtain ⟨n, h3, h4⟩ := (h2.and_eventually (hr.lim.eventually_lt_const (r2.trans_lt hm))).exists
    exact absurd (h3.trans_le (h.cnt_mono k n)) h4.asymm

theorem coe_qt {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : (qt d g x : ℝ) = quantumClock 2 d g x.time :=
  Real.coe_toNNReal _ (Real.toNNReal_pos.1 (h.qt_lt hx).1).le

theorem clock_lt {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : quantumClock 2 d g x.time < (duration 2 d g).toReal := by
  rw [← h.coe_qt hx]
  exact NNReal.coe_lt_coe.2 (by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h.dies.ne]; exact (h.qt_lt hx).2)

/-- **The counts converge at every cut.** -/
theorem conv {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : Conv d g x.time := by
  obtain ⟨m, y, y1, y2, -, y4⟩ := h.other hx (junk d g).toNNReal (lt_add_one x.time)
  have hy : Conv d g y.time := by_contra fun k => y4 (congrArg Real.toNNReal (clock_junk k))
  exact h.conv_below hy y2.le (h.clock_lt y1)

/-- **The graph stops at each cut.** -/
theorem stops {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : completeAt 2 d g (qt d g x) = x.time := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_) (le_csInf (reach (h.qt_lt hx).2) fun s hs => ?_)
  · obtain ⟨m, y, y1, y2, y3, y4⟩ := h.other hx (qt d g x) hs
    refine (csInf_le (OrderBot.bddBelow _) ?_).trans y3.le
    show (qt d g x : ℝ) < quantumClock 2 d g y.time
    rw [← h.coe_qt y1]
    refine NNReal.coe_lt_coe.2 (lt_of_le_of_ne ?_ y4.symm)
    rw [← NNReal.coe_le_coe, h.coe_qt hx, h.coe_qt y1]
    exact h.clock_mono (h.conv hx) (h.conv y1) y2.le
  · by_contra k
    have hs' : (qt d g x : ℝ) < quantumClock 2 d g s := hs
    rw [h.coe_qt hx] at hs'
    have k' := (not_le.1 k).le
    exact absurd hs' (not_lt.2 (h.clock_mono (h.conv_below (h.conv hx) k' (h.clock_lt hx)) (h.conv hx) k'))

/-- **The times of the cuts are dense.** -/
theorem dense {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < duration 2 d g) : ∃ n x, rawCut 2 d g n = some x ∧ qt d g x ∈ Ioo s t := by
  obtain ⟨m, h1, h2⟩ := exists_between hst
  obtain ⟨v, h3, h4⟩ := exists_between h2
  obtain ⟨r₁, a1, a2, a3⟩ := h.proper h1 ((ENNReal.coe_lt_coe.2 h2).trans ht)
  obtain ⟨r₂, b1, b2, b3⟩ := h.proper h3 ((ENNReal.coe_lt_coe.2 h4).trans ht)
  have hr : r₁ < r₂ := by
    by_contra k
    exact absurd (h.clock_mono b1 a1 (not_lt.1 k)) (not_le.2 (a3.trans_lt b2))
  by_cases k : ∃ n x, rawCut 2 d g n = some x ∧ x.time ∈ Ioc r₁ r₂
  · obtain ⟨n, x, hx, c1, c2⟩ := k
    refine ⟨n, x, hx, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, h.coe_qt hx]; exact a2.trans_le (h.clock_mono a1 (h.conv hx) c1.le)
    · rw [← NNReal.coe_lt_coe, h.coe_qt hx]; exact ((h.clock_mono (h.conv hx) b1 c2).trans b3).trans_lt (NNReal.coe_lt_coe.2 h4)
  · push Not at k
    have e : cnt d g r₁ = cnt d g r₂ := by
      funext n
      unfold cnt positiveCount
      congr 3
      ext i
      constructor
      · rintro ⟨x, x1, x2, x3, x4⟩; exact ⟨x, x1, x2, ⟨x3.1, x3.2.trans hr.le⟩, x4⟩
      · rintro ⟨x, x1, x2, x3, x4⟩
        exact ⟨x, x1, x2, ⟨x3.1, not_lt.1 fun k' => k i x x1 ⟨k', x3.2⟩⟩, x4⟩
    have := tendsto_nhds_unique a1.lim (e ▸ b1.lim)
    exact absurd (this ▸ a3) (not_le.2 b2)

end Rich
end CriticalFK.P2057
#print axioms CriticalFK.P2057.Rich.dense
