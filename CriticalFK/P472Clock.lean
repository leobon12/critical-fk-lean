import CriticalFK.P472Rec
import CriticalFK.P142Enumeration

/-! P472, part 12: **the quantum clock** of one sample with matched jumps and an intrinsic clock: it is continuous and increasing, constant exactly
where the trunk clock is, and the inverse clock at the quantum time of a cut is the time of the cut. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open CriticalFK.S05 S44 S07
open P230 (cnt recov born born_mono cnt_le cnt_le_add rate_two posi rawT size qT posi_jump jump_posi big big_count raw_fields clock_eq toBool_inj)

variable {h : HField} {g : Geometry} {d : S05.MarkedD}

/-- The two counts of positive jumps agree. -/
theorem count_match (v : CornerPath) (a : S07.Side) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    S07.positiveCount v a ε t = S11.positiveJumpCount v a 0 t ε ∅ := by
  have hE := P142.isJumpEnumeration.2 v
  unfold S07.positiveCount S11.positiveJumpCount
  congr 1
  refine BijOn.ncard_eq (f := fun n => ((jumpEnumeration v n).getD (0, a)).1) ⟨?_, ?_, ?_⟩
  · rintro n ⟨j, hj, ha, ht, hz⟩
    have h1 := (hE.1 j).2 ⟨n, hj⟩
    simp only [hj, Option.getD_some]
    exact ⟨⟨h1.1, ht⟩, h1.2.1, hz, Finset.notMem_empty _⟩
  · rintro n ⟨j, hj, ha, -, -⟩ m ⟨k, hk, hb, -, -⟩ e
    simp only [hj, hk, Option.getD_some] at e
    have : j = k := Prod.ext e (ha.trans hb.symm)
    exact hE.2 n m j hj (this ▸ hk)
  · rintro u ⟨⟨h0, ht⟩, hu, hz, -⟩
    obtain ⟨n, hn⟩ := (hE.1 (u, a)).1 ⟨h0, hu, (hε.trans hz).ne'⟩
    exact ⟨n, ⟨(u, a), hn, rfl, ht, hz⟩, by simp only [hn, Option.getD_some]⟩

theorem fd_two : Tendsto (fun ε : ℝ => 2 * ε) Fd Fd := by
  have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m - 1)) atTop Fd := tendsto_map.comp (tendsto_sub_atTop_nat 1)
  refine tendsto_map'_iff.2 (h1.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Function.comp, Nat.add_sub_cancel_left, pow_add, pow_one]
  ring

/-- Counts of the positive cuts up to a quantum time. -/
theorem window_dy (hM : MatchedJumps (cutReadout 2 (d, g))) (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < duration 2 d g) :
    Tendsto (fun ε => 2 * ε * cnt (size d g) {n | n ∈ posi d g ∧ qT d g n ≤ t} ε) Fd (𝓝 (t : ℝ)) := by
  have h0 : ∀ a, Tendsto (fun ε => 2 * ε * S11.positiveJumpCount (branchPath (cutReadout 2 (d, g))) a 0 t ε ∅) Fd (𝓝 (t : ℝ)) := by
    intro a
    refine tendsto_map'_iff.2 (Metric.tendsto_nhds.2 fun η hη => ?_)
    filter_upwards [(hI t ht a).2 η hη] with n hn
    have := hn t le_rfl
    rw [count_match _ _ _ (by positivity)] at this
    exact this
  have h1 : Tendsto (fun ε => ε * S11.bothPositiveCount (branchPath (cutReadout 2 (d, g))) 0 t ε ∅) Fd (𝓝 (t : ℝ)) := by
    have := ((h0 S07.Side.left).add (h0 S07.Side.right)).div_const 2
    rw [show ((t : ℝ) + t) / 2 = t by ring] at this
    refine this.congr fun ε => ?_
    unfold S11.bothPositiveCount; ring
  have h3 := (h1.const_mul 2).sub (h1.comp fd_two)
  rw [show 2 * (t : ℝ) - t = t by ring] at h3
  refine h3.congr' ?_
  filter_upwards [fd_pos] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨f1, e1⟩ := big_count hM t hε'
  obtain ⟨f2, e2⟩ := big_count hM t (mul_pos two_pos hε')
  have hsub : big d g t (2 * ε) ⊆ big d g t ε := fun n hn => ⟨hn.1, hn.2.1, lt_of_le_of_lt (by linarith) hn.2.2⟩
  have e3 : {n | n ∈ {n | n ∈ posi d g ∧ qT d g n ≤ t} ∧ size d g n ∈ Ioc ε (2 * ε)} = big d g t ε \ big d g t (2 * ε) := by
    ext n
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, fun k => k.2.2.not_ge h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h2⟩, h3, not_lt.1 fun k => h4 ⟨h1, h2, k⟩⟩
  unfold cnt
  rw [e3, ncard_sdiff hsub f2, Nat.cast_sub (ncard_le_ncard hsub f1), Function.comp, ← e1, ← e2]
  ring

/-- One sample with all that is used of the lengths. -/
structure Smp (h : HField) (d : S05.MarkedD) (g : Geometry) : Prop where
  crit : Crit h g
  marks : P112.Marks d
  matched : MatchedJumps (cutReadout 2 (d, g))
  corner : CornerRegular (branchPath (cutReadout 2 (d, g)))
  clock : IntrinsicClock (branchPath (cutReadout 2 (d, g)))

namespace Smp
variable (S : Smp h d g)
include S

/-- **One cut at one quantum time.** -/
theorem one {n m : ℕ} {x y : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hy : rawCut 2 d g m = some y)
    (e : quantumClock 2 d g x.time = quantumClock 2 d g y.time) : n = m := by
  have e1 : (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
  have e2 : (cutReadout 2 (d, g)).exploration.offspring m = some (pinchChild 2 d g y) := by
    show (rawCut 2 d g m).map _ = _; rw [hy]; rfl
  obtain ⟨a, a1, a2, -⟩ := S.matched.1 n _ e1
  obtain ⟨b, b1, b2, -⟩ := S.matched.1 m _ e2
  have et : (pinchChild 2 d g x).time = (pinchChild 2 d g y).time := congrArg Real.toNNReal e
  have hab : a = b := by
    by_contra k
    have h3 := S.corner.2.2.2.2.2.2 (pinchChild 2 d g x).time
    have a3 := a2.2.2
    have b3 := b2.2.2
    rw [← et] at b3
    dsimp only at a3 b3
    cases a <;> cases b
    · exact k rfl
    · exact h3.elim a3 b3
    · exact h3.elim b3 a3
    · exact k rfl
  subst hab
  exact (S.matched.2 _ a2).unique ⟨_, e1, rfl, a1.symm⟩ ⟨_, e2, et.symm, b1.symm⟩

/-- All cuts come before the end. -/
theorem alive {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    0 < (quantumClock 2 d g x.time).toNNReal ∧ ((quantumClock 2 d g x.time).toNNReal : ℝ≥0∞) < duration 2 d g := by
  have e1 : (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
  obtain ⟨a, -, a2, -⟩ := S.matched.1 n _ e1
  exact ⟨a2.1, a2.2.1⟩

/-- The end of a tour is the time of a cut. -/
theorem tour_cut {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b) :
    ∃ m ∈ posi d g, rawT d g m = b := by
  obtain ⟨m, x, hx, h1, h2, -⟩ := S.crit.loop_raw 2 S.marks hn e T
  exact ⟨m, ⟨x, hx, h2⟩, (raw_fields hx).2.1.symm.trans h1⟩

omit S in
theorem cut_tour (C : Crit h g) {m : ℕ} (hm : m ∈ posi d g) : ∃ n j a, Met h n ∧ g.excursion j = some (a, rawT d g m) ∧ Tours h g n a (rawT d g m) := by
  obtain ⟨x, hx, hp⟩ := hm
  obtain ⟨j, a, hj⟩ := Crit.raw_end hx hp
  rw [(raw_fields hx).2.1] at hj
  obtain ⟨n, hn, T⟩ := C.tour.tours j a _ hj
  exact ⟨n, j, a, hn, hj, T⟩

omit S in
/-- Between two values of the trunk clock there is a tour. -/
theorem tour_between (C : Crit h g) {u v : ℝ≥0} (huv : u < v) : ∃ n j a b, Met h n ∧ g.excursion j = some (a, b) ∧ Tours h g n a b ∧
    u < contact h n ∧ contact h n < v ∧ g.clock b = contact h n := by
  obtain ⟨n, hn, h1, h2⟩ := C.dense u v huv
  obtain ⟨j, ⟨a, b, e, T⟩, -⟩ := C.tour.all n hn
  exact ⟨n, j, a, b, hn, e, T, h1, h2, T.still b ⟨T.lt.le, le_rfl⟩⟩

theorem late (s : ℝ≥0) : ∃ n ∈ posi d g, s < rawT d g n := by
  obtain ⟨n, j, a, b, hn, e, T, h1, -, h3⟩ := tour_between S.crit (show g.clock s < g.clock s + 1 from lt_add_one _)
  obtain ⟨m, hm, hb⟩ := S.tour_cut hn e T
  refine ⟨m, hm, hb ▸ ?_⟩
  by_contra k
  exact absurd (S.crit.tour.clock.2.1 (not_lt.1 k)) (not_le.2 (h3 ▸ h1))

/-- **The count at every raw time.** -/
theorem tend (s : ℝ≥0) : Tendsto (fun ε => 2 * ε * cnt (size d g) (born (posi d g) (rawT d g) s) ε) Fd (𝓝 (quantumClock 2 d g s)) := by
  rw [clock_eq]
  refine raw_clock_dy (q := qT d g) (ζ := duration 2 d g) (fun n _ => by rw [qT, clock_eq]) (fun n hn => ?_) (fun n hn => ?_) (fun t => ?_)
    (fun t ht => window_dy S.matched S.clock ht) S.late s
  · obtain ⟨x, hx, -⟩ := hn
    have := (S.alive hx).1; rwa [(raw_fields hx).2.1] at this
  · obtain ⟨x, hx, -⟩ := hn
    have := (S.alive hx).2; rwa [(raw_fields hx).2.1] at this
  · refine Set.Subsingleton.finite ?_
    rintro n ⟨hn, h1⟩ m ⟨hm, h2⟩
    obtain ⟨-, c, hc, ht, hs, hj, -⟩ := posi_jump S.matched hn
    obtain ⟨-, e, he, ht', hs', hj', -⟩ := posi_jump S.matched hm
    obtain ⟨x, hx, -⟩ := hn
    obtain ⟨y, hy, -⟩ := hm
    have p1 := (S.alive hx).1
    have p2 := (S.alive hy).1
    refine S.one hx hy ?_
    have h3 : (quantumClock 2 d g x.time).toNNReal = (quantumClock 2 d g y.time).toNNReal := by
      rw [(raw_fields hx).2.1, (raw_fields hy).2.1]; exact h1.trans h2.symm
    rw [← Real.coe_toNNReal _ (Real.toNNReal_pos.1 p1).le, h3, Real.coe_toNNReal _ (Real.toNNReal_pos.1 p2).le]

theorem q_pos {n : ℕ} (hn : n ∈ posi d g) : 0 < quantumClock 2 d g (rawT d g n) := by
  obtain ⟨x, hx, -⟩ := hn
  have := (S.alive hx).1
  rw [(raw_fields hx).2.1] at this
  exact Real.toNNReal_pos.1 this

theorem q_lt {n : ℕ} (hn : n ∈ posi d g) : ((quantumClock 2 d g (rawT d g n)).toNNReal : ℝ≥0∞) < duration 2 d g := by
  obtain ⟨x, hx, -⟩ := hn
  have := (S.alive hx).2
  rwa [(raw_fields hx).2.1] at this

theorem mono : Monotone (quantumClock 2 d g) := by
  intro s s' hs
  obtain ⟨n, hn, hl⟩ := S.late s'
  refine le_of_tendsto_of_tendsto (S.tend s) (S.tend s') ?_
  filter_upwards [finite_dy (S.q_pos hn) (S.tend _), fd_pos] with ε h1 h2
  have h2' : (0 : ℝ) < ε := h2
  refine mul_le_mul_of_nonneg_left (cnt_le (born_mono hs) (h1.subset fun k hk => ⟨born_mono hl.le hk.1, hk.2⟩)) (by positivity)

theorem nonneg (s : ℝ≥0) : 0 ≤ quantumClock 2 d g s := by rw [← P114.clock_zero 2 d g]; exact S.mono zero_le

theorem coe (s : ℝ≥0) : ((quantumClock 2 d g s).toNNReal : ℝ) = quantumClock 2 d g s := Real.coe_toNNReal _ (S.nonneg s)

theorem lt_dur (s : ℝ≥0) : ((quantumClock 2 d g s).toNNReal : ℝ≥0∞) < duration 2 d g := by
  obtain ⟨n, hn, hl⟩ := S.late s
  exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (S.mono hl.le))).trans_lt (S.q_lt hn)

theorem strict {n m : ℕ} (hn : n ∈ posi d g) (hm : m ∈ posi d g) (hl : rawT d g n < rawT d g m) :
    quantumClock 2 d g (rawT d g n) < quantumClock 2 d g (rawT d g m) := by
  refine lt_of_le_of_ne (S.mono hl.le) fun e => ?_
  obtain ⟨x, hx, -⟩ := hn
  obtain ⟨y, hy, -⟩ := hm
  rw [← (raw_fields hx).2.1, ← (raw_fields hy).2.1] at e
  have := S.one hx hy e
  subst this
  exact lt_irrefl _ hl

/-- The quantum times of the positive cuts are dense. -/
theorem dense {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h2 : ENNReal.ofReal t₂ ≤ duration 2 d g) :
    ∃ n ∈ posi d g, quantumClock 2 d g (rawT d g n) ∈ Ioo t₁ t₂ := by
  obtain ⟨t₃, h3, h4⟩ := exists_between h12
  lift t₁ to ℝ≥0 using h0
  lift t₃ to ℝ≥0 using t₁.2.trans h3.le
  have h5 : (t₃ : ℝ≥0∞) < duration 2 d g := by
    refine lt_of_lt_of_le ?_ h2
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t₃.2).2 h4
  have h6 : (t₁ : ℝ≥0∞) < duration 2 d g := (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 h3)).trans h5
  by_contra hno
  push Not at hno
  have e : {n | n ∈ posi d g ∧ qT d g n ≤ t₁} = {n | n ∈ posi d g ∧ qT d g n ≤ t₃} := by
    ext n
    refine and_congr_right fun hn => ⟨fun k => k.trans (NNReal.coe_lt_coe.1 h3).le, fun k => ?_⟩
    by_contra k2
    refine hno n hn ⟨?_, ?_⟩
    · have := NNReal.coe_lt_coe.2 (not_le.1 k2); unfold qT at this; rwa [S.coe] at this
    · have := NNReal.coe_le_coe.2 k; unfold qT at this; rw [S.coe] at this; exact this.trans_lt h4
  have k1 := window_dy S.matched S.clock h6
  rw [e] at k1
  exact h3.ne (tendsto_nhds_unique k1 (window_dy S.matched S.clock h5))

omit S in
/-- The end of a tour is in no other tour. -/
theorem end_out (C : Crit h g) {n m j k : ℕ} {a b a' b' : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b)
    (hm : Met h m) (e' : g.excursion k = some (a', b')) (T' : Tours h g m a' b') (hb : b' ∈ Icc a b) : b' = b := by
  have h1 := T.still b' hb
  have h2 := T'.still b' ⟨T'.lt.le, le_rfl⟩
  obtain rfl := C.contact_inj hn hm (h1.symm.trans h2)
  exact (C.index_eq hn e T e' T').2.2.symm

theorem on_tour {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b) :
    quantumClock 2 d g a = quantumClock 2 d g b := by
  refine le_antisymm (S.mono T.lt.le) ?_
  by_contra k
  obtain ⟨m, hm, h1, h2⟩ := S.dense (S.nonneg a) (not_le.1 k) (S.lt_dur b).le
  obtain ⟨n', j', a', hn', e', T'⟩ := cut_tour S.crit hm
  have h3 : a < rawT d g m := by by_contra c; exact absurd (S.mono (not_lt.1 c)) (not_le.2 h1)
  have h4 : rawT d g m < b := by by_contra c; exact absurd (S.mono (not_lt.1 c)) (not_le.2 h2)
  exact absurd (end_out S.crit hn e T hn' e' T' ⟨h3.le, h4.le⟩) h4.ne

/-- **The quantum clock and the trunk clock stand still at the same times.** -/
theorem eq_iff (s t : ℝ≥0) : quantumClock 2 d g s = quantumClock 2 d g t ↔ g.clock s = g.clock t := by
  wlog hst : s ≤ t generalizing s t
  · rw [eq_comm, this t s (le_of_not_ge hst), eq_comm]
  constructor
  · intro k
    by_contra hne
    have hlt := lt_of_le_of_ne (S.crit.tour.clock.2.1 hst) hne
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    obtain ⟨n, j, a, b, hn, e, T, h1, h2, h3⟩ := tour_between S.crit hc1
    obtain ⟨n', j', a', b', hn', e', T', h1', h2', h3'⟩ := tour_between S.crit hc2
    obtain ⟨m, hm, hb⟩ := S.tour_cut hn e T
    obtain ⟨m', hm', hb'⟩ := S.tour_cut hn' e' T'
    have key : ∀ {u v : ℝ≥0}, g.clock u < g.clock v → u < v := fun {u v} k => by
      by_contra c; exact absurd (S.crit.tour.clock.2.1 (not_lt.1 c)) (not_le.2 k)
    have i1 : s < b := key (h3 ▸ h1)
    have i2 : b < b' := key (by rw [h3, h3']; exact h2.trans h1')
    have i3 : b' < t := key (h3' ▸ h2')
    have := S.strict hm hm' (by rw [hb, hb']; exact i2)
    rw [hb, hb'] at this
    exact absurd k ((S.mono i1.le).trans_lt (this.trans_le (S.mono i3.le))).ne
  · intro k
    rcases hst.eq_or_lt with rfl | hlt
    · rfl
    obtain ⟨j, a, b, e, i1, i2⟩ := S.crit.tour.pause s t hlt k
    obtain ⟨n, hn, T⟩ := S.crit.tour.tours j a b e
    exact le_antisymm (S.mono hst) ((S.mono i2).trans (S.on_tour hn e T ▸ S.mono i1))

theorem cont : Continuous (quantumClock 2 d g) := by
  refine continuous_iff_continuousAt.2 fun s => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases lt_or_ge c 0 with h0 | h0
    · exact Eventually.of_forall fun u => h0.trans_le (S.nonneg u)
    · obtain ⟨m, -, h1, h2⟩ := S.dense h0 hc (S.lt_dur s).le
      have h3 : rawT d g m < s := by by_contra k; exact absurd (S.mono (not_lt.1 k)) (not_le.2 h2)
      filter_upwards [lt_mem_nhds h3] with u hu using h1.trans_le (S.mono hu.le)
  · by_cases k : ∃ t > s, quantumClock 2 d g t = quantumClock 2 d g s
    · obtain ⟨t, ht, e⟩ := k
      filter_upwards [gt_mem_nhds ht] with u hu using (S.mono (le_of_lt hu)).trans_lt (e ▸ hc)
    · push Not at k
      have h1 : quantumClock 2 d g s < min c (quantumClock 2 d g (s + 1)) := lt_min hc
        (lt_of_le_of_ne (S.mono (le_add_of_nonneg_right zero_le)) (k (s + 1) (lt_add_one s)).symm)
      obtain ⟨m, -, h2, h3⟩ := S.dense (S.nonneg s) h1 ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (S.lt_dur (s + 1)).le)
      have h4 : s < rawT d g m := by by_contra k; exact absurd (S.mono (not_lt.1 k)) (not_le.2 h2)
      filter_upwards [gt_mem_nhds h4] with u hu using (S.mono (le_of_lt hu)).trans_lt (h3.trans_le (min_le_left _ _))

theorem clockOK : P114.ClockOK 2 d g := by
  refine ⟨S.mono, S.cont, fun j a b e u hu => ?_⟩
  obtain ⟨n, hn, T⟩ := S.crit.tour.tours j a b e
  exact le_antisymm (S.on_tour hn e T ▸ S.mono hu.2) (S.mono hu.1)

/-- **The return of the clock**, at every cut. -/
theorem back_at {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    completeAt 2 d g (quantumClock 2 d g x.time).toNNReal = x.time := by
  set v := (quantumClock 2 d g x.time).toNNReal with hv
  have hvv : (v : ℝ) = quantumClock 2 d g x.time := S.coe _
  have h1 : x.time ≤ completeAt 2 d g v := by
    by_contra k
    have := S.clockOK.after (S.lt_dur _) (not_le.1 k)
    rw [hvv] at this; exact lt_irrefl _ this
  by_contra hne
  have hlt : x.time < completeAt 2 d g v := lt_of_le_of_ne h1 fun e => hne e.symm
  obtain ⟨t, ht1, ht2⟩ := exists_between hlt
  have h2 : quantumClock 2 d g t = quantumClock 2 d g x.time :=
    le_antisymm (hvv ▸ P114.clock_before ht2) (S.mono ht1.le)
  obtain ⟨j, a, b, e, i1, i2⟩ := S.crit.tour.pause x.time t ht1 ((S.eq_iff _ _).1 h2.symm)
  obtain ⟨n', hn, T⟩ := S.crit.tour.tours j a b e
  obtain ⟨m, y, hy, y1, -, -⟩ := S.crit.loop_raw 2 S.marks hn e T
  have h3 : quantumClock 2 d g y.time = quantumClock 2 d g x.time := by
    rw [y1]
    exact le_antisymm (S.on_tour hn e T ▸ S.mono i1) (S.mono (ht1.le.trans i2))
  obtain rfl := S.one hy hx h3
  obtain rfl := Option.some.inj (hy.symm.trans hx)
  exact absurd (ht1.trans_le i2) (y1 ▸ lt_irrefl _)

end Smp
end CriticalFK.P472
