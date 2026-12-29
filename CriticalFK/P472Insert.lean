import CriticalFK.P472Protect
import CriticalFK.P114Inherit
import CriticalFK.P114Insert

/-! P472, part 6: a protected prefix is inherited from a good state, and the part of the side which a negative jump cuts off is the
initial part of the boundary of the cut disk: `P114Inherit`, `P114Insert` for `γ = 2`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P472
open CriticalFK.S05 P114
open S04 (CircleLength)
open P112 (Cht Marks)
open P104 (LM)
open P106 (Gen drv)
open QuantumZipper (fwdMap)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

variable {d : MarkedD} {g : Geometry}

/-- What is used of one run. -/
structure Good4R (d : MarkedD) (g : Geometry) : Prop where
  snd : Sound4 d g
  pos : ∀ t, Survives (pinchRun 2 d g) t → (pinchRun 2 d g).lengths.val t ∈ positiveSplits
  cut : ∀ n c, (pinchRun 2 d g).offspring n = some c → Survives (pinchRun 2 d g) c.time → Good4 (kf 2 (stq 2 d g c.time))
  raw : ∀ n c, (pinchRun 2 d g).offspring n = some c → Survives (pinchRun 2 d g) c.time →
    (pinchRun 2 d g).lengths.val c.time = splitAt 2 d g (completeAt 2 d g c.time)

/-- The coordinate of an inherited label at the later state. -/
theorem later (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {i : Bool} (F : Good4 (kf 2 (stateAt 2 d g s)))
    (hm' : 0 < P114.mass (stateAt 2 d g (s + ρ))) {a b a' b' : ℝ} (hA : Aff d g s a b) (hA' : Aff d g (s + ρ) a' b') {W : ℝ → ℝ}
    (hW : Scale 2 d g s a b i W) {q : ℝ} (hq : q ∈ Ioo 0 (sideValue (splitAt 2 d g s) i))
    (hal : Alv (shiftDrive (drv g) s) (sg i * W q) ρ) :
    q < P114.mass (stateAt 2 d g (s + ρ)) ∧
      (stateAt 2 d g (s + ρ)).prime i q = pp (tgt d g (s + ρ)) (a' * (sg i * rl (shiftDrive (drv g) s) i ρ (W q)) + b') := by
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨-, hm, hC⟩ := fine_boundary4 F
  have hdis := not_not.1 (show ¬ Touched 2 d g i q s (s + ρ) from fun ht => by
    obtain ⟨q1, h1, h2, h3⟩ := ht.dead hd hg le_self_add hA hW hq.2
    refine h3 ?_
    rw [NNReal.coe_add, add_sub_cancel_left]
    refine alv_mono hS hS0 i ρ.coe_nonneg (hW.pos q hq) ?_ hal
    rcases h2.eq_or_lt with k | k
    · rw [k]
    · exact (hW.anti q1 ⟨h1, h2.trans_lt hq.2⟩ q hq k).le)
  obtain ⟨u1, u2, -⟩ := untouched4 hd hg.tame hg.full0 le_self_add F hm' hq.1 (hq.2.trans_le (side_le i)) i hdis
  have hcont := prime_cont hd hg hm hC i
  obtain ⟨O, hCO, hR⟩ := run_rel hd hg.tame hg.full0 (le_self_add : s ≤ s + ρ) (isCompact_Icc.image hcont)
    (isPreconnected_Icc.image _ hcont.continuousOn) (by rintro _ ⟨q, -, rfl⟩; exact prime_norm hd hg s i q)
    ⟨0, ⟨le_rfl, hq.1.le⟩, prime_zero s i⟩ hdis
  have e2 := rel_line hd hg hA hA' hal
  rw [← hW.eq q hq] at e2
  have e4 : (fwdMap (shiftDrive (drv g) s) ρ ((sg i * W q : ℝ) : ℂ)).re = sg i * rl (shiftDrive (drv g) s) i ρ (W q) := by
    unfold rl; cases i <;> simp [sg]
  rw [e4] at e2
  refine ⟨u1, hR.inj (prime_norm hd hg _ i q) (pp_norm (tgt_spec hd hg.tame hg.full0 (s + ρ)).1 _) ?_ ?_⟩
  · rw [(u2 q ⟨hq.1.le, le_rfl⟩).1]; exact hCO (mem_image_of_mem _ ⟨hq.1.le, le_rfl⟩)
  · rw [(u2 q ⟨hq.1.le, le_rfl⟩).1, e2]

/-- **Labels beyond the new length are swallowed.** -/
theorem dead_after (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {i : Bool} (F : Good4 (kf 2 (stateAt 2 d g s)))
    (F' : Good4 (kf 2 (stateAt 2 d g (s + ρ)))) {a b : ℝ} (hA : Aff d g s a b) {W : ℝ → ℝ} (hW : Scale 2 d g s a b i W)
    {q : ℝ} (hq : q ∈ Ioo 0 (sideValue (splitAt 2 d g s) i)) (hL : sideValue (splitAt 2 d g (s + ρ)) i < q) :
    ¬ Alv (shiftDrive (drv g) s) (sg i * W q) ρ := by
  intro hal
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨-, hm', hC'⟩ := fine_boundary4 F'
  obtain ⟨a', b', hA'⟩ := exists_aff hd hg (s + ρ)
  obtain ⟨W', hW'⟩ := exists_scale hd hg hA' hm' hC' i
  obtain ⟨h1, h2⟩ := later hd hg F hm' hA hA' hW hq hal
  obtain ⟨q2, k1, k2⟩ := hW'.onto _ (rl_pos hS hS0 i (hW.pos q hq) ρ.coe_nonneg hal)
  have h3 := hW'.eq q2 k1
  rw [k2, ← h2, prime_eq, prime_eq] at h3
  obtain ⟨n, hn⟩ := label_eq_int hm' hC' (tgt_spec hd hg.tame hg.full0 (s + ρ)).1 h3
  set m := P114.mass (stateAt 2 d g (s + ρ))
  have a1 : 0 < q2 / m := div_pos k1.1 hm'
  have a2 : q2 / m < q / m := div_lt_div_of_pos_right (k1.2.trans hL) hm'
  have a3 : q / m < 1 := (div_lt_one hm').2 h1
  have hz : (0 : ℝ) < |(n : ℝ)| ∧ |(n : ℝ)| < 1 := by
    rw [← hn]
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_div]
      rw [show -(q2 / m) - -(q / m) = q / m - q2 / m by ring, abs_of_pos (by linarith)]; constructor <;> linarith
    · simp only [↓reduceIte]
      rw [show q2 / m - q / m = -(q / m - q2 / m) by ring, abs_neg, abs_of_pos (by linarith)]; constructor <;> linarith
  have h5 : |n| < 1 := by exact_mod_cast hz.2
  rw [Int.abs_lt_one_iff.1 h5] at hz
  simp at hz

namespace Good4R

theorem rem {t : ℝ≥0} (ht : Survives (pinchRun 2 d g) t) : (pinchRun 2 d g).remaining t = some (stq 2 d g t) := if_pos ht

theorem side_pos (R : Good4R d g) {t : ℝ≥0} (ht : Survives (pinchRun 2 d g) t) (i : Bool) :
    0 < sideValue ((pinchRun 2 d g).lengths.val t) i := by
  have h := R.pos t ht
  cases i
  · exact h.1
  · exact h.2

/-- Where the length path has the raw split, the remaining disk has a positive perimeter. -/
theorem mass_pos (R : Good4R d g) {t : ℝ≥0} (ht : Survives (pinchRun 2 d g) t)
    (hr : (pinchRun 2 d g).lengths.val t = splitAt 2 d g (completeAt 2 d g t)) : 0 < P114.mass (stq 2 d g t) := by
  have h := R.side_pos ht false
  rw [hr] at h
  exact h.trans_le (side_le false)

theorem surv_le {s t : ℝ≥0} (ht : Survives (pinchRun 2 d g) t) (hst : s ≤ t) : Survives (pinchRun 2 d g) s :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht

/-- **A recorded cut between two completed times** has its quantum time in between. -/
theorem cut_between (R : Good4R d g) {s u : ℝ≥0} (hu : Survives (pinchRun 2 d g) u) (hsu : s ≤ u) {n : ℕ} {x : PinchDisk S05.D}
    (hx : rawCut 2 d g n = some x) (h1 : completeAt 2 d g s < x.time) (h2 : x.time ≤ completeAt 2 d g u) :
    ∃ v ∈ Ioc s u, completeAt 2 d g v = x.time ∧ ∃ c, (pinchRun 2 d g).offspring n = some c ∧ c.time = v := by
  have hs := surv_le hu hsu
  have h3 : quantumClock 2 d g x.time ≤ u := by rw [← R.snd.clock.at hu]; exact R.snd.clock.mono h2
  have h4 := R.snd.clock.after hs h1
  have hv := R.snd.clock.coe x.time
  have h5 : (quantumClock 2 d g x.time).toNNReal ≤ u := by rw [← NNReal.coe_le_coe, hv]; exact h3
  refine ⟨(quantumClock 2 d g x.time).toNNReal, ⟨by rw [← NNReal.coe_lt_coe, hv]; exact h4, h5⟩,
    R.snd.comp n x hx (surv_le hu h5), pinchChild 2 d g x, ?_, rfl⟩
  show (rawCut 2 d g n).map _ = _; rw [hx]; rfl

/-- What is inherited from the state at `s` to the state at `u`. -/
structure Inh4 (d : MarkedD) (g : Geometry) (i : Bool) (h : ℝ) (s u : ℝ≥0) : Prop where
  free : ¬ Touched 2 d g i h (completeAt 2 d g s) (completeAt 2 d g u)
  rel : ∀ q ∈ Icc 0 h, rel d g (completeAt 2 d g s) (completeAt 2 d g u) ((stq 2 d g u).prime i q) = (stq 2 d g s).prime i q
  point : ∀ q ∈ Icc 0 h, (stq 2 d g u).point i q = (stq 2 d g s).point i q ∧
    primeAccess (stq 2 d g u).chart ((stq 2 d g u).prime i q) = primeAccess (stq 2 d g s).chart ((stq 2 d g s).prime i q)
  meas : prefixMeasure (stq 2 d g s) i h = prefixMeasure (stq 2 d g u) i h

/-- **A protected part of the side is not touched**, at every later time. -/
theorem inh_free (R : Good4R d g) {s t : ℝ≥0} {i : Bool} {h η : ℝ} (ht : Survives (pinchRun 2 d g) t) (hh : 0 < h)
    (hp : Protected (pinchRun 2 d g).lengths i s t h η) (F : Good4 (kf 2 (stq 2 d g s)))
    (hrs : (pinchRun 2 d g).lengths.val s = splitAt 2 d g (completeAt 2 d g s)) {u : ℝ≥0} (hu : u ∈ Icc s t) :
    ¬ Touched 2 d g i h (completeAt 2 d g s) (completeAt 2 d g u) := fun hT => by
  obtain ⟨hst, hη, h0, hlow⟩ := hp
  have hsu := surv_le ht hu.2
  have hmono := P103.completeAt_mono 2 d g hu.1 hsu
  rw [hrs] at h0
  obtain ⟨n, x, hx, x1, x2, x3⟩ := shorten R.snd hmono F (show h < h + η by linarith) hh h0 hT
  obtain ⟨v, hv, e, c, hc, hcv⟩ := R.cut_between hsu hu.1 hx x1 x2
  have hsv := surv_le hsu hv.2
  have h4 := R.cut n c hc (by rw [hcv]; exact hsv)
  have h8 := R.raw n c hc (by rw [hcv]; exact hsv)
  rw [hcv] at h4 h8
  unfold stq at h4
  rw [e] at h4
  have h5 := x3 h4
  have h6 := hlow v ⟨hv.1, hv.2.trans hu.2⟩
  have h7 : apertureLow (pinchRun 2 d g).lengths i v ≤ sideValue ((pinchRun 2 d g).lengths.val v) i := min_le_right _ _
  rw [h8, e] at h7
  linarith

/-- **From a good state**, at a later time with the raw split. -/
theorem inh_good (R : Good4R d g) {s t : ℝ≥0} {i : Bool} {h η : ℝ} (ht : Survives (pinchRun 2 d g) t) (hh : 0 < h)
    (hp : Protected (pinchRun 2 d g).lengths i s t h η) (F : Good4 (kf 2 (stq 2 d g s)))
    (hrs : (pinchRun 2 d g).lengths.val s = splitAt 2 d g (completeAt 2 d g s)) {u : ℝ≥0} (hu : u ∈ Icc s t)
    (hru : (pinchRun 2 d g).lengths.val u = splitAt 2 d g (completeAt 2 d g u)) : Inh4 d g i h s u := by
  have hfree := R.inh_free ht hh hp F hrs hu
  obtain ⟨hst, hη, h0, hlow⟩ := hp
  have hsu := surv_le ht hu.2
  have hmono := P103.completeAt_mono 2 d g hu.1 hsu
  rw [hrs] at h0
  obtain ⟨-, h2, h3⟩ := untouched4 R.snd.marks R.snd.gen.tame R.snd.gen.full0 hmono F (R.mass_pos hsu hru) hh
    ((show h < h + η by linarith).trans_le (h0.trans (side_le i))) i (not_not.1 hfree)
  exact ⟨hfree, fun q hq => (h2 q hq).1, fun q hq => (h2 q hq).2, h3⟩

/-- **The cut disk along the side, from a good state.** -/
theorem neg_core (R : Good4R d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) {v : ℝ≥0}
    (hv : Survives (pinchRun 2 d g) v) (hxv : completeAt 2 d g v = x.time) {s : ℝ≥0} (hsv : s < v)
    (F : Good4 (kf 2 (stq 2 d g s))) (hrs : (pinchRun 2 d g).lengths.val s = splitAt 2 d g (completeAt 2 d g s))
    {i : Bool} {h η : ℝ} (h0 : 0 < h) (hp : ∀ u ∈ Ico s v, Protected (pinchRun 2 d g).lengths i s u h η)
    (hL : sideValue ((pinchRun 2 d g).lengths.val v) i < h)
    (hper : 0 < x.perimeter) (hreg : CircleLength (x.disk.1.2.2 : Measure ℂ) x.perimeter)
    (i1 : (𝓝[incomingTimes d g x] x.time).NeBot)
    (i2 : Tendsto (fun u => primePreimage x.chart (parentTrace d g u)) (𝓝[incomingTimes d g x] x.time) (𝓝 (incomingPrime d g x)))
    (i3 : incomingPrime d g x ∈ S04.boundaryCircle) :
    (stq 2 d g s).point i h = x.chart (lab (x.disk.1.2.2 : Measure ℂ) (incomingPrime d g x) x.perimeter i
      (h - sideValue ((pinchRun 2 d g).lengths.val v) i)) ∧
    primeAccess (stq 2 d g s).chart ((stq 2 d g s).prime i h) = primeAccess x.chart
      (lab (x.disk.1.2.2 : Measure ℂ) (incomingPrime d g x) x.perimeter i (h - sideValue ((pinchRun 2 d g).lengths.val v) i)) := by
  have hd := R.snd.marks
  have hg := R.snd.gen
  have hss := surv_le hv hsv.le
  have hη := (hp s ⟨le_rfl, hsv⟩).2.1
  have hLs := (hp s ⟨le_rfl, hsv⟩).2.2.1
  have hL0 := R.side_pos hv i
  have hQ : quantumClock 2 d g x.time = v := by rw [← hxv]; exact R.snd.clock.at hv
  have hrv : (pinchRun 2 d g).lengths.val v = splitAt 2 d g x.time := by
    have e1 : (pinchRun 2 d g).offspring n = some (pinchChild 2 d g x) := by
      show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
    have e2 : (pinchChild 2 d g x).time = v := by
      show (quantumClock 2 d g x.time).toNNReal = v; rw [hQ, Real.toNNReal_coe]
    have := R.raw n _ e1 (by rw [e2]; exact hv)
    rwa [e2, hxv] at this
  rw [hrv] at hL hL0 ⊢
  rw [hrs] at hLs
  have hlt : completeAt 2 d g s < x.time := by
    by_contra k
    have h1 := R.snd.clock.mono (not_lt.1 k)
    rw [R.snd.clock.at hss, hQ] at h1
    exact absurd (NNReal.coe_le_coe.1 h1) (not_le.2 hsv)
  have F' : Good4 (kf 2 (stateAt 2 d g x.time)) := by
    have e1 : (pinchRun 2 d g).offspring n = some (pinchChild 2 d g x) := by
      show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
    have e2 : (pinchChild 2 d g x).time = v := by
      show (quantumClock 2 d g x.time).toNNReal = v; rw [hQ, Real.toNNReal_coe]
    have := R.cut n _ e1 (by rw [e2]; exact hv)
    rw [e2] at this; unfold stq at this; rwa [hxv] at this
  unfold stq at F ⊢
  set s0 := completeAt 2 d g s with hs0
  obtain ⟨ρ, hρ⟩ := exists_add_of_le hlt.le
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s0
  have hS0 : shiftDrive (drv g) s0 0 = 0 := by simp [shiftDrive]
  have hρ0 : 0 < ρ := by rw [hρ] at hlt; exact pos_of_lt_add_right hlt
  obtain ⟨-, hm, hC⟩ := fine_boundary4 F
  obtain ⟨a, b, hA⟩ := exists_aff hd hg s0
  obtain ⟨W, hW⟩ := exists_scale hd hg hA hm hC i
  set L := sideValue (splitAt 2 d g x.time) i with hLdef
  have ih : h ∈ Ioo 0 (sideValue (splitAt 2 d g s0) i) := ⟨h0, by linarith⟩
  have iL : L ∈ Ioo 0 (sideValue (splitAt 2 d g s0) i) := ⟨hL0, hL.trans ih.2⟩
  have live : ∀ T : ℝ≥0, T < ρ → Alv (shiftDrive (drv g) s0) (sg i * W h) T := fun T hT => by
    by_contra k
    obtain ⟨m, y, hy, y1, y2, y3⟩ := shorten_dead R.snd F hA hW (show h < h + η by linarith) h0 hLs h0 le_rfl k
    have y4 : y.time < x.time := y2.trans_lt (by rw [hρ]; gcongr)
    obtain ⟨v', hv', e', c', hc', hcv'⟩ := R.cut_between hv hsv.le hy y1 (y4.le.trans hxv.ge)
    have hne : v' ≠ v := fun k => by rw [k, hxv] at e'; exact y4.ne e'.symm
    have hlt' : v' < v := lt_of_le_of_ne hv'.2 hne
    have hsv' := surv_le hv hv'.2
    have h4 := R.cut m c' hc' (by rw [hcv']; exact hsv')
    have h8 := R.raw m c' hc' (by rw [hcv']; exact hsv')
    rw [hcv'] at h4 h8; unfold stq at h4; rw [e'] at h4
    have h5 := y3 h4
    have h6 := (hp v' ⟨hv'.1.le, hlt'⟩).2.2.2 v' ⟨hv'.1, le_rfl⟩
    have h7 : apertureLow (pinchRun 2 d g).lengths i v' ≤ sideValue ((pinchRun 2 d g).lengths.val v') i := min_le_right _ _
    rw [h8, e'] at h7
    linarith
  rw [hρ] at F' hLdef
  have dead : ∀ q ∈ Ioo 0 (sideValue (splitAt 2 d g s0) i), L < q → ¬ Alv (shiftDrive (drv g) s0) (sg i * W q) ρ :=
    fun q hq hq' => dead_after hd hg F F' hA hW hq (by rw [← hLdef]; exact hq')
  have hswh : RealSwallowAt (shiftDrive (drv g) s0) (sg i * W h) ρ := by
    refine ⟨by exact_mod_cast hρ0, fun t ht => ?_, dead h ih hL⟩
    have := live ⟨t, ht.1⟩ (NNReal.coe_lt_coe.1 ht.2)
    exact this
  obtain ⟨Y, hY1, hY2, hY3⟩ := swallow_last hS hS0 i (hW.pos h ih) hswh
  obtain ⟨qY, hqY, rfl⟩ := hW.onto Y ((hW.pos h ih).trans_le hY1)
  have hqL : L ≤ qY := by rw [hLdef]; exact side_after hd hg F F' hA hW hqY hY2 hY3
  obtain rfl : L = qY := by
    by_contra hne
    obtain ⟨mid, m1, m2⟩ := exists_between (lt_of_le_of_ne hqL hne)
    have im : mid ∈ Ioo 0 (sideValue (splitAt 2 d g s0) i) := ⟨hL0.trans m1, m2.trans hqY.2⟩
    exact dead mid im m1 (hY3 _ (hW.anti mid im qY hqY m2))
  have P : Pocket 2 d g s0 ρ i (W h) (W L) n x :=
    { marks := hd, gen := hg, w0 := hW.pos h ih, wY := hW.anti L iL h ih hL, live := live, sw := hY2, last := hY3, raw := hx, time := hρ
      uniq := fun m y hy ht => by
        have hyx : y.time = x.time := by rw [ht, hρ]
        exact (R.snd.uniq n m x y hx hy (by rw [hQ, Real.toNNReal_coe]; exact hv) (by rw [hyx])).symm }
  have hin := P.incoming hA i1 i2 i3
  set p := incomingPrime d g x with hpdef
  have hxr := (P100.raw_iff.1 hx).2.2
  have hxc : x.chart = componentChart (reg d g n) := by rw [hxr]; rfl
  have hxd : x.disk.1 = pulledDisk 2 d.1.1 (componentChart (reg d g n)) := by rw [hxr]; rfl
  have hxm : x.perimeter = ((x.disk.1.2.2 : Measure ℂ) univ).toReal := by rw [hxr]; rfl
  obtain ⟨r1, r2, r3, r4⟩ := P.facts
  -- the boundary measure of the cut disk
  have hbd := pulled_boundary (γ := 2) (d := d) (F := componentChart (reg d g n)) (by rw [← hxd, ← hxm]; exact hper)
  rw [← hxd] at hbd
  have hBch := P.cuts.chart hd P.fair
  have hBconf : Conf (componentChart (reg d g n)) dWin dWin := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [ball_disk]
    · exact hBch.diff
    · exact hBch.bij.injOn
    · exact fun z hz => P.cuts.sub (hBch.bij.mapsTo hz)
  have hkf : chg 2 hWin Complex.log x.disk.1.1 = chg 2 hWin (lift (pk d g s0 n)) (kf 2 (stateAt 2 d g s0)) := by
    rw [hxd, pulled_field 2 d hBconf, kf_state hd hg.tame hg.full0,
      chg_comp 2 ((conf_tch hd hg.tame hg.full0 s0).comp P88.conf_cayley) (conf_lift r4)]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) _
    have h1 : ‖S04.cayley z‖ < 1 := P88.cayley_lt hz
    have h2 := mem_ball_zero_iff.1 (r2 _ (mem_ball_zero_iff.2 h1))
    show componentChart (reg d g n) (S04.cayley z) = tch d g s0 (S04.cayley (S04.uncayley (pk d g s0 n (S04.cayley z))))
    rw [P88.cayley_uncayley (P88.ne_one_of h2), r3 _ h1.le]
  set νa := (stateAt 2 d g s0).boundary with hνa
  set νc : Measure ℂ := (x.disk.1.2.2 : Measure ℂ) with hνc
  have eA := (fine_boundary4 F).1
  set m := x.perimeter with hmdef
  have hta := (tgt_spec hd hg.tame hg.full0 s0).1
  -- the end of the arc
  have hWL : ∀ q ∈ Ioc L h, q ∈ Ioo 0 (sideValue (splitAt 2 d g s0) i) := fun q hq => ⟨hL0.trans hq.1, hq.2.trans_lt ih.2⟩
  have hrange : ∀ h1 ∈ Ioo L h, W h1 < W L ∧ W h < W h1 := fun h1 k => ⟨hW.anti L iL h1 (hWL h1 ⟨k.1, k.2.le⟩) k.1, hW.anti h1 (hWL h1 ⟨k.1, k.2.le⟩) h ih k.2⟩
  obtain ⟨mid, hmid⟩ := exists_between hL
  obtain ⟨O0, e, hO0, hR0⟩ := P.rel hA le_rfl (hrange mid hmid).2.le (hrange mid hmid).1 (w := W h) ⟨le_rfl, (hrange mid hmid).2.le⟩
  have key : ∀ h1 ∈ Ioo L h, pk d g s0 n (lab νc e m i (h1 - h)) = (stateAt 2 d g s0).prime i h1 := fun h1 hh1 => by
    obtain ⟨k1, k2⟩ := hrange h1 hh1
    obtain ⟨O, q1, hCO, hR⟩ := P.rel hA le_rfl k2.le k1 (w := W h1) ⟨k2.le, le_rfl⟩
    have ea1 : xw d g s0 a b i (W h1) = (stateAt 2 d g s0).prime i h1 := (hW.eq h1 (hWL h1 ⟨hh1.1, hh1.2.le⟩)).symm
    have htr : Transports (pk d g s0 n) O νa νc := fun S hS' h2 => by
      rw [hνa, eA, hbd.1]
      exact transport F hR.conf hR.cont hkf (cr_ne hbd.2) hR.opn hR.circ hS' h2
    have hla : ∀ q, lab νa (xw d g s0 a b i (W h1)) (P114.mass (stateAt 2 d g s0)) i q = (stateAt 2 d g s0).prime i (h1 + q) := fun q => by
      rw [ea1, prime_eq, prime_eq]; exact lab_add hm hC hta i h1 q
    obtain ⟨-, l2⟩ := labels hR hm hC hreg.1 hreg.2.1 htr (H := h - h1) (by linarith [hh1.2])
      (by linarith [hh1.1, ih.2, side_le (γ := 2) (d := d) (g := g) (s := s0) i]) i fun q hq => by
        rw [hla]
        have iq : h1 + q ∈ Ioo 0 (sideValue (splitAt 2 d g s0) i) := ⟨by linarith [hh1.1, hq.1], by linarith [hq.2, ih.2]⟩
        rw [hW.eq _ iq]
        refine hCO ⟨W (h1 + q), ⟨?_, ?_⟩, rfl⟩
        · rcases hq.2.eq_or_lt with k | k
          · rw [k, add_sub_cancel]
          · exact (hW.anti _ iq h ih (by linarith)).le
        · rcases hq.1.eq_or_lt with k | k
          · rw [← k, add_zero]
          · exact (hW.anti h1 (hWL h1 ⟨hh1.1, hh1.2.le⟩) _ iq (by linarith)).le
    have l3 := l2 (h - h1) ⟨by linarith [hh1.2], le_rfl⟩
    rw [hla, add_sub_cancel] at l3
    have l4 : lab νc q1 m i (h - h1) = e := by
      refine hR.inj (P91.label_mem _ hR.nb _) hR0.nb ?_ ?_
      · rw [l3, hW.eq h ih]; exact hCO ⟨W h, ⟨le_rfl, k2.le⟩, rfl⟩
      · rw [l3, hR0.tgt]; exact hW.eq h ih
    rw [← l4, lab_add hper hreg hR.nb, show h - h1 + (h1 - h) = 0 by ring, lab_zero, hR.tgt, ea1]
  -- the root is the other end
  have hlabc : Continuous fun q : ℝ => lab νc e m i (q - h) := by
    have h1 := P91.label_cont hper hreg hR0.nb
    refine h1.comp (g := S04.boundaryLabel νc e) (f := fun q : ℝ => (if i then q - h else -(q - h)) / m) ?_
    cases i <;> simp <;> fun_prop
  have hroot : pk d g s0 n (lab νc e m i (L - h)) = xw d g s0 a b i (W L) := by
    rw [show xw d g s0 a b i (W L) = (stateAt 2 d g s0).prime i L from (hW.eq L iL).symm]
    have hne : (𝓝[Ioo L h] L).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hL]; infer_instance
    have t1 : Tendsto (fun q => pk d g s0 n (lab νc e m i (q - h))) (𝓝[Ioo L h] L) (𝓝 (pk d g s0 n (lab νc e m i (L - h)))) :=
      (r1 _ (mem_closedBall_zero_iff.2 (show ‖lab νc e m i (L - h)‖ = 1 from P91.label_mem _ hR0.nb _).le)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hlabc.tendsto L).mono_left nhdsWithin_le_nhds, Eventually.of_forall fun q =>
          mem_closedBall_zero_iff.2 (show ‖lab νc e m i (q - h)‖ = 1 from P91.label_mem _ hR0.nb _).le⟩)
    have t2 : Tendsto ((stateAt 2 d g s0).prime i) (𝓝[Ioo L h] L) (𝓝 ((stateAt 2 d g s0).prime i L)) :=
      ((prime_cont hd hg hm hC i).tendsto L).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).symm
  have hpe : lab νc e m i (L - h) = p := P.one_root hA (P91.label_mem _ hR0.nb _) i3 hroot hin
  have hfin : lab νc p m i (h - L) = e := by
    rw [← hpe, lab_add hper hreg hR0.nb, show L - h + (h - L) = 0 by ring, lab_zero]
  rw [hfin, hxc]
  have eh : xw d g s0 a b i (W h) = (stateAt 2 d g s0).prime i h := (hW.eq h ih).symm
  constructor
  · show tch d g s0 ((stateAt 2 d g s0).prime i h) = _
    rw [r3 e (le_of_eq hR0.nb), hR0.tgt, eh]
  · show primeAccess (tch d g s0) ((stateAt 2 d g s0).prime i h) = _
    rw [access_comp (A := tch d g s0) hR0 hR0.nb (by rw [hR0.tgt]; exact hR0.mem) r3, hR0.tgt, eh]

end Good4R

end CriticalFK.P472
