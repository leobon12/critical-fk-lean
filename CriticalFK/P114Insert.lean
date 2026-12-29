import CriticalFK.P114Pocket
import CriticalFK.P114Inherit
import CriticalFK.P114Shift
import CriticalFK.P114Aperture

/-! P114: **the cut disk of a negative jump** (pp. 46-47): the part of the side which is cut off is the initial part of
the boundary of the cut disk, seen from its incoming root, with the same labels and accesses. With this L4.8b. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open S04 (CircleLength)
open P112 (Cht Marks)
open P104 (Fine LM)
open P106 (Gen drv)
open QuantumZipper (fwdMap)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

/-! ### Fields of cut disks -/

theorem pulled_field (γ : ℝ) (d : MarkedD) {F : ℂ → ℂ} (hF : Conf F dWin dWin) :
    chg γ hWin Complex.log (pulledDisk γ d.1.1 F).1 = chg γ hWin (F ∘ S04.cayley) (unitField γ d.1.1) := by
  have h1 : Conf S04.compactify quantumStrip dWin := P88.conf_cayley.comp S06O2.conf_exp
  show chg γ hWin Complex.log (chg γ quantumStrip (F ∘ S04.compactify) (unitField γ d.1.1)) = _
  rw [chg_comp γ (hF.comp h1) S06P9.conf_log]
  refine S03S2.chg_congr' γ (fun z hz => ?_) _
  have hz0 : z ≠ 0 := fun k => by
    have : 0 < z.im := hz
    rw [k] at this; exact lt_irrefl _ this
  show F (S04.cayley (Complex.exp (Complex.log z))) = F (S04.cayley z)
  rw [Complex.exp_log hz0]

theorem pulled_boundary {F : ℂ → ℂ} (H : 0 < (((pulledDisk γ d.1.1 F).2.2 : Measure ℂ) univ).toReal) :
    ((pulledDisk γ d.1.1 F).2.2 : Measure ℂ) = LM γ (chg γ hWin Complex.log (pulledDisk γ d.1.1 F).1) ∧
      S04.halfLength γ (chg γ hWin Complex.log (pulledDisk γ d.1.1 F).1) ≠ 0 := by
  have e0 : ((pulledDisk γ d.1.1 F).2.2 : Measure ℂ) =
      (S04.finiteVersion (LM γ (chg γ hWin Complex.log (pulledDisk γ d.1.1 F).1)) : Measure ℂ) := by
    show ((S04.diskState γ _).2.2 : Measure ℂ) = _
    rw [P91.lengthState_eq]; rfl
  have hfin : IsFiniteMeasure (LM γ (chg γ hWin Complex.log (pulledDisk γ d.1.1 F).1)) := by
    by_contra k
    have k1 : S04.finiteVersion (LM γ (chg γ hWin Complex.log (pulledDisk γ d.1.1 F).1)) = 0 := dif_neg k
    rw [e0, k1] at H; simp at H
  have e : ((pulledDisk γ d.1.1 F).2.2 : Measure ℂ) = LM γ (chg γ hWin Complex.log (pulledDisk γ d.1.1 F).1) := by
    rw [e0, P91.finiteVersion_coe]
  refine ⟨e, fun k => ?_⟩
  rw [e] at H; unfold P104.LM at H; rw [k] at H; simp at H

/-! ### The labels after the cut -/

/-- The coordinate of an inherited label at the later state. -/
theorem later (hγ : Subcritical γ) (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {i : Bool} (F : Fine γ (kf γ (stateAt γ d g s)))
    (hm' : 0 < mass (stateAt γ d g (s + ρ))) {a b a' b' : ℝ} (hA : Aff d g s a b) (hA' : Aff d g (s + ρ) a' b') {W : ℝ → ℝ}
    (hW : Scale γ d g s a b i W) {q : ℝ} (hq : q ∈ Ioo 0 (sideValue (splitAt γ d g s) i))
    (hal : Alv (shiftDrive (drv g) s) (sg i * W q) ρ) :
    q < mass (stateAt γ d g (s + ρ)) ∧
      (stateAt γ d g (s + ρ)).prime i q = pp (tgt d g (s + ρ)) (a' * (sg i * rl (shiftDrive (drv g) s) i ρ (W q)) + b') := by
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨-, hm, hC⟩ := fine_boundary (P107.sub4 hγ) F
  have hdis := not_not.1 (show ¬ Touched γ d g i q s (s + ρ) from fun ht => by
    obtain ⟨q1, h1, h2, h3⟩ := ht.dead hd hg le_self_add hA hW hq.2
    refine h3 ?_
    rw [NNReal.coe_add, add_sub_cancel_left]
    refine alv_mono hS hS0 i ρ.coe_nonneg (hW.pos q hq) ?_ hal
    rcases h2.eq_or_lt with k | k
    · rw [k]
    · exact (hW.anti q1 ⟨h1, h2.trans_lt hq.2⟩ q hq k).le)
  obtain ⟨u1, u2, -⟩ := untouched (P107.sub4 hγ) hd hg.tame hg.full0 le_self_add F hm' hq.1 (hq.2.trans_le (side_le i)) i hdis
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
theorem dead_after (hγ : Subcritical γ) (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {i : Bool} (F : Fine γ (kf γ (stateAt γ d g s)))
    (F' : Fine γ (kf γ (stateAt γ d g (s + ρ)))) {a b : ℝ} (hA : Aff d g s a b) {W : ℝ → ℝ} (hW : Scale γ d g s a b i W)
    {q : ℝ} (hq : q ∈ Ioo 0 (sideValue (splitAt γ d g s) i)) (hL : sideValue (splitAt γ d g (s + ρ)) i < q) :
    ¬ Alv (shiftDrive (drv g) s) (sg i * W q) ρ := by
  intro hal
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨-, hm', hC'⟩ := fine_boundary (P107.sub4 hγ) F'
  obtain ⟨a', b', hA'⟩ := exists_aff hd hg (s + ρ)
  obtain ⟨W', hW'⟩ := exists_scale hd hg hA' hm' hC' i
  obtain ⟨h1, h2⟩ := later hγ hd hg F hm' hA hA' hW hq hal
  obtain ⟨q2, k1, k2⟩ := hW'.onto _ (rl_pos hS hS0 i (hW.pos q hq) ρ.coe_nonneg hal)
  have h3 := hW'.eq q2 k1
  rw [k2, ← h2, prime_eq, prime_eq] at h3
  obtain ⟨n, hn⟩ := label_eq_int hm' hC' (tgt_spec hd hg.tame hg.full0 (s + ρ)).1 h3
  set m := mass (stateAt γ d g (s + ρ))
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

namespace Good

/-- **The cut disk along the side, from a good state.** -/
theorem neg_core (R : Good γ d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut γ d g n = some x) {v : ℝ≥0}
    (hv : Survives (pinchRun γ d g) v) (hxv : completeAt γ d g v = x.time) {s : ℝ≥0} (hsv : s < v)
    (F : Fine γ (kf γ (stq γ d g s))) {i : Bool} {h η : ℝ} (h0 : 0 < h)
    (hp : ∀ u ∈ Ico s v, Protected (pinchRun γ d g).lengths i s u h η)
    (hL : sideValue ((pinchRun γ d g).lengths.val v) i < h)
    (hper : 0 < x.perimeter) (hreg : CircleLength (x.disk.1.2.2 : Measure ℂ) x.perimeter)
    (i1 : (𝓝[incomingTimes d g x] x.time).NeBot)
    (i2 : Tendsto (fun u => primePreimage x.chart (parentTrace d g u)) (𝓝[incomingTimes d g x] x.time) (𝓝 (incomingPrime d g x)))
    (i3 : incomingPrime d g x ∈ S04.boundaryCircle) :
    (stq γ d g s).point i h = x.chart (lab (x.disk.1.2.2 : Measure ℂ) (incomingPrime d g x) x.perimeter i
      (h - sideValue ((pinchRun γ d g).lengths.val v) i)) ∧
    primeAccess (stq γ d g s).chart ((stq γ d g s).prime i h) = primeAccess x.chart
      (lab (x.disk.1.2.2 : Measure ℂ) (incomingPrime d g x) x.perimeter i (h - sideValue ((pinchRun γ d g).lengths.val v) i)) := by
  have hd := R.snd.marks
  have hg := R.snd.nice.gen
  have hss := surv_le hv hsv.le
  have hη := (hp s ⟨le_rfl, hsv⟩).2.1
  have hLs := (hp s ⟨le_rfl, hsv⟩).2.2.1
  have hL0 := R.side_pos hv i
  rw [R.val hv, hxv] at hL hL0 ⊢
  rw [R.val hss] at hLs
  have hQ : quantumClock γ d g x.time = v := by rw [← hxv]; exact R.snd.clock.at hv
  have hlt : completeAt γ d g s < x.time := by
    by_contra k
    have h1 := R.snd.clock.mono (not_lt.1 k)
    rw [R.snd.clock.at hss, hQ] at h1
    exact absurd (NNReal.coe_le_coe.1 h1) (not_le.2 hsv)
  have F' : Fine γ (kf γ (stateAt γ d g x.time)) := by
    have e1 : (pinchRun γ d g).offspring n = some (pinchChild γ d g x) := by
      show (rawCut γ d g n).map _ = _; rw [hx]; rfl
    have e2 : (pinchChild γ d g x).time = v := by
      show (quantumClock γ d g x.time).toNNReal = v; rw [hQ, Real.toNNReal_coe]
    have := R.cut n _ e1 (by rw [e2]; exact hv)
    rw [e2] at this; unfold stq at this; rwa [hxv] at this
  unfold stq at F ⊢
  set s0 := completeAt γ d g s with hs0
  obtain ⟨ρ, hρ⟩ := exists_add_of_le hlt.le
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s0
  have hS0 : shiftDrive (drv g) s0 0 = 0 := by simp [shiftDrive]
  have hρ0 : 0 < ρ := by rw [hρ] at hlt; exact pos_of_lt_add_right hlt
  obtain ⟨-, hm, hC⟩ := fine_boundary (P107.sub4 R.sub) F
  obtain ⟨a, b, hA⟩ := exists_aff hd hg s0
  obtain ⟨W, hW⟩ := exists_scale hd hg hA hm hC i
  set L := sideValue (splitAt γ d g x.time) i with hLdef
  have ih : h ∈ Ioo 0 (sideValue (splitAt γ d g s0) i) := ⟨h0, by linarith⟩
  have iL : L ∈ Ioo 0 (sideValue (splitAt γ d g s0) i) := ⟨hL0, hL.trans ih.2⟩
  have live : ∀ T : ℝ≥0, T < ρ → Alv (shiftDrive (drv g) s0) (sg i * W h) T := fun T hT => by
    by_contra k
    obtain ⟨m, y, hy, y1, y2, y3⟩ := shorten_dead R.sub R.snd F hA hW (show h < h + η by linarith) h0 hLs h0 le_rfl k
    have y4 : y.time < x.time := y2.trans_lt (by rw [hρ]; gcongr)
    obtain ⟨v', hv', e', c', hc', hcv'⟩ := R.cut_between hv hsv.le hy y1 (y4.le.trans hxv.ge)
    have hne : v' ≠ v := fun k => by rw [k, hxv] at e'; exact y4.ne e'.symm
    have hlt' : v' < v := lt_of_le_of_ne hv'.2 hne
    have hsv' := surv_le hv hv'.2
    have h4 := R.cut m c' hc' (by rw [hcv']; exact hsv')
    rw [hcv'] at h4; unfold stq at h4; rw [e'] at h4
    have h5 := y3 h4
    have h6 := (hp v' ⟨hv'.1.le, hlt'⟩).2.2.2 v' ⟨hv'.1, le_rfl⟩
    have h7 : apertureLow (pinchRun γ d g).lengths i v' ≤ sideValue ((pinchRun γ d g).lengths.val v') i := min_le_right _ _
    rw [R.val hsv', e'] at h7
    linarith
  rw [hρ] at F' hLdef
  have dead : ∀ q ∈ Ioo 0 (sideValue (splitAt γ d g s0) i), L < q → ¬ Alv (shiftDrive (drv g) s0) (sg i * W q) ρ :=
    fun q hq hq' => dead_after R.sub hd hg F F' hA hW hq (by rw [← hLdef]; exact hq')
  have hswh : RealSwallowAt (shiftDrive (drv g) s0) (sg i * W h) ρ := by
    refine ⟨by exact_mod_cast hρ0, fun t ht => ?_, dead h ih hL⟩
    have := live ⟨t, ht.1⟩ (NNReal.coe_lt_coe.1 ht.2)
    exact this
  obtain ⟨Y, hY1, hY2, hY3⟩ := swallow_last hS hS0 i (hW.pos h ih) hswh
  obtain ⟨qY, hqY, rfl⟩ := hW.onto Y ((hW.pos h ih).trans_le hY1)
  have hqL : L ≤ qY := by rw [hLdef]; exact side_after R.sub hd hg F F' hA hW hqY hY2 hY3
  obtain rfl : L = qY := by
    by_contra hne
    obtain ⟨mid, m1, m2⟩ := exists_between (lt_of_le_of_ne hqL hne)
    have im : mid ∈ Ioo 0 (sideValue (splitAt γ d g s0) i) := ⟨hL0.trans m1, m2.trans hqY.2⟩
    exact dead mid im m1 (hY3 _ (hW.anti mid im qY hqY m2))
  have P : Pocket γ d g s0 ρ i (W h) (W L) n x :=
    { marks := hd, gen := hg, w0 := hW.pos h ih, wY := hW.anti L iL h ih hL, live := live, sw := hY2, last := hY3, raw := hx, time := hρ
      uniq := fun m y hy ht => by
        have hyx : y.time = x.time := by rw [ht, hρ]
        exact (R.snd.raw_unique hx hy (by rw [hQ, Real.toNNReal_coe]; exact hv) (by rw [hyx])).symm }
  have hin := P.incoming hA i1 i2 i3
  set p := incomingPrime d g x with hpdef
  have hxr := (P100.raw_iff.1 hx).2.2
  have hxc : x.chart = componentChart (reg d g n) := by rw [hxr]; rfl
  have hxd : x.disk.1 = pulledDisk γ d.1.1 (componentChart (reg d g n)) := by rw [hxr]; rfl
  have hxm : x.perimeter = ((x.disk.1.2.2 : Measure ℂ) univ).toReal := by rw [hxr]; rfl
  obtain ⟨r1, r2, r3, r4⟩ := P.facts
  -- the boundary measure of the cut disk
  have hbd := pulled_boundary (γ := γ) (d := d) (F := componentChart (reg d g n)) (by rw [← hxd, ← hxm]; exact hper)
  rw [← hxd] at hbd
  have hBch := P.cuts.chart hd P.fair
  have hBconf : Conf (componentChart (reg d g n)) dWin dWin := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [ball_disk]
    · exact hBch.diff
    · exact hBch.bij.injOn
    · exact fun z hz => P.cuts.sub (hBch.bij.mapsTo hz)
  have hkf : chg γ hWin Complex.log x.disk.1.1 = chg γ hWin (lift (pk d g s0 n)) (kf γ (stateAt γ d g s0)) := by
    rw [hxd, pulled_field γ d hBconf, kf_state hd hg.tame hg.full0,
      chg_comp γ ((conf_tch hd hg.tame hg.full0 s0).comp P88.conf_cayley) (conf_lift r4)]
    refine S03S2.chg_congr' γ (fun z hz => ?_) _
    have h1 : ‖S04.cayley z‖ < 1 := P88.cayley_lt hz
    have h2 := mem_ball_zero_iff.1 (r2 _ (mem_ball_zero_iff.2 h1))
    show componentChart (reg d g n) (S04.cayley z) = tch d g s0 (S04.cayley (S04.uncayley (pk d g s0 n (S04.cayley z))))
    rw [P88.cayley_uncayley (P88.ne_one_of h2), r3 _ h1.le]
  set νa := (stateAt γ d g s0).boundary with hνa
  set νc : Measure ℂ := (x.disk.1.2.2 : Measure ℂ) with hνc
  have eA := (fine_boundary (P107.sub4 R.sub) F).1
  set m := x.perimeter with hmdef
  have hta := (tgt_spec hd hg.tame hg.full0 s0).1
  -- the end of the arc
  have hWL : ∀ q ∈ Ioc L h, q ∈ Ioo 0 (sideValue (splitAt γ d g s0) i) := fun q hq => ⟨hL0.trans hq.1, hq.2.trans_lt ih.2⟩
  have hrange : ∀ h1 ∈ Ioo L h, W h1 < W L ∧ W h < W h1 := fun h1 k => ⟨hW.anti L iL h1 (hWL h1 ⟨k.1, k.2.le⟩) k.1, hW.anti h1 (hWL h1 ⟨k.1, k.2.le⟩) h ih k.2⟩
  obtain ⟨mid, hmid⟩ := exists_between hL
  obtain ⟨O0, e, hO0, hR0⟩ := P.rel hA le_rfl (hrange mid hmid).2.le (hrange mid hmid).1 (w := W h) ⟨le_rfl, (hrange mid hmid).2.le⟩
  have key : ∀ h1 ∈ Ioo L h, pk d g s0 n (lab νc e m i (h1 - h)) = (stateAt γ d g s0).prime i h1 := fun h1 hh1 => by
    obtain ⟨k1, k2⟩ := hrange h1 hh1
    obtain ⟨O, q1, hCO, hR⟩ := P.rel hA le_rfl k2.le k1 (w := W h1) ⟨k2.le, le_rfl⟩
    have ea1 : xw d g s0 a b i (W h1) = (stateAt γ d g s0).prime i h1 := (hW.eq h1 (hWL h1 ⟨hh1.1, hh1.2.le⟩)).symm
    have htr : Transports (pk d g s0 n) O νa νc := fun S hS' h2 => by
      rw [hνa, eA, hbd.1]
      exact transport (P107.sub4 R.sub) F hR.conf hR.cont hkf hbd.2 hR.opn hR.circ hS' h2
    have hla : ∀ q, lab νa (xw d g s0 a b i (W h1)) (mass (stateAt γ d g s0)) i q = (stateAt γ d g s0).prime i (h1 + q) := fun q => by
      rw [ea1, prime_eq, prime_eq]; exact lab_add hm hC hta i h1 q
    obtain ⟨-, l2⟩ := labels hR hm hC hreg.1 hreg.2.1 htr (H := h - h1) (by linarith [hh1.2])
      (by linarith [hh1.1, ih.2, side_le (γ := γ) (d := d) (g := g) (s := s0) i]) i fun q hq => by
        rw [hla]
        have iq : h1 + q ∈ Ioo 0 (sideValue (splitAt γ d g s0) i) := ⟨by linarith [hh1.1, hq.1], by linarith [hq.2, ih.2]⟩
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
    rw [show xw d g s0 a b i (W L) = (stateAt γ d g s0).prime i L from (hW.eq L iL).symm]
    have hne : (𝓝[Ioo L h] L).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hL]; infer_instance
    have t1 : Tendsto (fun q => pk d g s0 n (lab νc e m i (q - h))) (𝓝[Ioo L h] L) (𝓝 (pk d g s0 n (lab νc e m i (L - h)))) :=
      (r1 _ (mem_closedBall_zero_iff.2 (show ‖lab νc e m i (L - h)‖ = 1 from P91.label_mem _ hR0.nb _).le)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hlabc.tendsto L).mono_left nhdsWithin_le_nhds, Eventually.of_forall fun q =>
          mem_closedBall_zero_iff.2 (show ‖lab νc e m i (q - h)‖ = 1 from P91.label_mem _ hR0.nb _).le⟩)
    have t2 : Tendsto ((stateAt γ d g s0).prime i) (𝓝[Ioo L h] L) (𝓝 ((stateAt γ d g s0).prime i L)) :=
      ((prime_cont hd hg hm hC i).tendsto L).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).symm
  have hpe : lab νc e m i (L - h) = p := P.one_root hA (P91.label_mem _ hR0.nb _) i3 hroot hin
  have hfin : lab νc p m i (h - L) = e := by
    rw [← hpe, lab_add hper hreg hR0.nb, show L - h + (h - L) = 0 by ring, lab_zero]
  rw [hfin, hxc]
  have eh : xw d g s0 a b i (W h) = (stateAt γ d g s0).prime i h := (hW.eq h ih).symm
  constructor
  · show tch d g s0 ((stateAt γ d g s0).prime i h) = _
    rw [r3 e (le_of_eq hR0.nb), hR0.tgt, eh]
  · show primeAccess (tch d g s0) ((stateAt γ d g s0).prime i h) = _
    rw [access_comp (A := tch d g s0) hR0 hR0.nb (by rw [hR0.tgt]; exact hR0.mem) r3, hR0.tgt, eh]

end Good

end CriticalFK.P114
