import CriticalFK.P472Test
import CriticalFK.P114Untouched
import CriticalFK.P114Protect

/-! P472, part 5: an untouched prefix is inherited, a touched one shortens the side: `P114Untouched` and `P114Protect` for `γ = 2`, with the
critical transport of the boundary measure. What is used of one run is the structure `Sound4`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P472
open CriticalFK.S05
open P114
open S04 (CircleLength)
open P112 (Cht Marks)
open P104 (LM)
open P106 (Gen drv)
open QuantumZipper (H fwdMap)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

variable {d : MarkedD} {g : Geometry}

theorem fine_boundary4 {s : ℝ≥0} (H : Good4 (kf 2 (stateAt 2 d g s))) :
    (stateAt 2 d g s).boundary = LM 2 (kf 2 (stateAt 2 d g s)) ∧ 0 < P114.mass (stateAt 2 d g s) ∧
      CircleLength (stateAt 2 d g s).boundary (P114.mass (stateAt 2 d g s)) := by
  obtain ⟨l, hl, h1⟩ := H.len
  have h2 := good_circle H.atom h1
  have := P91.CircleLength.finite h2
  have e : (stateAt 2 d g s).boundary = LM 2 (kf 2 (stateAt 2 d g s)) := by
    rw [boundary_eq, P91.finiteVersion_coe]
  have e2 : P114.mass (stateAt 2 d g s) = l := by
    unfold P114.mass; rw [e, h2.2.1, ENNReal.toReal_ofReal hl.le]
  rw [e2, e]; exact ⟨rfl, hl, h2⟩

theorem cr_ne {k : HField} (h : S04.halfLength 2 k ≠ 0) : P291.cr k ≠ 0 := fun h0 => h (by rw [half_eq, h0, smul_zero])

/-- **An untouched prefix has the same labels, accesses and measure later.** -/
theorem untouched4 (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {s u : ℝ≥0}
    (hsu : s ≤ u) (HA : Good4 (kf 2 (stateAt 2 d g s))) (HB : 0 < P114.mass (stateAt 2 d g u)) {h : ℝ} (hh : 0 < h)
    (hL : h < P114.mass (stateAt 2 d g s)) (i : Bool)
    (hdis : Disjoint ((stateAt 2 d g s).prime i '' Icc 0 h) (closure (IGBlueprint.D ∩
      (stateAt 2 d g s).chart ⁻¹' (parentTrace d g '' Ioc s u)))) :
    h < P114.mass (stateAt 2 d g u) ∧
    (∀ q ∈ Icc 0 h, rel d g s u ((stateAt 2 d g u).prime i q) = (stateAt 2 d g s).prime i q ∧
      (stateAt 2 d g u).point i q = (stateAt 2 d g s).point i q ∧
      primeAccess (stateAt 2 d g u).chart ((stateAt 2 d g u).prime i q) =
        primeAccess (stateAt 2 d g s).chart ((stateAt 2 d g s).prime i q)) ∧
    prefixMeasure (stateAt 2 d g s) i h = prefixMeasure (stateAt 2 d g u) i h := by
  set a := stateAt 2 d g s with ha
  set b := stateAt 2 d g u with hb
  obtain ⟨eA, mA, cA⟩ := fine_boundary4 HA
  obtain ⟨eB, nB⟩ := pos_boundary HB
  have hta := (tgt_spec hd hg h0 s).1
  have htb := (tgt_spec hd hg h0 u).1
  have pa : ∀ q, a.prime i q = lab a.boundary (tgt d g s) (P114.mass a) i q := prime_eq s i
  have pb : ∀ q, b.prime i q = lab b.boundary (tgt d g u) (P114.mass b) i q := prime_eq u i
  have hcont : Continuous (a.prime i) := by
    have h1 := P91.label_cont mA cA hta
    refine h1.comp (g := S04.boundaryLabel a.boundary (tgt d g s)) (f := fun q : ℝ => (if i then q else -q) / mass a) ?_
    cases i <;> simp <;> fun_prop
  have na : ∀ q, ‖a.prime i q‖ = 1 := fun q => P91.label_mem _ hta _
  have nb : ∀ q, ‖b.prime i q‖ = 1 := fun q => P91.label_mem _ htb _
  obtain ⟨O, hCO, hR⟩ := run_rel hd hg h0 hsu (isCompact_Icc.image hcont)
    (isPreconnected_Icc.image _ hcont.continuousOn) (by rintro _ ⟨q, -, rfl⟩; exact na q)
    ⟨0, ⟨le_rfl, hh.le⟩, by rw [pa, lab_zero]⟩ hdis
  obtain ⟨-, -, r3, -⟩ := rel_spec hd hg h0 hsu
  have htr : Transports (rel d g s u) O a.boundary b.boundary := fun S hS h1 => by
    rw [eA, eB]
    exact transport HA hR.conf hR.cont (kf_rel hd hg h0 hsu) (cr_ne nB) hR.opn hR.circ hS h1
  obtain ⟨l1, l2⟩ := labels hR mA cA (by rw [eB]; exact LM_off _ _)
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm htr hh hL i fun q hq => by
      rw [← pa]; exact hCO (mem_image_of_mem _ hq)
  have key : ∀ q ∈ Icc 0 h, rel d g s u (b.prime i q) = a.prime i q := fun q hq => by rw [pa, pb]; exact l2 q hq
  refine ⟨l1, fun q hq => ⟨key q hq, ?_, ?_⟩, ?_⟩
  · show tch d g u (b.prime i q) = tch d g s (a.prime i q)
    rw [r3 _ (nb q).le, key q hq]
  · have := access_comp (A := tch d g s) (B := tch d g u) hR (nb q)
      (by rw [key q hq]; exact hCO (mem_image_of_mem _ hq)) r3
    rw [key q hq] at this
    exact this
  · refine prefix_map hR htr (tch_cht hd hg h0 s).cont r3 (isCompact_Icc.image hcont).isClosed hCO
      (by rintro _ ⟨q, -, rfl⟩; exact na q) (by rintro _ ⟨q, -, rfl⟩; exact nb q) ?_
    rw [image_image]; exact image_congr fun q hq => key q hq

/-- All that is used of one run at `κ = 4`. -/
structure Sound4 (d : MarkedD) (g : Geometry) : Prop where
  marks : Marks d
  gen : Gen g
  /-- a swallowed interval contains two points swallowed at one time -/
  pair : ∀ (i : Bool) (r T : ℝ≥0) {y₁ y₂ : ℝ}, 0 ≤ y₁ → y₁ < y₂ →
    (∀ y ∈ Ioo y₁ y₂, ¬ Alv (shiftDrive (drv g) r) (sg i * y) T) →
    ∃ q q' : ℝ, ∃ ρ : ℝ≥0, y₁ < q ∧ q < q' ∧ q' < y₂ ∧ ρ ≤ T ∧ RealSwallowAt (shiftDrive (drv g) r) (sg i * q) ρ ∧
      RealSwallowAt (shiftDrive (drv g) r) (sg i * q') ρ
  clock : ClockOK 2 d g
  /-- at the quantum time of a cut the completed graph stops at the cut -/
  comp : ∀ n x, rawCut 2 d g n = some x → ((quantumClock 2 d g x.time).toNNReal : ℝ≥0∞) < duration 2 d g →
    completeAt 2 d g (quantumClock 2 d g x.time).toNNReal = x.time
  /-- two cuts at one quantum time are the same -/
  uniq : ∀ n m x y, rawCut 2 d g n = some x → rawCut 2 d g m = some y →
    ((quantumClock 2 d g x.time).toNNReal : ℝ≥0∞) < duration 2 d g →
    quantumClock 2 d g y.time = quantumClock 2 d g x.time → n = m

/-- **The label of the last swallowed point bounds the side after the cut.** -/
theorem side_after (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {i : Bool} (F : Good4 (kf 2 (stateAt 2 d g s)))
    (F' : Good4 (kf 2 (stateAt 2 d g (s + ρ)))) {a b : ℝ} (hA : Aff d g s a b) {W : ℝ → ℝ} (hW : Scale 2 d g s a b i W)
    {qY : ℝ} (hqY : qY ∈ Ioo 0 (sideValue (splitAt 2 d g s) i))
    (hsw : RealSwallowAt (shiftDrive (drv g) s) (sg i * W qY) ρ)
    (hal : ∀ y > W qY, Alv (shiftDrive (drv g) s) (sg i * y) ρ) : sideValue (splitAt 2 d g (s + ρ)) i ≤ qY := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨-, hm, hC⟩ := fine_boundary4 F
  obtain ⟨-, hm', hC'⟩ := fine_boundary4 F'
  obtain ⟨a', b', hA'⟩ := exists_aff hd hg (s + ρ)
  obtain ⟨W', hW'⟩ := exists_scale hd hg hA' hm' hC' i
  obtain ⟨mid, hmid1, hmid2⟩ := exists_between hlt
  have hmid : mid ∈ Ioo 0 (sideValue (splitAt 2 d g (s + ρ)) i) := ⟨hqY.1.trans hmid1, hmid2⟩
  obtain ⟨y', hy1, hy2, hy3⟩ := near hS hS0 i (hW.pos qY hqY) hsw (hW'.pos mid hmid)
  have hy0 : 0 < y' := (hW.pos qY hqY).trans hy1
  obtain ⟨q, hq, rfl⟩ := hW.onto y' hy0
  have hqq : q < qY := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · rw [k] at hy1; exact lt_irrefl _ hy1
    · exact lt_asymm hy1 (hW.anti qY hqY q hq k)
  have hun : ¬ Touched 2 d g i q s (s + ρ) := fun ht => by
    obtain ⟨q1, h1, h2, h3⟩ := ht.dead hd hg le_self_add hA hW hq.2
    refine h3 ?_
    rw [NNReal.coe_add, add_sub_cancel_left]
    refine hal _ (hy1.trans_le ?_)
    rcases h2.eq_or_lt with k | k
    · rw [k]
    · exact (hW.anti q1 ⟨h1, h2.trans_lt hq.2⟩ q hq k).le
  have hdis := not_not.1 hun
  have hu := (untouched4 hd hg.tame hg.full0 le_self_add F hm' hq.1 (hq.2.trans_le (side_le i)) i hdis).2.1 q ⟨hq.1.le, le_rfl⟩
  have hcont := prime_cont hd hg hm hC i
  obtain ⟨O, hCO, hR⟩ := run_rel hd hg.tame hg.full0 (le_self_add : s ≤ s + ρ) (isCompact_Icc.image hcont)
    (isPreconnected_Icc.image _ hcont.continuousOn) (by rintro _ ⟨q, -, rfl⟩; exact prime_norm hd hg s i q)
    ⟨0, ⟨le_rfl, hq.1.le⟩, prime_zero s i⟩ hdis
  have hq' : q ∈ Ioo 0 (sideValue (splitAt 2 d g (s + ρ)) i) := ⟨hq.1, hqq.trans hlt⟩
  have e1 : rel d g s (s + ρ) (pp (tgt d g (s + ρ)) (a' * (sg i * W' q) + b')) = (stateAt 2 d g s).prime i q := by
    rw [← hW'.eq q hq']; exact hu.1
  have e2 := rel_line hd hg hA hA' hy2
  rw [← hW.eq q hq] at e2
  have ht' := (tgt_spec hd hg.tame hg.full0 (s + ρ)).1
  have e3 := pp_inj ht' (hR.inj (pp_norm ht' _) (pp_norm ht' _)
    (by rw [e1]; exact hCO (mem_image_of_mem _ ⟨hq.1.le, le_rfl⟩)) (e1.trans e2.symm))
  have e4 : sg i * W' q = (fwdMap (shiftDrive (drv g) s) ρ ((sg i * W q : ℝ) : ℂ)).re :=
    mul_left_cancel₀ hA'.pos.ne' (add_right_cancel e3)
  have e5 : W' q = rl (shiftDrive (drv g) s) i ρ (W q) := by
    unfold rl; rw [← e4]; cases i <;> simp [sg]
  rw [← e5] at hy3
  exact lt_asymm hy3 (hW'.anti q hq' mid hmid (hqq.trans hmid1))

/-- **A swallowed label gives a cut after which the side is short.** -/
theorem shorten_dead (S : Sound4 d g) {s T : ℝ≥0} {i : Bool} (F : Good4 (kf 2 (stateAt 2 d g s)))
    {a b : ℝ} (hA : Aff d g s a b) {W : ℝ → ℝ} (hW : Scale 2 d g s a b i W)
    {h h' : ℝ} (hh : h < h') (h0 : 0 < h) (hL : h' ≤ sideValue (splitAt 2 d g s) i)
    {q : ℝ} (q1 : 0 < q) (q2 : q ≤ h) (q3 : ¬ Alv (shiftDrive (drv g) s) (sg i * W q) T) :
    ∃ n x, rawCut 2 d g n = some x ∧ s < x.time ∧ x.time ≤ s + T ∧
      (Good4 (kf 2 (stateAt 2 d g x.time)) → sideValue (splitAt 2 d g x.time) i < h') := by
  have hd := S.marks
  have hg := S.gen
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨k, k1, k2⟩ := exists_between hh
  have ih : h ∈ Ioo 0 (sideValue (splitAt 2 d g s) i) := ⟨h0, hh.trans_le hL⟩
  have ik : k ∈ Ioo 0 (sideValue (splitAt 2 d g s) i) := ⟨h0.trans k1, k2.trans_le hL⟩
  have iq : q ∈ Ioo 0 (sideValue (splitAt 2 d g s) i) := ⟨q1, q2.trans_lt (hh.trans_le hL)⟩
  have hle : W h ≤ W q := by
    rcases q2.eq_or_lt with e | e
    · rw [e]
    · exact (hW.anti q iq h ih e).le
  have hdead : ∀ y ∈ Ioo (W k) (W h), ¬ Alv (shiftDrive (drv g) s) (sg i * y) T := fun y hy k' =>
    q3 (alv_mono hS hS0 i T.coe_nonneg ((hW.pos k ik).trans hy.1) (hy.2.le.trans hle) k')
  obtain ⟨p, p', ρ, r1, r2, -, r4, r5, r6⟩ := S.pair i s T (hW.pos k ik).le (hW.anti h ih k ik k1) hdead
  have hp : 0 < p := (hW.pos k ik).trans r1
  obtain ⟨n, x, hx, e⟩ := cut_of_two hd hg 2 s i hp r2 r5 r6
  refine ⟨n, x, hx, ?_, ?_, fun F' => ?_⟩
  · rw [e]; exact lt_add_of_pos_right s (by exact_mod_cast r5.1)
  · rw [e]; exact add_le_add_right r4 s
  rw [e] at F' ⊢
  obtain ⟨Y, hY1, hY2, hY3⟩ := swallow_last hS hS0 i (hp.trans r2) r6
  obtain ⟨qY, hqY, rfl⟩ := hW.onto Y ((hp.trans r2).trans_le hY1)
  refine (side_after hd hg F F' hA hW hqY hY2 hY3).trans_lt (lt_trans ?_ k2)
  by_contra c
  have hk : W k < W qY := (r1.trans r2).trans_le hY1
  rcases (not_lt.1 c).eq_or_lt with c | c
  · rw [c] at hk; exact lt_irrefl _ hk
  · exact lt_asymm hk (hW.anti k ik qY hqY c)

/-- **A touched prefix gives a cut after which the side is short.** -/
theorem shorten (S : Sound4 d g) {s u : ℝ≥0} (hsu : s ≤ u) {i : Bool} (F : Good4 (kf 2 (stateAt 2 d g s)))
    {h h' : ℝ} (hh : h < h') (h0 : 0 < h) (hL : h' ≤ sideValue (splitAt 2 d g s) i) (ht : Touched 2 d g i h s u) :
    ∃ n x, rawCut 2 d g n = some x ∧ s < x.time ∧ x.time ≤ u ∧
      (Good4 (kf 2 (stateAt 2 d g x.time)) → sideValue (splitAt 2 d g x.time) i < h') := by
  obtain ⟨-, hm, hC⟩ := fine_boundary4 F
  obtain ⟨a, b, hA⟩ := exists_aff S.marks S.gen s
  obtain ⟨W, hW⟩ := exists_scale S.marks S.gen hA hm hC i
  obtain ⟨T, rfl⟩ := exists_add_of_le hsu
  obtain ⟨q, q1, q2, q3⟩ := ht.dead S.marks S.gen hsu hA hW (hh.trans_le hL)
  rw [NNReal.coe_add, add_sub_cancel_left] at q3
  exact shorten_dead S F hA hW hh h0 hL q1 q2 q3

end CriticalFK.P472
