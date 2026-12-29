import CriticalFK.P114Scale
import CriticalFK.P114Match

/-! P114: **a touched prefix shortens the side** (pp. 45-46): if the trace after a state approaches the prefix `[0, h]`
of a side and `h < h'`, `h'` at most the length of this side, then there is a recorded cut in between, at whose time the
side is shorter than `h'`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open S04 (CircleLength)
open P112 (Marks)
open P106 (Gen drv)
open P104 (Fine)
open QuantumZipper (H fwdMap)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

theorem prime_cont (hd : Marks d) (hg : Gen g) {s : ℝ≥0} (hm : 0 < mass (stateAt γ d g s))
    (hC : CircleLength (stateAt γ d g s).boundary (mass (stateAt γ d g s))) (i : Bool) : Continuous ((stateAt γ d g s).prime i) := by
  have h1 := P91.label_cont hm hC (tgt_spec hd hg.tame hg.full0 s).1
  refine h1.comp (g := S04.boundaryLabel (stateAt γ d g s).boundary (tgt d g s))
    (f := fun q : ℝ => (if i then q else -q) / mass (stateAt γ d g s)) ?_
  cases i <;> simp <;> fun_prop

theorem prime_norm (hd : Marks d) (hg : Gen g) (s : ℝ≥0) (i : Bool) (q : ℝ) : ‖(stateAt γ d g s).prime i q‖ = 1 :=
  P91.label_mem _ (tgt_spec hd hg.tame hg.full0 s).1 _

theorem prime_zero (s : ℝ≥0) (i : Bool) : (stateAt γ d g s).prime i 0 = tgt d g s := by rw [prime_eq, lab_zero]

theorem sgy_ne (i : Bool) {y : ℝ} (hy : 0 < y) : sg i * y ≠ 0 := by cases i <;> simp [sg, hy.ne']

theorem sg_inj (i : Bool) {x y : ℝ} (h : sg i * x = sg i * y) : x = y := by cases i <;> simpa [sg] using h

/-- The side is at most the whole boundary. -/
theorem side_le {s : ℝ≥0} (i : Bool) : sideValue (splitAt γ d g s) i ≤ mass (stateAt γ d g s) := by
  have h1 : (S04.arcMeasure (stateAt γ d g s).boundary (stateAt γ d g s).source (stateAt γ d g s).target univ).toReal ≤
      mass (stateAt γ d g s) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    unfold S04.arcMeasure; rw [Measure.restrict_apply_univ]; exact measure_mono (subset_univ _)
  cases i
  · exact h1
  · show ((stateAt γ d g s).boundary univ).toReal - _ ≤ _
    exact sub_le_self _ ENNReal.toReal_nonneg

/-- The prefix `[0, h]` of the side `i` of the state at `s` is approached by the trace between `s` and `u`. -/
def Touched (γ : ℝ) (d : MarkedD) (g : Geometry) (i : Bool) (h : ℝ) (s u : ℝ≥0) : Prop :=
  ¬ Disjoint ((stateAt γ d g s).prime i '' Icc 0 h) (closure (IGBlueprint.D ∩
    (stateAt γ d g s).chart ⁻¹' (parentTrace d g '' Ioc s u)))

/-- A touched prefix contains a swallowed label. -/
theorem Touched.dead (hd : Marks d) (hg : Gen g) {s u : ℝ≥0} (hsu : s ≤ u) {a b : ℝ} (hA : Aff d g s a b) {i : Bool} {W : ℝ → ℝ}
    (hW : Scale γ d g s a b i W) {h : ℝ} (hh : h < sideValue (splitAt γ d g s) i) (ht : Touched γ d g i h s u) :
    ∃ q, 0 < q ∧ q ≤ h ∧ ¬ Alv (shiftDrive (drv g) s) (sg i * W q) ((u : ℝ) - s) := by
  obtain ⟨_, ⟨q, hq, rfl⟩, hx⟩ := not_disjoint_iff.1 ht
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0, prime_zero] at hx
    exact absurd hx (target_free hd hg s u)
  · have hq' : q ∈ Ioo 0 (sideValue (splitAt γ d g s) i) := ⟨h0, hq.2.trans_lt hh⟩
    rw [hW.eq q hq'] at hx
    exact ⟨q, h0, hq.2, touch_dead hd hg hA hsu (sgy_ne i (hW.pos q hq')) hx⟩

/-- **The label of the last swallowed point bounds the side after the cut.** -/
theorem side_after (hγ : Subcritical γ) (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {i : Bool} (F : Fine γ (kf γ (stateAt γ d g s)))
    (F' : Fine γ (kf γ (stateAt γ d g (s + ρ)))) {a b : ℝ} (hA : Aff d g s a b) {W : ℝ → ℝ} (hW : Scale γ d g s a b i W)
    {qY : ℝ} (hqY : qY ∈ Ioo 0 (sideValue (splitAt γ d g s) i))
    (hsw : RealSwallowAt (shiftDrive (drv g) s) (sg i * W qY) ρ)
    (hal : ∀ y > W qY, Alv (shiftDrive (drv g) s) (sg i * y) ρ) : sideValue (splitAt γ d g (s + ρ)) i ≤ qY := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨-, hm, hC⟩ := fine_boundary (P107.sub4 hγ) F
  obtain ⟨-, hm', hC'⟩ := fine_boundary (P107.sub4 hγ) F'
  obtain ⟨a', b', hA'⟩ := exists_aff hd hg (s + ρ)
  obtain ⟨W', hW'⟩ := exists_scale hd hg hA' hm' hC' i
  obtain ⟨mid, hmid1, hmid2⟩ := exists_between hlt
  have hmid : mid ∈ Ioo 0 (sideValue (splitAt γ d g (s + ρ)) i) := ⟨hqY.1.trans hmid1, hmid2⟩
  obtain ⟨y', hy1, hy2, hy3⟩ := near hS hS0 i (hW.pos qY hqY) hsw (hW'.pos mid hmid)
  have hy0 : 0 < y' := (hW.pos qY hqY).trans hy1
  obtain ⟨q, hq, rfl⟩ := hW.onto y' hy0
  have hqq : q < qY := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · rw [k] at hy1; exact lt_irrefl _ hy1
    · exact lt_asymm hy1 (hW.anti qY hqY q hq k)
  have hun : ¬ Touched γ d g i q s (s + ρ) := fun ht => by
    obtain ⟨q1, h1, h2, h3⟩ := ht.dead hd hg le_self_add hA hW hq.2
    refine h3 ?_
    rw [NNReal.coe_add, add_sub_cancel_left]
    refine hal _ (hy1.trans_le ?_)
    rcases h2.eq_or_lt with k | k
    · rw [k]
    · exact (hW.anti q1 ⟨h1, h2.trans_lt hq.2⟩ q hq k).le
  have hdis := not_not.1 hun
  have hu := (untouched (P107.sub4 hγ) hd hg.tame hg.full0 le_self_add F hm' hq.1 (hq.2.trans_le (side_le i)) i hdis).2.1 q ⟨hq.1.le, le_rfl⟩
  have hcont := prime_cont hd hg hm hC i
  obtain ⟨O, hCO, hR⟩ := run_rel hd hg.tame hg.full0 (le_self_add : s ≤ s + ρ) (isCompact_Icc.image hcont)
    (isPreconnected_Icc.image _ hcont.continuousOn) (by rintro _ ⟨q, -, rfl⟩; exact prime_norm hd hg s i q)
    ⟨0, ⟨le_rfl, hq.1.le⟩, prime_zero s i⟩ hdis
  have hq' : q ∈ Ioo 0 (sideValue (splitAt γ d g (s + ρ)) i) := ⟨hq.1, hqq.trans hlt⟩
  have e1 : rel d g s (s + ρ) (pp (tgt d g (s + ρ)) (a' * (sg i * W' q) + b')) = (stateAt γ d g s).prime i q := by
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
theorem shorten_dead (hγ : Subcritical γ) (S : Sound γ d g) {s T : ℝ≥0} {i : Bool} (F : Fine γ (kf γ (stateAt γ d g s)))
    {a b : ℝ} (hA : Aff d g s a b) {W : ℝ → ℝ} (hW : Scale γ d g s a b i W)
    {h h' : ℝ} (hh : h < h') (h0 : 0 < h) (hL : h' ≤ sideValue (splitAt γ d g s) i)
    {q : ℝ} (q1 : 0 < q) (q2 : q ≤ h) (q3 : ¬ Alv (shiftDrive (drv g) s) (sg i * W q) T) :
    ∃ n x, rawCut γ d g n = some x ∧ s < x.time ∧ x.time ≤ s + T ∧
      (Fine γ (kf γ (stateAt γ d g x.time)) → sideValue (splitAt γ d g x.time) i < h') := by
  have hd := S.marks
  have hg := S.nice.gen
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨k, k1, k2⟩ := exists_between hh
  have ih : h ∈ Ioo 0 (sideValue (splitAt γ d g s) i) := ⟨h0, hh.trans_le hL⟩
  have ik : k ∈ Ioo 0 (sideValue (splitAt γ d g s) i) := ⟨h0.trans k1, k2.trans_le hL⟩
  have iq : q ∈ Ioo 0 (sideValue (splitAt γ d g s) i) := ⟨q1, q2.trans_lt (hh.trans_le hL)⟩
  have hle : W h ≤ W q := by
    rcases q2.eq_or_lt with e | e
    · rw [e]
    · exact (hW.anti q iq h ih e).le
  have hdead : ∀ y ∈ Ioo (W k) (W h), ¬ Alv (shiftDrive (drv g) s) (sg i * y) T := fun y hy k' =>
    q3 (alv_mono hS hS0 i T.coe_nonneg ((hW.pos k ik).trans hy.1) (hy.2.le.trans hle) k')
  obtain ⟨p, p', ρ, r1, r2, -, r4, r5, r6⟩ := pair_of_dead S.nice S.calm i s T (hW.pos k ik).le (hW.anti h ih k ik k1) hdead
  have hp : 0 < p := (hW.pos k ik).trans r1
  obtain ⟨n, x, hx, e⟩ := cut_of_two hd hg γ s i hp r2 r5 r6
  refine ⟨n, x, hx, ?_, ?_, fun F' => ?_⟩
  · rw [e]; exact lt_add_of_pos_right s (by exact_mod_cast r5.1)
  · rw [e]; exact add_le_add_right r4 s
  rw [e] at F' ⊢
  obtain ⟨Y, hY1, hY2, hY3⟩ := swallow_last hS hS0 i (hp.trans r2) r6
  obtain ⟨qY, hqY, rfl⟩ := hW.onto Y ((hp.trans r2).trans_le hY1)
  refine (side_after hγ hd hg F F' hA hW hqY hY2 hY3).trans_lt (lt_trans ?_ k2)
  by_contra c
  have hk : W k < W qY := (r1.trans r2).trans_le hY1
  rcases (not_lt.1 c).eq_or_lt with c | c
  · rw [c] at hk; exact lt_irrefl _ hk
  · exact lt_asymm hk (hW.anti k ik qY hqY c)

/-- **A touched prefix gives a cut after which the side is short.** -/
theorem shorten (hγ : Subcritical γ) (S : Sound γ d g) {s u : ℝ≥0} (hsu : s ≤ u) {i : Bool} (F : Fine γ (kf γ (stateAt γ d g s)))
    {h h' : ℝ} (hh : h < h') (h0 : 0 < h) (hL : h' ≤ sideValue (splitAt γ d g s) i) (ht : Touched γ d g i h s u) :
    ∃ n x, rawCut γ d g n = some x ∧ s < x.time ∧ x.time ≤ u ∧
      (Fine γ (kf γ (stateAt γ d g x.time)) → sideValue (splitAt γ d g x.time) i < h') := by
  obtain ⟨-, hm, hC⟩ := fine_boundary (P107.sub4 hγ) F
  obtain ⟨a, b, hA⟩ := exists_aff S.marks S.nice.gen s
  obtain ⟨W, hW⟩ := exists_scale S.marks S.nice.gen hA hm hC i
  obtain ⟨T, rfl⟩ := exists_add_of_le hsu
  obtain ⟨q, q1, q2, q3⟩ := ht.dead S.marks S.nice.gen hsu hA hW (hh.trans_le hL)
  rw [NNReal.coe_add, add_sub_cancel_left] at q3
  exact shorten_dead hγ S F hA hW hh h0 hL q1 q2 q3

end CriticalFK.P114
