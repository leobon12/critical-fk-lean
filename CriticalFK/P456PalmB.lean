import CriticalFK.P456Palm

/-! # P456. The formula for one excursion: proof -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide)
open P143 (shift back shift_val leftNeBot)

variable {μ : Measure SP} {H : E → ℝ × E → E → ℝ≥0∞}

/-- The minimum of the reversed path. -/
lemma At.back_at {s g : ℝ≥0} {w : SP} (h : At s w g) : At s (P143.back s w) (s - g) := by
  have hs := h.pos.trans h.lt
  have hlt : s - g < s := tsub_lt_self hs h.pos
  have hgs : s - (s - g) = g := tsub_tsub_cancel_of_le h.lt.le
  have e : mn s (P143.back s w) = mn s w - w.val s := by
    refine le_antisymm ?_ ((le_mn_iff hs).2 fun r hr => ?_)
    · have := mn_le hlt (P143.back s w)
      rwa [back_lt hlt, hgs, h.left] at this
    · rw [back_lt hr]; linarith [mn_le_left (tsub_pos_of_lt hr) tsub_le_self w]
  refine ⟨tsub_pos_of_lt h.lt, hlt, ?_, ?_, fun r hr hne => ?_, fun r h0 hr hne => ?_⟩
  · rw [back_lt hlt, hgs, h.left, e]
  · rw [P143.back_leftLim (tsub_pos_of_lt h.lt) tsub_le_self, hgs, h.val, e]
  · rw [back_lt hr, e]
    refine sub_lt_sub_right (h.gtl _ (tsub_pos_of_lt hr) tsub_le_self fun h' => hne ?_) _
    rw [← h', tsub_tsub_cancel_of_le hr.le]
  · rw [P143.back_leftLim h0 hr, e]
    refine sub_lt_sub_right (h.gt _ (tsub_lt_self hs h0) fun h' => hne ?_) _
    rw [← h', tsub_tsub_cancel_of_le hr]

/-- The excursion `d` with the rest of the path, at the time `r` after `d`. -/
def Xi (H : E → ℝ × E → E → ℝ≥0∞) (b : E) (y : ℝ × E) (v : SP) (r : ℝ≥0) : ℝ≥0∞ := H b y (pre r v) * ew (pre r (back r v))
def Ph (H : E → ℝ × E → E → ℝ≥0∞) (b : E) (y : ℝ × E) (v : SP) : ℝ≥0∞ := ∫⁻ r, Xi H b y v r ∂leb

section
variable (hH : Measurable fun p : E × (ℝ × E) × E => H p.1 p.2.1 p.2.2)
include hH

lemma meas_Xi {X : Type*} [MeasurableSpace X] {b : X → E} {y : X → ℝ × E} {v : X → SP} {r : X → ℝ≥0} (hb : Measurable b)
    (hy : Measurable y) (hv : Measurable v) (hr : Measurable r) : Measurable fun a => Xi H (b a) (y a) (v a) (r a) :=
  (hH.comp (hb.prodMk (hy.prodMk (meas_pre' hr hv)))).mul (meas_ew.comp (meas_pre' hr (meas_back' hr hv)))

lemma meas_Ph {X : Type*} [MeasurableSpace X] {b : X → E} {y : X → ℝ × E} {v : X → SP} (hb : Measurable b)
    (hy : Measurable y) (hv : Measurable v) : Measurable fun a => Ph H (b a) (y a) (v a) :=
  (meas_Xi hH (hb.comp measurable_fst) (hy.comp measurable_fst) (hv.comp measurable_fst) measurable_snd).lintegral_prod_right'

lemma lint_Ph (hμ : IsCauchySide μ) (b : E) (y : ℝ × E) : ∫⁻ v, Ph H b y v ∂μ = ∫⁻ e2, H b y e2 ∂BB μ := by
  have := hμ.prob
  have := sf_BB hμ
  unfold Ph
  rw [lintegral_lintegral_swap (meas_Xi hH measurable_const measurable_const measurable_fst measurable_snd).aemeasurable]
  have h2 : Measurable fun e2 : E => H b y e2 := hH.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (split2 (F := fun e e' => H b y e * ew e') ((h2.comp measurable_fst).mul (meas_ew.comp measurable_snd)) hμ).trans ?_
  refine lintegral_congr fun e => ?_
  rw [lintegral_const_mul _ meas_ew, lint_ew hμ, mul_one]

/-- The excursions of the piece `pre s w`, seen on the path `w`. -/
lemma sD_pre {s : ℝ≥0} (hs : 0 < s) {w : SP} (h : Fix s w) :
    sD H (pre s w) * ew (pre s (back s w)) =
      ∑' n, (en w n).elim 0 fun d => if d < s then Xi H (pre d w) (exc d w) (shift d w) (s - d) else 0 := by
  obtain ⟨g, hg⟩ := h.at hs
  have hA := h.good.ad
  rw [sum_en hA, sD, sum_en (hg.ad hA), ← ENNReal.tsum_mul_right,
    tsum_subtype (D (pre s w).2) fun d => H (bef d (pre s w)) (exc d (pre s w).2) (aft d (pre s w)) * ew (pre s (back s w)),
    tsum_subtype (D w) fun d => if d < s then Xi H (pre d w) (exc d w) (shift d w) (s - d) else 0]
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ D w
  · rw [indicator_of_mem hd]
    by_cases hds : d < s
    · have hdg := (hg.D_lt hd).1 hds
      obtain ⟨g1, h1⟩ := hA d hd
      obtain ⟨e1, e2, e3⟩ := hg.parts hdg h1 h1.back_at
      rw [indicator_of_mem (hg.D_pre.2 ⟨hd, hds⟩), ite_eq_left hds, e1, e2, e3, Xi, hg.pre_back hg.back_at hdg]
    · rw [ite_eq_right hds, indicator_of_notMem fun h => hds (hg.D_pre.1 h).2]
  · rw [indicator_of_notMem hd, indicator_of_notMem fun h => hd (hg.D_pre.1 h).1]

/-- One excursion on the path itself. -/
def KK (H : E → ℝ × E → E → ℝ≥0∞) (w : SP) : ℝ≥0∞ := ∑' n, (en w n).elim 0 fun d => Ph H (pre d w) (exc d w) (shift d w)

lemma meas_KK : Measurable (KK H) := by
  unfold KK
  exact .tsum fun n => measurable_elim (measurable_pi_iff.1 meas_en n) measurable_const
    (meas_Ph hH (meas_pre' measurable_snd measurable_fst) (meas_exc measurable_snd measurable_fst) (meas_shift' measurable_snd measurable_fst))

lemma step1 (hμ : IsCauchySide μ) : ∫⁻ e, sD H e ∂BB μ = ∫⁻ w, KK H w ∂μ := by
  have := hμ.prob
  have := sf_BB hμ
  have e1 : ∫⁻ e, sD H e ∂BB μ = ∫⁻ s, ∫⁻ w, sD H (pre s w) * ew (pre s (back s w)) ∂μ ∂leb := by
    rw [split2 (F := fun e e' => sD H e * ew e') (((meas_sD hH).comp measurable_fst).mul (meas_ew.comp measurable_snd)) hμ]
    refine lintegral_congr fun e => ?_
    rw [lintegral_const_mul _ meas_ew, lint_ew hμ, mul_one]
  have hm : Measurable fun p : ℝ≥0 × SP => ∑' n, (en p.2 n).elim 0 fun d =>
      if d < p.1 then Xi H (pre d p.2) (exc d p.2) (shift d p.2) (p.1 - d) else 0 := by
    refine .tsum fun n => measurable_elim ((measurable_pi_iff.1 meas_en n).comp measurable_snd) measurable_const ?_
    have m2 : Measurable fun q : (ℝ≥0 × SP) × ℝ≥0 => q.1.2 := measurable_snd.comp measurable_fst
    have m1 : Measurable fun q : (ℝ≥0 × SP) × ℝ≥0 => q.1.1 := measurable_fst.comp measurable_fst
    exact .ite (measurableSet_lt measurable_snd m1) (meas_Xi hH (meas_pre' measurable_snd m2) (meas_exc measurable_snd m2)
      (meas_shift' measurable_snd m2) (m1.sub measurable_snd)) measurable_const
  have e2 : ∫⁻ s, ∫⁻ w, sD H (pre s w) * ew (pre s (back s w)) ∂μ ∂leb = ∫⁻ s, ∫⁻ w, (∑' n, (en w n).elim 0 fun d =>
      if d < s then Xi H (pre d w) (exc d w) (shift d w) (s - d) else 0) ∂μ ∂leb := by
    refine lintegral_congr_ae ?_
    filter_upwards [leb_pos] with s hs
    exact lintegral_congr_ae ((ae_fix hμ hs).mono fun w hw => sD_pre hH hs hw)
  rw [e1, e2, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun w => ?_
  have hx : ∀ d, Measurable fun r => Xi H (pre d w) (exc d w) (shift d w) r := fun d =>
    meas_Xi hH measurable_const measurable_const measurable_const measurable_id
  rw [KK, lintegral_tsum fun n => ?_]
  · refine tsum_congr fun n => ?_
    cases en w n with
    | none => change ∫⁻ _, (0 : ℝ≥0∞) ∂leb = 0; exact lintegral_zero
    | some d =>
      change ∫⁻ s, (if d < s then Xi H (pre d w) (exc d w) (shift d w) (s - d) else 0) ∂leb = _
      change _ = Ph H (pre d w) (exc d w) (shift d w)
      rw [Ph, ← leb_from (hx d) d, ← lintegral_indicator measurableSet_Ioi]
      rfl
  · cases en w n with
    | none => exact aemeasurable_const
    | some d => exact (Measurable.ite measurableSet_Ioi ((hx d).comp (measurable_id.sub_const d)) measurable_const).aemeasurable

/-- The path with one jump more at `d`. -/
lemma add_parts {z : ℝ≥0 × ℝ} (hz : 0 < z.1) {w : SP} (h : Fix z.1 w) :
    (z.1 ∈ D (add z w) ↔ 0 < -z.2 - (pre z.1 (back z.1 w)).1.1) ∧ pre z.1 (add z w) = pre z.1 w ∧
      exc z.1 (add z w) = (-z.2 - (pre z.1 (back z.1 w)).1.1, pre z.1 (back z.1 w)) ∧ shift z.1 (add z w) = shift z.1 w ∧
      0 ≤ (pre z.1 (back z.1 w)).1.1 := by
  obtain ⟨g, hg⟩ := h.at hz
  have ha : Ag z.1 0 (add z w) w := fun r hr => by
    change w.val r + (if z.1 ≤ r then z.2 else 0) = _
    rw [ite_eq_right (not_le.2 hr)]
  have hv : (add z w).val z.1 = w.val z.1 + z.2 := by
    change w.val z.1 + (if z.1 ≤ z.1 then z.2 else 0) = _
    rw [ite_eq_left le_rfl]
  have hh : (pre z.1 (back z.1 w)).1.1 = w.val z.1 - mn z.1 w := by
    rw [hg.back_at.pre_eq, (hg.back hg.back_at).2, back_lt hz, tsub_zero, h.cont]; ring
  have hm := ha.mn hz
  rw [add_zero] at hm
  refine ⟨?_, ha.pre hg, ?_, ?_, ?_⟩
  · rw [hh]
    unfold D
    rw [mem_ofPred_eq, hm, hv]
    exact ⟨fun h1 => by linarith [h1.2], fun h1 => ⟨hz, by linarith⟩⟩
  · rw [hh, exc, ha.back.pre hg.back_at, hm, hv]
    congr 1; ring
  · refine Subtype.ext (funext fun t => ?_)
    rw [shift_val, shift_val, hv]
    change w.val (z.1 + t) + (if z.1 ≤ z.1 + t then z.2 else 0) - _ = _
    rw [ite_eq_left le_self_add]; ring
  · rw [hh]; linarith [h.lt hz]

lemma step2 (hμ : IsCauchySide μ) : ∫⁻ w, KK H w ∂μ = ∫⁻ z, ∫⁻ w, (if 0 < -z.2 - (pre z.1 (back z.1 w)).1.1 then
    ∫⁻ e2, H (pre z.1 w) (-z.2 - (pre z.1 (back z.1 w)).1.1, pre z.1 (back z.1 w)) e2 ∂BB μ else 0) ∂μ ∂leb.prod nuC := by
  have := hμ.prob
  have := sf_BB hμ
  have hF : Measurable fun q : (ℝ≥0 × ℝ) × SP => if q.1.1 ∈ D q.2 then Ph H (pre q.1.1 q.2) (exc q.1.1 q.2) (shift q.1.1 q.2) else 0 := by
    have m1 : Measurable fun q : (ℝ≥0 × ℝ) × SP => q.1.1 := measurable_fst.comp measurable_fst
    exact .ite (measSet_D m1 measurable_snd) (meas_Ph hH (meas_pre' m1 measurable_snd) (meas_exc m1 measurable_snd) (meas_shift' m1 measurable_snd))
      measurable_const
  rw [mecke hμ hF (meas_KK hH) ?_]
  · refine lintegral_congr_ae ?_
    have h0 : ∀ᵐ z ∂leb.prod nuC, 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae leb_pos
    filter_upwards [h0] with z hz
    -- the function of the past and of the future
    let F : SP → SP → ℝ≥0∞ := fun u v => if 0 < -z.2 - (pre z.1 (back z.1 u)).1.1 then
      Ph H (pre z.1 u) (-z.2 - (pre z.1 (back z.1 u)).1.1, pre z.1 (back z.1 u)) v else 0
    have mp : Measurable fun u : SP => pre z.1 (back z.1 u) := meas_pre' measurable_const (meas_back' measurable_const measurable_id)
    have ml : Measurable fun u : SP => -z.2 - (pre z.1 (back z.1 u)).1.1 := measurable_const.sub (measurable_fst.comp (measurable_fst.comp mp))
    have mF : Measurable (Function.uncurry F) :=
      .ite (measurableSet_lt measurable_const (ml.comp measurable_fst)) (meas_Ph hH ((meas_pre' measurable_const measurable_id).comp measurable_fst)
        ((ml.prodMk mp).comp measurable_fst) measurable_snd) measurable_const
    have hst : ∀ᵐ w ∂μ, pre z.1 (stop z.1 w) = pre z.1 w ∧ pre z.1 (back z.1 (stop z.1 w)) = pre z.1 (back z.1 w) := by
      filter_upwards [ae_fix hμ hz] with w hw
      obtain ⟨g, hg⟩ := hw.at hz
      have ha : Ag z.1 0 (stop z.1 w) w := fun r hr => by rw [stop_val, min_eq_left hr.le, add_zero]
      exact ⟨ha.pre hg, ha.back.pre hg.back_at⟩
    calc _ = ∫⁻ w, F (stop z.1 w) (shift z.1 w) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_fix hμ hz, hst] with w hw hs
          obtain ⟨a1, a2, a3, a4, -⟩ := add_parts (H := H) hH hz hw
          simp only [F, hs.1, hs.2, a1, a2, a3, a4]
      _ = ∫⁻ w, ∫⁻ v, F (stop z.1 w) v ∂μ ∂μ := markov hμ z.1 mF
      _ = _ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hst] with w hs
          simp only [F, hs.1, hs.2]
          split_ifs
          · exact lint_Ph hH hμ _ _
          · simp
  · filter_upwards [ae_good hμ] with w hw
    rw [KK, sum_en hw.ad]
    exact (sum_D w (F := fun z => Ph H (pre z.1 w) (exc z.1 w) (shift z.1 w))
      (meas_Ph hH (meas_pre' measurable_fst measurable_const) (meas_exc measurable_fst measurable_const)
        (meas_shift' measurable_fst measurable_const))).symm

/-- **The formula for one excursion.** -/
theorem palm (hμ : IsCauchySide μ) : ∫⁻ e, sD H e ∂BB μ =
    ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ∫⁻ e2, H e1 (l, y) e2 ∂BB μ) ∂BB μ ∂BB μ := by
  have := hμ.prob
  have := sf_BB hμ
  let Ψ : E → ℝ × E → ℝ≥0∞ := fun b y => ∫⁻ e2, H b y e2 ∂BB μ
  have hΨ : Measurable fun p : E × (ℝ × E) => Ψ p.1 p.2 := by
    refine Measurable.lintegral_prod_right' (f := fun p : (E × (ℝ × E)) × E => H p.1.1 p.1.2 p.2) ?_
    exact hH.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hG : Measurable fun q : (ℝ≥0 × ℝ) × SP => if 0 < -q.1.2 - (pre q.1.1 (back q.1.1 q.2)).1.1 then
      Ψ (pre q.1.1 q.2) (-q.1.2 - (pre q.1.1 (back q.1.1 q.2)).1.1, pre q.1.1 (back q.1.1 q.2)) else 0 := by
    have m1 : Measurable fun q : (ℝ≥0 × ℝ) × SP => q.1.1 := measurable_fst.comp measurable_fst
    have m2 : Measurable fun q : (ℝ≥0 × ℝ) × SP => pre q.1.1 (back q.1.1 q.2) := meas_pre' m1 (meas_back' m1 measurable_snd)
    have m3 : Measurable fun q : (ℝ≥0 × ℝ) × SP => -q.1.2 - (pre q.1.1 (back q.1.1 q.2)).1.1 :=
      (measurable_snd.comp measurable_fst).neg.sub (measurable_fst.comp (measurable_fst.comp m2))
    exact .ite (measurableSet_lt measurable_const m3) (hΨ.comp ((meas_pre' m1 measurable_snd).prodMk (m3.prodMk m2))) measurable_const
  rw [step1 hH hμ, step2 hH hμ, lintegral_prod _ hG.lintegral_prod_right'.aemeasurable]
  have hU : Measurable (Function.uncurry fun (b y : E) => ∫⁻ l : ℝ in Ioi (0 : ℝ), jd l y.1.1 * Ψ b (l, y)) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (E × E) × ℝ => jd p.2 p.1.2.1.1 * Ψ p.1.1 (p.2, p.1.2)) ?_
    exact (meas_jd.comp (measurable_snd.prodMk (by fun_prop))).mul
      (hΨ.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  refine Eq.trans ?_ (split2 hU hμ)
  refine lintegral_congr_ae ?_
  filter_upwards [leb_pos] with d hd
  have hG' : Measurable (Function.uncurry fun (x : ℝ) (w : SP) => if 0 < -x - (pre d (back d w)).1.1 then
      Ψ (pre d w) (-x - (pre d (back d w)).1.1, pre d (back d w)) else 0) :=
    hG.comp (((measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  refine (lintegral_lintegral_swap hG'.aemeasurable).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_fix hμ hd] with w hw
  have h0 := (add_parts (H := H) hH (z := (d, 0)) hd hw).2.2.2.2
  exact lint_nuC _ h0 (G := fun l => Ψ (pre d w) (l, pre d (back d w))) (hΨ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))

end

end CriticalFK.P456
