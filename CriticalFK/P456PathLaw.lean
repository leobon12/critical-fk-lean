import CriticalFK.P456GoodB
import CriticalFK.S42Statements

/-! # P456. The law of the pieces is the law of the bridge: tests of the path up to a fixed time -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide IsBridge Masses bridgeLaw)
open P143 (shift back shift_val leftNeBot)

variable {μ : Measure SP} {n1 : ℝ → ℝ → ℝ≥0∞} {M : ℝ × ℝ → Measure SP} {s t g : ℝ≥0} {w : SP} {a : ℝ}

/-- Integrals for the law of the bridge. -/
lemma lint_bridge (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : Measurable M) (hp : ∀ p, IsProbabilityMeasure (M p)) {H : E → ℝ≥0∞}
    (hH : Measurable H) : ∫⁻ q, H q ∂bridgeLaw n1 M = ∫⁻ p in S41.quadrant, n1 p.1 p.2 * ∫⁻ x, H (p, x) ∂M p := by
  let K : Kernel (ℝ × ℝ) SP := ⟨M, hM⟩
  have : IsMarkovKernel K := ⟨hp⟩
  have hm : Measurable fun p => (M p).map fun x => (p, x) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have e : (fun p => ((M p).map fun x => (p, x)) A) = fun p => K p (Prod.mk p ⁻¹' A) := funext fun p =>
      Measure.map_apply measurable_prodMk_left hA
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left hA
  have hI : Measurable fun p => ∫⁻ x, H (p, x) ∂M p := hH.lintegral_kernel_prod_right' (κ := K)
  have e : ∀ p, ∫⁻ q, H q ∂(M p).map (fun x => (p, x)) = ∫⁻ x, H (p, x) ∂M p := fun p => lintegral_map hH measurable_prodMk_left
  rw [bridgeLaw, Measure.lintegral_bind hm.aemeasurable hH.aemeasurable]
  simp only [e]
  exact lintegral_withDensity_eq_lintegral_mul _ hn hI

/-- The path from the height `a`. -/
def addc (a : ℝ) (w : SP) : SP := ⟨fun s => a + w.val s, w.2.continuous_comp (show Continuous fun x : ℝ => a + x by fun_prop)⟩
/-- The path from `a` stays positive up to `t`. -/
def Ps (t : ℝ≥0) (a : ℝ) (w : SP) : Prop := 0 < a + min (mn t w) (w.val t)

lemma mn_zero (w : SP) : mn 0 w = w.val 0 := by simp [mn]

lemma Ps_iff (ha : ∀ t, w.val t ≠ -a ∧ Function.leftLim w.val t ≠ -a) : (∀ s ≤ t, 0 < a + w.val s) ↔ Ps t a w := by
  constructor
  · intro h
    have h0 : 0 < a + mn t w := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with e | e
      · rw [← e, mn_zero]; exact h 0 zero_le
      · obtain ⟨u, hu, hu'⟩ := attained e w
        rcases hu' with ⟨_, h2⟩ | ⟨h1, h2⟩
        · rw [← h2]; exact h u hu
        · have h3 : -a ≤ Function.leftLim w.val u := by
            have := leftNeBot h1
            refine ge_of_tendsto (w.2.tendsto_nhdsLT_leftLim u) ?_
            filter_upwards [self_mem_nhdsWithin] with v hv
            linarith [h v ((le_of_lt hv).trans hu)]
          have h4 := lt_of_le_of_ne h3 (Ne.symm (ha u).2)
          rw [← h2]; linarith
    rcases min_choice (mn t w) (w.val t) with e | e
    · rw [Ps, e]; exact h0
    · rw [Ps, e]; exact h t le_rfl
  · intro h s hs
    rcases eq_or_lt_of_le hs with e | e
    · rw [e]; exact h.trans_le (add_le_add_right (min_le_right _ _) _)
    · exact h.trans_le (add_le_add_right ((min_le_left _ _).trans (mn_le e w)) _)

lemma At.piece (hg : At s w g) (h0 : w.val 0 = 0) :
    (t < g ↔ t < s ∧ Ps t ((pre (s - t) (P143.shift t w)).1.1 - w.val t) w) ∧
    (t < g → (pre s w).1 = ((pre (s - t) (P143.shift t w)).1.1 - w.val t, (pre (s - t) (P143.shift t w)).1.2 + t) ∧
      stop t (pre s w).2 = stop t (addc ((pre (s - t) (P143.shift t w)).1.1 - w.val t) w)) := by
  have ea : (pre (s - t) (P143.shift t w)).1.1 = -mn (s - t) (P143.shift t w) := by
    change (P143.shift t w).val 0 - _ = _
    rw [shift_val, add_zero]; ring
  constructor
  · constructor
    · intro ht
      refine ⟨ht.trans hg.lt, ?_⟩
      rw [Ps, ea, hg.shift_mn ht]
      have h1 : mn s w < w.val t := hg.gt t (ht.trans hg.lt) ht.ne
      have h2 : mn s w < mn t w := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with e | e
        · rw [← e, mn_zero]; exact hg.gt 0 (hg.pos.trans hg.lt) hg.pos.ne
        · obtain ⟨u, hu, hu'⟩ := attained e w
          have h3 := hu.trans_lt ht
          rcases hu' with ⟨_, h2⟩ | ⟨h1, h2⟩
          · rw [← h2]; exact hg.gt u (h3.trans hg.lt) h3.ne
          · rw [← h2]; exact hg.gtl u h1 (h3.trans hg.lt).le h3.ne
      linarith [lt_min h2 h1]
    · rintro ⟨hts, hp⟩
      by_contra hc
      push Not at hc
      rw [Ps, ea] at hp
      have h1 : mn s w - w.val t ≤ mn (s - t) (P143.shift t w) := (le_mn_iff (tsub_pos_of_lt hts)).2 fun r hr => by
        rw [shift_val]; linarith [mn_le (lt_tsub_iff_left.1 hr) w]
      have h2 : min (mn t w) (w.val t) ≤ mn s w := by
        rw [← hg.val]
        rcases eq_or_lt_of_le hc with e | e
        · rw [e]; exact min_le_right _ _
        · exact (min_le_left _ _).trans (mn_le e w)
      linarith
  · intro ht
    have h1 := hg.shift ht
    have e2 : (pre (s - t) (P143.shift t w)).1.2 = (g : ℝ) - t := by rw [h1.pre_eq]; exact NNReal.coe_sub ht.le
    rw [ea, e2, hg.shift_mn ht, hg.pre_eq, h0]
    refine ⟨Prod.ext (by dsimp only; ring) (by dsimp only; ring), Subtype.ext (funext fun u => ?_)⟩
    change (if min u t < g then w.val (min u t) - mn s w else 0) = -(mn s w - w.val t) - w.val t + w.val (min u t)
    rw [ite_eq_left ((min_le_right _ _).trans_lt ht)]; ring

/-- The test in terms of the path and the two lengths of what comes after `t`. -/
def Th (H : E → ℝ≥0∞) (t : ℝ≥0) (w : SP) (q : ℝ × ℝ) : ℝ≥0∞ :=
  if Ps t (q.1 - w.val t) w then H ((q.1 - w.val t, q.2 + t), stop t (addc (q.1 - w.val t) w)) else 0

lemma meas_addc {X : Type*} [MeasurableSpace X] {a : X → ℝ} {w : X → SP} (ha : Measurable a) (hw : Measurable w) :
    Measurable fun p => addc (a p) (w p) := meas_path fun _ => ha.add (meas_val' measurable_const hw)

lemma measSet_Ps {X : Type*} [MeasurableSpace X] {a : X → ℝ} {w : X → SP} (ha : Measurable a) (hw : Measurable w) :
    MeasurableSet {p | Ps t (a p) (w p)} :=
  measurableSet_lt measurable_const (ha.add ((meas_mn' measurable_const hw).min (meas_val' measurable_const hw)))

lemma meas_Th {H : E → ℝ≥0∞} (hH : Measurable H) : Measurable (Function.uncurry (Th H t)) := by
  have m1 : Measurable fun p : SP × (ℝ × ℝ) => p.2.1 - p.1.val t := (by fun_prop : Measurable fun p : SP × (ℝ × ℝ) => p.2.1).sub
    (meas_val' measurable_const measurable_fst)
  exact .ite (measSet_Ps m1 measurable_fst) (hH.comp ((m1.prodMk (by fun_prop)).prodMk ((meas_stop t).comp (meas_addc m1 measurable_fst))))
    measurable_const

lemma Th_stop (H : E → ℝ≥0∞) (q : ℝ × ℝ) : Th H t (stop t w) q = Th H t w q := by
  have h1 : (stop t w).val t = w.val t := by rw [stop_val, min_self]
  have h2 : mn t (stop t w) = mn t w := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with e | e
    · rw [← e, mn_zero, mn_zero, stop_val, min_self]
    · have ha : Ag t 0 (stop t w) w := fun r hr => by rw [stop_val, min_eq_left hr.le, add_zero]
      rw [ha.mn e, add_zero]
  have h3 : ∀ a, stop t (addc a (stop t w)) = stop t (addc a w) := fun a => Subtype.ext (funext fun u => by
    change a + w.val (min (min u t) t) = a + w.val (min u t)
    rw [min_eq_left (min_le_right _ _)])
  unfold Th Ps
  rw [h1, h2, h3]

lemma start0 (hμ : IsCauchySide μ) : ∀ᵐ w ∂μ, w.val 0 = 0 := hμ.levy.zero

/-- Integrals over the pieces, by the path on `[0,s)`. -/
lemma BB_one (hμ : IsCauchySide μ) {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G e ∂BB μ = ∫⁻ s, ∫⁻ w, G (pre s w) * ew (pre s (back s w)) ∂μ ∂leb := by
  rw [split2 (F := fun e e' => G e * ew e') ((hG.comp measurable_fst).mul (meas_ew.comp measurable_snd)) hμ]
  refine lintegral_congr fun e => ?_
  rw [lintegral_const_mul _ meas_ew, lint_ew hμ, mul_one]

def Kt (H : E → ℝ≥0∞) (t : ℝ≥0) (w v : SP) (r : ℝ≥0) : ℝ≥0∞ := Th H t w (pre r v).1 * ew (pre r (back r v))

section
variable {H : E → ℝ≥0∞} (hH : Measurable H)
include hH

lemma meas_Kt {X : Type*} [MeasurableSpace X] {w v : X → SP} {r : X → ℝ≥0} (hw : Measurable w) (hv : Measurable v) (hr : Measurable r) :
    Measurable fun p => Kt H t (w p) (v p) (r p) :=
  ((meas_Th (t := t) hH).comp (hw.prodMk (measurable_fst.comp (meas_pre' hr hv)))).mul (meas_ew.comp (meas_pre' hr (meas_back' hr hv)))

lemma BB_fix (hμ : IsCauchySide μ) (t : ℝ≥0) (hs : 0 < s) :
    ∫⁻ w, (if (t : ℝ) < (pre s w).1.2 then H ((pre s w).1, stop t (pre s w).2) else 0) * ew (pre s (back s w)) ∂μ =
      (Ioi t).indicator (fun s => ∫⁻ w, Kt H t w (shift t w) (s - t) ∂μ) s := by
  have h3 : ∀ᵐ w ∂μ, (if (t : ℝ) < (pre s w).1.2 then H ((pre s w).1, stop t (pre s w).2) else 0) * ew (pre s (back s w)) =
      if t < s then Kt H t w (shift t w) (s - t) else 0 := by
    filter_upwards [ae_fix hμ hs, start0 hμ] with w hw h0
    obtain ⟨g, hg⟩ := hw.at hs
    obtain ⟨h1, h2⟩ := hg.piece (t := t) h0
    have eg : (pre s w).1.2 = g := by rw [hg.pre_eq]
    rw [eg]
    have hc : (t : ℝ) < g ↔ t < g := NNReal.coe_lt_coe
    by_cases htg : t < g
    · obtain ⟨h3, h4⟩ := h1.1 htg
      obtain ⟨h5, h6⟩ := h2 htg
      rw [Kt, Th, ite_eq_left (hc.2 htg), ite_eq_left h3, ite_eq_left h4, h6, h5, hg.pre_back hg.back_at htg]
    · rw [ite_eq_right fun h => htg (hc.1 h), zero_mul]
      by_cases hts : t < s
      · have h3 : ¬ Ps t ((pre (s - t) (shift t w)).1.1 - w.val t) w := fun h => htg (h1.2 ⟨hts, h⟩)
        rw [Kt, Th, ite_eq_left hts, ite_eq_right h3, zero_mul]
      · rw [ite_eq_right hts]
  rw [lintegral_congr_ae h3]
  by_cases hts : t < s
  · simp only [hts, if_true]
    rw [indicator_of_mem (mem_Ioi.2 hts)]
  · simp only [hts, if_false, lintegral_zero]
    rw [indicator_of_notMem (by simpa using hts)]

/-- The left side of the comparison. -/
lemma BB_test (hμ : IsCauchySide μ) (t : ℝ≥0) :
    ∫⁻ e, (if (t : ℝ) < e.1.2 then H (e.1, stop t e.2) else 0) ∂BB μ = ∫⁻ w, ∫⁻ e, Th H t w e.1 ∂BB μ ∂μ := by
  have := hμ.prob
  have m0 : Measurable fun e : E => if (t : ℝ) < e.1.2 then H (e.1, stop t e.2) else 0 :=
    .ite (measurableSet_lt measurable_const (by fun_prop)) (hH.comp (measurable_fst.prodMk ((meas_stop t).comp measurable_snd))) measurable_const
  rw [BB_one hμ m0, lintegral_congr_ae (leb_pos.mono fun s hs => BB_fix hH hμ t hs), lintegral_indicator measurableSet_Ioi]
  have mK' : Measurable fun p : ℝ≥0 × SP => Kt H t p.2 (shift t p.2) p.1 :=
    meas_Kt hH measurable_snd (meas_shift' measurable_const measurable_snd) measurable_fst
  rw [leb_from (F := fun r => ∫⁻ w, Kt H t w (shift t w) r ∂μ) mK'.lintegral_prod_right' t]
  have e3 : ∀ r, ∫⁻ w, Kt H t w (shift t w) r ∂μ = ∫⁻ w, ∫⁻ v, Kt H t w v r ∂μ ∂μ := by
    intro r
    have h := markov hμ t (F := fun w v => Kt H t w v r) (meas_Kt hH measurable_fst measurable_snd measurable_const)
    have h4 : ∀ w v, Kt H t (stop t w) v r = Kt H t w v r := fun w v => by rw [Kt, Kt, Th_stop]
    simp only [h4] at h
    exact h
  simp only [e3]
  have mK2 : Measurable (Function.uncurry fun (r : ℝ≥0) (w : SP) => ∫⁻ v, Kt H t w v r ∂μ) :=
    Measurable.lintegral_prod_right' (f := fun p : (ℝ≥0 × SP) × SP => Kt H t p.1.2 p.2 p.1.1)
      (meas_Kt hH (measurable_snd.comp measurable_fst) measurable_snd (measurable_fst.comp measurable_fst))
  rw [lintegral_lintegral_swap mK2.aemeasurable]
  refine lintegral_congr fun w => ?_
  have m5 : Measurable fun e : E => Th H t w e.1 := (meas_Th hH).comp (measurable_const.prodMk measurable_fst)
  exact (BB_one hμ m5).symm

end

end CriticalFK.P456
