import CriticalFK.P456Good

/-! # P456. Almost all pieces are good; consequences -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide)
open P143 (shift back shift_val leftNeBot)

variable {μ : Measure SP} {s g t d : ℝ≥0} {w x : SP} {e : E}

lemma lsum_eq (hx : AD x) (F : ℝ≥0 → SP → ℝ≥0∞) : lsum F x = ∑' d : D x, F d x := sum_en hx fun d => F d x

/-! ## Pieces of a good path are good -/

lemma GE_pre (hs : 0 < s) (hf : Fix s w) (hc : Cov s w) : GE (pre s w) := by
  obtain ⟨g, hg⟩ := hf.at hs
  have hA := hf.good.ad
  have hAx := hg.ad hA
  have hag := cut_ag g (mn s w) w
  have ep := hg.pre_eq
  have e1 : (pre s w).2 = cut g (mn s w) w := by rw [ep]
  have eT : (pre s w).1.2 = g := by rw [ep]
  have ea : (pre s w).1.1 = w.val 0 - mn s w := by rw [ep]
  have hDg : ∀ d ∈ D w, d < s → d < g := fun d hd h => (hg.D_lt hd).1 h
  have hgmd : ∀ d ∈ D w, d < s → gm d (pre s w).2 = gm d w ∧ mn d (pre s w).2 = mn d w - mn s w ∧ (pre s w).2.val d = w.val d - mn s w := by
    intro d hd hds
    have hdg := hDg d hd hds
    obtain ⟨g', hg'⟩ := hA d hd
    rw [e1]
    exact ⟨((hag.mono hdg.le).at hg').gm_eq.trans hg'.gm_eq.symm, (hag.mono hdg.le).mn hd.1, hag d hdg⟩
  have h0s : mn s w < w.val 0 := hg.gt 0 hs hg.pos.ne
  -- sums over the excursions of the piece
  have hcD : ({d ∈ D w | d < s}).Countable := (D_countable hA).mono (sep_subset _ _)
  have hsub : {d ∈ D w | d < s} ⊆ D w := sep_subset _ _
  have hDeq : D (pre s w).2 = {d ∈ D w | d < s} := Set.ext fun d => hg.D_pre
  have conv : ∀ F G : ℝ≥0 → ℝ≥0∞, (∀ d ∈ D w, d < s → F d = G d) → ∑' d : D (pre s w).2, F d = ∑' d : {d ∈ D w | d < s}, G d := by
    intro F G h
    rw [hDeq]
    exact tsum_congr fun d => h d d.2.1 d.2.2
  refine ⟨?_, ?_, ?_, fun n h0 hn => ?_, fun n hn => ?_, ?_, fun n => ?_, ?_, ?_⟩
  · rw [ea, e1, hag 0 hg.pos]; ring
  · rw [ea]; linarith
  · rw [eT]; exact_mod_cast hg.pos
  · rw [eT] at hn
    have hn' : dq n < g := by exact_mod_cast hn
    rw [e1, (hag.mono hn'.le).mn h0]
    obtain ⟨u, hu, hu'⟩ := attained h0 w
    have hug := hu.trans_lt hn'
    rcases hu' with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; linarith [hg.gt u (hug.trans hg.lt) hug.ne]
    · rw [← h2]; linarith [hg.gtl u h1 (hug.trans hg.lt).le hug.ne]
  · rw [eT] at hn
    rw [e1]; exact cut_ge _ _ _ (by exact_mod_cast hn)
  · rw [eT, Real.toNNReal_coe, e1, hag.left hg.pos le_rfl, hg.left]; ring
  · cases h : en (pre s w).2 n with
    | none => trivial
    | some d => obtain ⟨g', hg'⟩ := hAx d (en_D h).1; exact hg'.atC
  · rw [lsum_eq hAx, ea, conv (fun d => Fl d (pre s w).2) (fun d => ENNReal.ofReal (mn d w - w.val d)) fun d hd hds => by
      obtain ⟨-, h2, h3⟩ := hgmd d hd hds
      rw [Fl, h2, h3]; congr 1; ring]
    refine ((sum_heights hsub hcD (mn s w) (w.val 0) fun d hd => ⟨mn_le hd.2 w, mn_le hd.1.1 w⟩).2 ?_).symm
    filter_upwards [hc.1] with h hh h1
    obtain ⟨d, a1, a2, a3⟩ := hh h1
    exact ⟨d, ⟨a1, a2⟩, a3⟩
  · rw [lsum_eq hAx, eT, conv (fun d => Ft d (pre s w).2) (fun d => ((d - gm d w : ℝ≥0) : ℝ≥0∞)) fun d hd hds => by
      rw [Ft, (hgmd d hd hds).1], ENNReal.ofReal_coe_nnreal]
    refine ((sum_times hsub (fun d hd => ?_) hcD g fun d hd => (hDg d hd.1 hd.2).le).2 ?_).symm
    · obtain ⟨g', hg'⟩ := hA d hd.1
      rw [hg'.gm_eq]; exact hg'
    · filter_upwards [hc.2] with h hh h1
      rw [hg.gm_eq] at hh
      obtain ⟨d, a1, a2, a3⟩ := hh h1
      exact ⟨d, ⟨a1, a2⟩, a3⟩

/-- Properties of the pieces of the path hold for almost all pieces. -/
lemma ae_BB (hμ : IsCauchySide μ) {S : Set E} (hS : MeasurableSet S) (h : ∀ s > 0, ∀ᵐ w ∂μ, pre s w ∈ S) : ∀ᵐ e ∂BB μ, e ∈ S := by
  have hm : Measurable (Function.uncurry fun e e' : E => Sᶜ.indicator (1 : E → ℝ≥0∞) e * ew e') :=
    ((measurable_one.indicator hS.compl).comp measurable_fst).mul (meas_ew.comp measurable_snd)
  have h1 := split2 hm hμ
  have h2 : ∫⁻ s, ∫⁻ w, Sᶜ.indicator (1 : E → ℝ≥0∞) (pre s w) * ew (pre s (back s w)) ∂μ ∂leb = 0 := by
    refine (lintegral_congr_ae (leb_pos.mono fun s hs => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae ((h s hs).mono fun w hw => ?_)).trans lintegral_zero
    simp [hw]
  have h3 : ∫⁻ e, ∫⁻ e', Sᶜ.indicator (1 : E → ℝ≥0∞) e * ew e' ∂BB μ ∂BB μ = BB μ Sᶜ := by
    rw [← lintegral_indicator_one hS.compl]
    refine lintegral_congr fun e => ?_
    rw [lintegral_const_mul _ meas_ew, lint_ew hμ, mul_one]
  exact mem_ae_iff.2 (h3.symm.trans (h1.symm.trans h2))

theorem ae_GE (hμ : IsCauchySide μ) : ∀ᵐ e ∂BB μ, GE e :=
  ae_BB hμ measSet_GE fun s hs => by
    filter_upwards [ae_fix hμ hs, ae_cov hμ hs] with w h1 h2 using GE_pre hs h1 h2

/-! ## Use of a good piece -/

lemma GE.gt_mn (h : GE e) {r : ℝ≥0} (h0 : 0 < r) (hr : (r : ℝ) < e.1.2) : 0 < mn r e.2 := by
  obtain ⟨n, hn⟩ := exists_dq (show r < e.1.2.toNNReal from Real.lt_toNNReal_iff_coe_lt.2 hr)
  exact (h.posq n (h0.trans hn.1) (Real.lt_toNNReal_iff_coe_lt.1 hn.2)).trans_le (mn_anti h0 hn.1.le _)

lemma GE.pos (h : GE e) {r : ℝ≥0} (hr : (r : ℝ) < e.1.2) : 0 < e.2.val r := by
  obtain ⟨n, hn⟩ := exists_dq (show r < e.1.2.toNNReal from Real.lt_toNNReal_iff_coe_lt.2 hr)
  exact (h.posq n (zero_le.trans_lt hn.1) (Real.lt_toNNReal_iff_coe_lt.1 hn.2)).trans_le (mn_le hn.1 _)

lemma GE.zero (h : GE e) {r : ℝ≥0} (hr : e.1.2 ≤ r) : e.2.val r = 0 := by
  by_contra hne
  have h1 : ∀ᶠ v in 𝓝[>] r, e.2.val v ≠ 0 := (e.2.2.isRightContinuous r).tendsto.eventually (isOpen_ne.mem_nhds hne)
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one r)).1 h1
  obtain ⟨n, hn⟩ := exists_dq hb
  exact hsub hn (h.zeroq n (hr.trans (by exact_mod_cast hn.1.le)))

lemma GE.nonneg (h : GE e) (r : ℝ≥0) : 0 ≤ e.2.val r := by
  rcases lt_or_ge (r : ℝ) e.1.2 with h1 | h1
  · exact (h.pos h1).le
  · exact (h.zero h1).ge

lemma GE.D_lt (h : GE e) (hd : d ∈ D e.2) : (d : ℝ) < e.1.2 := by
  by_contra hc
  push Not at hc
  have h1 := hd.2
  rw [h.zero hc] at h1
  have h2 := h1.trans_le (mn_le_left (Real.toNNReal_pos.2 h.pT) (Real.toNNReal_le_iff_le_coe.2 hc) e.2)
  rw [h.lim] at h2
  exact lt_irrefl _ h2

/-- In a good piece all excursions are listed. -/
lemma GE.ad (h : GE e) : AD e.2 := by
  intro d hd
  by_contra hno
  set A : Set ℝ≥0 := {d | ∃ n, en e.2 n = some d} with hA
  have hAD : A ⊆ D e.2 := fun d ⟨n, hn⟩ => (en_D hn).1
  have hAat : ∀ d ∈ A, At d e.2 (gm d e.2) := fun d ⟨n, hn⟩ => by
    have := h.list n; rw [hn] at this; exact AtC.at this
  have hdA : d ∉ A := fun hd => hno ⟨_, hAat d hd⟩
  choose f hf using fun d : A => d.2
  have hi : Function.Injective f := fun a b hab => Subtype.ext (Option.some_injective _ ((hf a).symm.trans (hab ▸ hf b)))
  have hAc : A.Countable := hi.countable
  have hs : ∑' d : A, Fl d e.2 = ENNReal.ofReal e.1.1 := by
    rw [← h.hsum, lsum, ← hi.tsum_eq (f := fun n => (en e.2 n).elim 0 fun d => Fl d e.2)]
    · exact tsum_congr fun d => by rw [hf]; rfl
    · intro n hn
      rw [Function.mem_support] at hn
      cases h : en e.2 n with
      | none => rw [h] at hn; exact absurd rfl hn
      | some d => exact ⟨⟨d, n, h⟩, en_inj (hf _) h⟩
  have h2 := (sum_heights (x := e.2) (A := insert d A) (insert_subset hd hAD) (hAc.insert d) 0 e.1.1 fun d' hd' => by
    have hD' : d' ∈ D e.2 := (insert_subset hd hAD) hd'
    exact ⟨h.nonneg d', (mn_le hD'.1 _).trans_eq h.a0⟩).1
  have e1 : ∑' d' : (insert d A : Set ℝ≥0), ENNReal.ofReal (mn d' e.2 - e.2.val d') = Fl d e.2 + ∑' d : A, Fl d e.2 := by
    rw [tsum_subtype (insert d A) fun d' => ENNReal.ofReal (mn d' e.2 - e.2.val d'), tsum_subtype A fun d' => Fl d' e.2]
    rw [insert_eq, indicator_union_of_disjoint (disjoint_singleton_left.2 hdA)]
    rw [ENNReal.tsum_add, ← tsum_subtype {d}]
    congr 1
    exact tsum_singleton d fun d' => ENNReal.ofReal (mn d' e.2 - e.2.val d')
  rw [e1, hs, sub_zero] at h2
  have h3 : 0 < Fl d e.2 := ENNReal.ofReal_pos.2 (sub_pos.2 hd.2)
  exact absurd h2 (not_le.2 (by rw [add_comm]; exact ENNReal.lt_add_right ENNReal.ofReal_ne_top h3.ne'))

lemma GE.at (h : GE e) (hd : d ∈ D e.2) : At d e.2 (gm d e.2) := by
  obtain ⟨g, hg⟩ := h.ad d hd
  rw [hg.gm_eq]; exact hg

lemma GE.sum_l (h : GE e) : ∑' d : D e.2, Fl d e.2 = ENNReal.ofReal e.1.1 := (lsum_eq h.ad Fl).symm.trans h.hsum
lemma GE.sum_t (h : GE e) : ∑' d : D e.2, Ft d e.2 = ENNReal.ofReal e.1.2 := (lsum_eq h.ad Ft).symm.trans h.tsum

/-! ## The parts at one excursion -/

/-- Almost surely all parts at all excursions have a property which almost all triples have. -/
lemma ae_parts (hμ : IsCauchySide μ) {S : Set (E × (ℝ × E) × E)} (hS : MeasurableSet S)
    (h : ∀ᵐ e1 ∂BB μ, ∀ᵐ y ∂BB μ, ∀ᵐ l : ℝ ∂volume.restrict (Ioi 0), ∀ᵐ e2 ∂BB μ, (e1, (l, y), e2) ∈ S) :
    ∀ᵐ e ∂BB μ, ∀ d ∈ D e.2, (bef d e, exc d e.2, aft d e) ∈ S := by
  have hH : Measurable fun p : E × (ℝ × E) × E => Sᶜ.indicator (1 : E × (ℝ × E) × E → ℝ≥0∞) (p.1, p.2.1, p.2.2) := measurable_one.indicator hS.compl
  have h1 := palm (H := fun a b c => Sᶜ.indicator (1 : E × (ℝ × E) × E → ℝ≥0∞) (a, b, c)) hH hμ
  have h2 : ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ∫⁻ e2, Sᶜ.indicator (1 : E × (ℝ × E) × E → ℝ≥0∞) (e1, (l, y), e2) ∂BB μ) ∂BB μ ∂BB μ = 0 := by
    refine (lintegral_congr_ae (h.mono fun e1 h1 => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae (h1.mono fun y h2 => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae (h2.mono fun l h3 => ?_)).trans lintegral_zero
    have : ∫⁻ e2, Sᶜ.indicator (1 : E × (ℝ × E) × E → ℝ≥0∞) (e1, (l, y), e2) ∂BB μ = 0 :=
      (lintegral_congr_ae (h3.mono fun e2 h4 => by simp [h4])).trans lintegral_zero
    simp only [this, mul_zero]
  rw [h2] at h1
  filter_upwards [(lintegral_eq_zero_iff (meas_sD hH)).1 h1, ae_GE hμ] with e he hG d hd
  obtain ⟨n, hn⟩ := en_ex hG.ad hd
  have h3 := (ENNReal.tsum_eq_zero.1 he) n
  dsimp only at h3
  rw [hn] at h3
  by_contra hc
  have h4 : Sᶜ.indicator (1 : E × (ℝ × E) × E → ℝ≥0∞) (bef d e, exc d e.2, aft d e) = 0 := h3
  rw [indicator_of_mem (show _ ∈ Sᶜ from hc)] at h4
  exact one_ne_zero h4

/-- All parts are good. -/
theorem ae_parts_GE (hμ : IsCauchySide μ) : ∀ᵐ e ∂BB μ, ∀ d ∈ D e.2, GE (bef d e) ∧ GE (exc d e.2).2 ∧ GE (aft d e) := by
  refine ae_parts hμ (S := {p | GE p.1 ∧ GE p.2.1.2 ∧ GE p.2.2}) ?_ ?_
  · exact (measSet_GE.preimage measurable_fst).inter ((measSet_GE.preimage (measurable_snd.comp (measurable_fst.comp measurable_snd))).inter
      (measSet_GE.preimage (measurable_snd.comp measurable_snd)))
  · have h := ae_GE hμ
    filter_upwards [h] with e1 h1
    filter_upwards [h] with y h2
    refine .of_forall fun l => ?_
    filter_upwards [h] with e2 h3
    exact ⟨h1, h2, h3⟩

end CriticalFK.P456
