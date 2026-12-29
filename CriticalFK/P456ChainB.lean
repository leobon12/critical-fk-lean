import CriticalFK.P456ChainA

/-! # P456. The law of the chain of the beads of the bridge, and the two kernels -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsChainKernel IsBeadKernel IsBridge IsCauchySide bridgeLaw lens freeChain)
open MoT (pointMeasure poissonSeq lab Chain RawChain)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP} {Q B : ℝ × ℝ → Measure Ch}

lemma ex2_inv (p : ℝ × ℝ) : ex2 1 1 p * ex2 (-1) (-1) p = 1 := by
  unfold ex2
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
  congr 1
  rw [← Real.exp_zero]; congr 1; ring

/-- Events of the order are events of the point measure. -/
lemma order_event {U : Set Ch} (hU : MeasurableSet U) : ∃ V : Set (Measure X3), MeasurableSet V ∧ ∀ r : ℕ → Option X3,
    ((∀ᵐ z ∂pointMeasure r, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), pointMeasure r {z | δ < z.2.2} < ⊤) → (mk' r ∈ U ↔ pointMeasure r ∈ V) := by
  let A : ℕ → Set X3 := fun i => if i = 0 then {z | z.2.2 ≤ 0} else {z | 1 / ((i : ℝ) + 1) < z.2.2}
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    unfold A; split_ifs
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_lt measurable_const (by fun_prop)
  have hun : ⋃ i, A i = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    rcases le_or_gt z.2.2 0 with h | h
    · exact ⟨0, by unfold A; rw [ite_eq_left rfl]; exact h⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      refine ⟨n + 1, ?_⟩
      unfold A
      rw [ite_eq_right n.succ_ne_zero]
      refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hn
      push_cast; linarith
  have hinv : ∀ r s : ℕ → Option X3, MoT.Sk04.SamePoints r s → (r ∈ mk' ⁻¹' U ↔ s ∈ mk' ⁻¹' U) := by
    rintro r s ⟨e, he⟩
    have : mk' r = mk' s := Quotient.sound ⟨e, fun n => congrArg Prod.snd (he n), fun n m => by rw [he n, he m]⟩
    simp only [mem_preimage, this]
  obtain ⟨V, hV, h⟩ := MoT.S04J1.exists_borel hA hun (meas_mk' hU) hinv
  refine ⟨V, hV, fun r hr => h r fun i => ?_⟩
  unfold A; split_ifs with hi
  · have : pointMeasure r {z | z.2.2 ≤ 0} = 0 := by
      have h1 := mem_ae_iff.1 hr.1
      have hsub : {z : X3 | z.2.2 ≤ 0} ⊆ {z : X3 | 0 ≤ z.1 ∧ 0 < z.2.2}ᶜ := fun z (hz : z.2.2 ≤ 0) (hc : 0 ≤ z.1 ∧ 0 < z.2.2) => absurd hc.2 (not_lt.2 hz)
      exact measure_mono_null hsub h1
    rw [this]; exact ENNReal.zero_lt_top
  · exact hr.2 _ (by positivity)

/-- The exponent is positive. -/
lemma rh_pos (hm : Masses n1 n3 c) : ∫⁻ x, (1 - nexp (lin x)) ∂rh n3 ≠ 0 := by
  intro h
  obtain ⟨Φ, h0, h2, -⟩ := hm.exponent 1 1 zero_le_one zero_le_one (by norm_num)
  rw [rh_val hm, h2] at h
  exact h0.not_ge (ENNReal.ofReal_eq_zero.1 h)

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M) (hQ : IsChainKernel n1 n3 Q)

include hm hQ in
/-- The law of the lengths of the free chain. -/
lemma lint_wt_Pf {u : ℝ → ℝ≥0∞} (hu : Measurable u) : ∫⁻ N, wt N * u (Tr N) ∂Pf n3 = ∫⁻ p in S41.quadrant, n1 p.1 p.2 * (ex2 1 1 p * u p.2) := by
  have m1 : Measurable fun p : ℝ × ℝ => ex2 1 1 p * u p.2 := (meas_ex2 1 1).mul (hu.comp measurable_snd)
  have h3 := hQ.eq (fun p => ex2 1 1 p * u p.2) (fun _ => 1) m1 measurable_const
  have h4 := lint_free hm m1 (measurable_const : Measurable fun _ : Ch => (1 : ℝ≥0∞))
  have e1 : ∀ p : ℝ × ℝ, ∫⁻ _, (1 : ℝ≥0∞) ∂Q p = 1 := fun p => by have := hQ.prob p; simp
  simp only [e1, mul_one] at h3 h4
  have m2 : Measurable fun N : Measure X3 => wt N * u (Tr N) := meas_wt.mul (hu.comp meas_Tr)
  rw [← h3, h4, lint_Pf m2]
  refine lintegral_congr fun v => lintegral_congr_ae ((ae_GL hm).mono fun r hr => ?_)
  dsimp only
  rw [hr.wt_Le]; rfl

include h1 h2 hμ hm hb hQ

lemma same_law (b : Bool) : (Pb n1 M b).withDensity wt = (Pf n3).withDensity wt := by
  have hF : ∀ u : ℝ → ℝ≥0∞, Measurable u → ∫⁻ N, wt N * u (Tr N) ∂Pb n1 M b = ∫⁻ N, wt N * u (Tr N) ∂Pf n3 := fun u hu =>
    (lint_wt_Pb h1 h2 hμ hm hb b hu).trans (lint_wt_Pf hm hQ hu).symm
  have hfin : ∫⁻ N, wt N ∂Pf n3 < ⊤ := by
    have h3 := hF (fun _ => 1) measurable_const
    simp only [mul_one] at h3
    rw [← h3]; exact fin_Pb h1 h2 hμ hm hb b
  exact sys_unique (sysB h1 h2 hμ hm hb b) (sysF hm hfin) hF

lemma same_int (b : Bool) {H : Measure X3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ e, wt (Nb b e) * H (Nb b e) ∂bridgeLaw n1 M = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r, wt (pointMeasure (fl u r)) * H (pointMeasure (fl u r)) ∂Pq n3 := by
  have h3 := congrArg (fun m : Measure (Measure X3) => ∫⁻ N, H N ∂m) (same_law h1 h2 hμ hm hb hQ b)
  rw [lintegral_withDensity_eq_lintegral_mul _ meas_wt hH, lintegral_withDensity_eq_lintegral_mul _ meas_wt hH, lint_Pf (meas_wt.mul hH), Pb,
    lintegral_map (meas_wt.mul hH) (meas_Nb b)] at h3
  exact h3

omit h1 h2 hμ hm hb hQ in
lemma GE.Le_eq {e : E} (h : GE e) (b : Bool) : Le (Nb b e) = e.1 := by
  refine Prod.ext ?_ h.Tr_eq
  change (∫⁻ z, ENNReal.ofReal z.2.1 ∂Nb b e).toReal = _
  rw [lint_Nb h.ad (φ := fun z => ENNReal.ofReal z.2.1) (by fun_prop)]
  simp only [lb_snd]
  change (∑' d : D e.2, ENNReal.ofReal (exc d e.2).1).toReal = _
  rw [h.sum_l', ENNReal.toReal_ofReal h.pa.le]

/-- Events of the order. -/
lemma chain_event (b : Bool) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) {U : Set Ch} (hU : MeasurableSet U) :
    ∫⁻ e, G e.1 * U.indicator 1 (mk' (Lb b e)) ∂bridgeLaw n1 M = ∫⁻ r, G (lens r) * U.indicator 1 (Chain.mk r) ∂freeChain n3 := by
  obtain ⟨V, hV, hVU⟩ := order_event hU
  have mH : Measurable fun N : Measure X3 => ex2 (-1) (-1) (Le N) * (G (Le N) * V.indicator 1 N) :=
    ((meas_ex2 _ _).comp meas_Le).mul ((hG.comp meas_Le).mul (measurable_one.indicator hV))
  have h3 := same_int h1 h2 hμ hm hb hQ b mH
  have ind : ∀ {x : Ch} {N : Measure X3}, (x ∈ U ↔ N ∈ V) → (U.indicator 1 x : ℝ≥0∞) = V.indicator 1 N := fun {x N} h => by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem (h.1 hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h' => hx (h.2 h')]
  rw [lint_free hm hG (measurable_one.indicator hU)]
  refine Eq.trans ?_ (h3.trans ?_)
  · refine lintegral_congr_ae ((ae_GE' h1 h2 hμ hm hb).mono fun e he => ?_)
    dsimp only
    rw [he.wt_eq, he.Le_eq, ← mul_assoc, ex2_inv, one_mul, ind (hVU _ he.good_Nb)]; rfl
  · refine lintegral_congr fun u => lintegral_congr_ae ((ae_GL hm).mono fun r hr => ?_)
    dsimp only
    rw [hr.wt_Le, ← mul_assoc, ex2_inv, one_mul, ind (hVU _ (hr.good_fl u))]

/-- **The chain of the beads of the bridge**, forwards or backwards, has the law of the free chain. -/
theorem chain_law (b : Bool) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) {F : Ch → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e, G e.1 * F (mk' (Lb b e)) ∂bridgeLaw n1 M = ∫⁻ r, G (lens r) * F (Chain.mk r) ∂freeChain n3 := by
  have mg1 : Measurable fun e : E => G e.1 := hG.comp measurable_fst
  have mg2 : Measurable fun r : S42.LChain => G (lens r) := by
    have : (fun r : S42.LChain => G (lens r)) = fun r => G (Le (pointMeasure r)) := funext fun r => by rw [lens_eq]
    rw [this]; exact hG.comp (meas_Le.comp mpm)
  have mm1 : Measurable fun e : E => mk' (Lb b e) := meas_mk'.comp (meas_Lb b)
  have mm2 : Measurable (Chain.mk : S42.LChain → Ch) := meas_mk'
  have hE : ((bridgeLaw n1 M).withDensity fun e => G e.1).map (fun e => mk' (Lb b e)) = ((freeChain n3).withDensity fun r => G (lens r)).map Chain.mk := by
    refine Measure.ext fun U hU => ?_
    have h3 := chain_event h1 h2 hμ hm hb hQ b hG hU
    rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU, lintegral_map (measurable_one.indicator hU) mm1,
      lintegral_map (measurable_one.indicator hU) mm2]
    refine Eq.trans ?_ (h3.trans ?_)
    · exact lintegral_withDensity_eq_lintegral_mul _ mg1 ((measurable_one.indicator hU).comp mm1)
    · exact (lintegral_withDensity_eq_lintegral_mul _ mg2 ((measurable_one.indicator hU).comp mm2)).symm
  have h4 := congrArg (fun m : Measure Ch => ∫⁻ x, F x ∂m) hE
  rw [lintegral_map hF mm1, lintegral_map hF mm2] at h4
  refine Eq.trans ?_ (h4.trans ?_)
  · exact (lintegral_withDensity_eq_lintegral_mul _ mg1 (hF.comp mm1)).symm
  · exact lintegral_withDensity_eq_lintegral_mul _ mg2 (hF.comp mm2)

/-- **The root**: the chain of the bridge given its lengths has the law `Q`. -/
theorem root_law (b : Bool) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) {F : Ch → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e, G e.1 * F (mk' (Lb b e)) ∂bridgeLaw n1 M = ∫⁻ p in S41.quadrant, n1 p.1 p.2 * (G p * ∫⁻ y, F y ∂Q p) :=
  (chain_law h1 h2 hμ hm hb hQ b hG hF).trans (hQ.eq G F hG hF)

/-- **One bead**: the chain inside a bead of the bridge has the law `B`. -/
theorem bead_law (hB : IsBeadKernel n3 B) (b : Bool) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) {F : Ch → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * (G (l, y.1.2) * F (mk' (Lb b y)))) ∂bridgeLaw n1 M = ∫⁻ p, G p * ∫⁻ x, F x ∂B p ∂rh n3 := by
  have sB := sf_bridge h1 h2 hμ hm hb
  obtain ⟨k, k0, kt, hk⟩ := hB.eq
  let X : (ℝ × ℝ → ℝ≥0∞) → (Ch → ℝ≥0∞) → ℝ≥0∞ := fun G F => ∫⁻ l in Ioi (0 : ℝ), ∫⁻ e, ENNReal.ofReal ((l + e.1.1) ^ (-2 : ℝ)) * (G (l, e.1.2) * F (mk' (Lb b e))) ∂bridgeLaw n1 M
  have mm : ∀ {G : ℝ × ℝ → ℝ≥0∞} {F : Ch → ℝ≥0∞}, Measurable G → Measurable F → Measurable fun q : ℝ × E => ENNReal.ofReal ((q.1 + q.2.1.1) ^ (-2 : ℝ)) * (G (q.1, q.2.1.2) * F (mk' (Lb b q.2))) :=
    fun hG hF => (by fun_prop : Measurable fun q : ℝ × E => ENNReal.ofReal ((q.1 + q.2.1.1) ^ (-2 : ℝ))).mul
      ((hG.comp (by fun_prop : Measurable fun q : ℝ × E => (q.1, q.2.1.2))).mul (hF.comp (meas_mk'.comp ((meas_Lb b).comp measurable_snd))))
  have mF' : ∀ {F : Ch → ℝ≥0∞}, Measurable F → Measurable fun p => ∫⁻ x, F x ∂B p := fun hF => (Measure.measurable_lintegral hF).comp hB.meas
  have eR : ∀ {G : ℝ × ℝ → ℝ≥0∞} {F : Ch → ℝ≥0∞}, Measurable G → Measurable F → ∫⁻ p, G p * ∫⁻ x, F x ∂B p ∂rh n3 = k * X G F := by
    intro G F hG hF
    have m0 : Measurable fun p => G p * ∫⁻ x, F x ∂B p := hG.mul (mF' hF)
    rw [rh]
    refine (lintegral_withDensity_eq_lintegral_mul _ hm.meas3 m0).trans ?_
    refine (hk G F hG hF).trans (congrArg _ (lintegral_congr fun l => ?_))
    have mg : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((l + p.1) ^ (-2 : ℝ)) * G (l, p.2) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((l + p.1) ^ (-2 : ℝ))).mul (hG.comp (by fun_prop))
    have h3 := chain_law h1 h2 hμ hm hb hQ b mg hF
    simp only [mul_assoc] at h3
    exact h3.symm
  have eL : ∀ {G : ℝ × ℝ → ℝ≥0∞} {F : Ch → ℝ≥0∞}, Measurable G → Measurable F →
      ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * (G (l, y.1.2) * F (mk' (Lb b y)))) ∂bridgeLaw n1 M = ENNReal.ofReal c * X G F := by
    intro G F hG hF
    have m1 := mm hG hF
    have e1 : ∀ (l : ℝ) (y : E), jc c l y.1.1 * (G (l, y.1.2) * F (mk' (Lb b y))) = ENNReal.ofReal c * (ENNReal.ofReal ((l + y.1.1) ^ (-2 : ℝ)) * (G (l, y.1.2) * F (mk' (Lb b y)))) := fun l y => by
      rw [jc, ENNReal.ofReal_mul hm.pos.le, mul_assoc]
    simp only [e1]
    have m2 : Measurable fun q : E × ℝ => ENNReal.ofReal c * (ENNReal.ofReal ((q.2 + q.1.1.1) ^ (-2 : ℝ)) * (G (q.2, q.1.1.2) * F (mk' (Lb b q.1)))) :=
      measurable_const.mul (m1.comp (by fun_prop : Measurable fun q : E × ℝ => (q.2, q.1)))
    refine (lintegral_lintegral_swap m2.aemeasurable).trans ?_
    refine Eq.trans ?_ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    exact lintegral_congr fun l => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- the two constants agree
  have hc : ENNReal.ofReal c = k := by
    have ml := meas_lin1
    have a1 := eR ml (measurable_const : Measurable fun _ : Ch => (1 : ℝ≥0∞))
    have a2 := eL ml (measurable_const : Measurable fun _ : Ch => (1 : ℝ≥0∞))
    have e1 : ∀ p : ℝ × ℝ, ∫⁻ _, (1 : ℝ≥0∞) ∂B p = 1 := fun p => by have := hB.prob p; simp
    simp only [e1, mul_one] at a1 a2
    rw [lint_rh hm hb ml] at a2
    have h3 := rh_fin hm
    have h4 : ∫⁻ x, (1 - nexp (lin x)) ∂rh n3 ≠ 0 := rh_pos hm
    have h5 := a2.symm.trans a1
    set Y := X (fun x => 1 - nexp (lin x)) fun _ => 1
    have y0 : Y ≠ 0 := fun h => h4 (by rw [a1, h, mul_zero])
    have y1 : Y ≠ ⊤ := fun h => h3.ne (by rw [a1, h, ENNReal.mul_top k0.ne'])
    exact (ENNReal.mul_left_inj y0 y1).1 h5
  rw [eL hG hF, eR hG hF, hc]

end

end CriticalFK.P456
