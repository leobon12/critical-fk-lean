import CriticalFK.P433Disc
import CriticalFK.P433Obs
import CriticalFK.P433Zoom
import CriticalFK.P283Sample

/-! P433, part C: the beads without a tag converge on the half-plane, almost surely along a subsequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t
open CriticalFK.S04 (stripNoiseLaw StripNoise StripField compactify stripBoundary uncayley boundaryScale)
open CriticalFK.P283 (hl st dA dB arM leM disc)
open scoped ENNReal NNReal
namespace CriticalFK.P433

theorem meas_unc : Measurable uncayley := by
  unfold uncayley
  exact ((measurable_const.add measurable_id).const_mul _).div (measurable_const.sub measurable_id)

theorem unc_bd {w : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖1 - w‖) : ‖uncayley w‖ ≤ 2 / r + 1 := by
  have h0 : 0 < ‖1 - w‖ := hr.trans_le h
  have h1 : ‖1 + w‖ ≤ 2 + ‖1 - w‖ := by
    calc ‖1 + w‖ = ‖(2 : ℂ) - (1 - w)‖ := by congr 1; ring
      _ ≤ ‖(2 : ℂ)‖ + ‖1 - w‖ := norm_sub_le _ _
      _ = _ := by norm_num
  unfold uncayley
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_le_iff₀ h0]
  have h2 : 2 ≤ 2 / r * ‖1 - w‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith
  linarith

/-- **From the disk to the half-plane.** -/
theorem undisc {M : ℕ → Measure ℂ} {M₀ : Measure ℂ} (h : Tendsto (fun n => fv (M n)) atTop (𝓝 (fv M₀))) (hf : ∀ n, M n univ < ⊤) (hf₀ : M₀ univ < ⊤)
    (h1 : ∀ n, M n {1} = 0) (h1₀ : M₀ {1} = 0) : Tendsto (fun n => fv ((M n).map uncayley)) atTop (𝓝 (fv (M₀.map uncayley))) := by
  have fm : ∀ {m : Measure ℂ}, m univ < ⊤ → m.map uncayley univ < ⊤ := fun hm => by rwa [Measure.map_apply meas_unc .univ, preimage_univ]
  refine tendsto_of_vague isOpen_univ (by rw [compl_univ]; exact measure_empty) (fun f hc hs _ => ?_) (fun ε hε => ?_)
  · obtain ⟨R, hR⟩ := hs.isCompact.isBounded.exists_norm_le
    let F : ℂ → ℝ := fun w => if w = 1 then 0 else f (uncayley w)
    have cF : Continuous F := continuous_iff_continuousAt.2 fun w => by
      by_cases hw : w = 1
      · subst hw
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [uncay_far (R := R)] with w hw
        show 0 = if w = 1 then 0 else f (uncayley w)
        by_cases h : w = 1
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, image_eq_zero_of_notMem_tsupport fun h' => absurd (hR _ h') (not_le.2 (hw h))]
      · refine (hc.continuousAt.comp (uncay_cont hw)).congr ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
        exact (ite_eq_right hv).symm
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    have bF : ∀ w, ‖F w‖ ≤ C := fun w => by
      by_cases h : w = 1
      · rw [show F w = 0 from ite_eq_left h, norm_zero]; exact (norm_nonneg _).trans (hC 0)
      · rw [show F w = f (uncayley w) from ite_eq_right h]; exact hC _
    have e : ∀ {m : Measure ℂ}, m univ < ⊤ → m {1} = 0 → ∫ x, f x ∂(fv (m.map uncayley) : Measure ℂ) = ∫ w, F w ∂(fv m : Measure ℂ) := fun {m} hm h0 => by
      rw [fv_coe (fm hm), fv_coe hm, integral_map meas_unc.aemeasurable hc.aestronglyMeasurable]
      refine integral_congr_ae ?_
      have : ∀ᵐ w ∂m, w ≠ 1 := by simpa [ae_iff] using h0
      exact this.mono fun w hw => (ite_eq_right hw).symm
    simp only [e hf₀ h1₀, fun n => e (hf n) (h1 n)]
    exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h (BoundedContinuousFunction.ofNormedAddCommGroup F cF C bF)
  · have hc : Tendsto (fun r : ℝ => M₀ (Metric.closedBall 1 r)) (𝓝[>] 0) (𝓝 (M₀ {1})) := by
      have : IsFiniteMeasure M₀ := ⟨hf₀⟩
      have h2 := tendsto_measure_cthickening (μ := M₀) (s := {(1 : ℂ)}) ⟨1, one_pos, measure_ne_top _ _⟩
      rw [closure_singleton] at h2
      refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [Metric.cthickening_singleton _ (le_of_lt hr)]
    rw [h1₀] at hc
    obtain ⟨r, hr, hr0⟩ := ((hc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and self_mem_nhdsWithin).exists
    refine ⟨Metric.closedBall 0 (2 / r + 1), isCompact_closedBall _ _, subset_univ _, ?_⟩
    have h3 := eventually_lt_of_limsup_lt (lt_of_le_of_lt (FiniteMeasure.limsup_measure_closed_le_of_tendsto h (Metric.isClosed_closedBall (x := (1 : ℂ)) (ε := r)))
      (by rwa [fv_coe hf₀]))
    filter_upwards [h3] with n hn
    rw [fv_coe (hf n)] at hn
    rw [fv_coe (fm (hf n))]
    refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ hn.le)
    rw [Measure.map_apply meas_unc Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono fun w hw => ?_
    by_contra h4
    refine hw ?_
    rw [mem_closedBall_zero_iff]
    refine unc_bd hr0 (le_of_lt ?_)
    rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at h4

/-! ## The two measures of a bead -/

theorem ln_disc (γ : ℝ) (k : HField) : ((disc γ k).map uncayley).map Complex.re = ln γ k := by
  have m1 : Measurable fun x : ℝ => compactify (stripBoundary x) := P283.meas_bdm
  have h0 : ∀ᵐ x ∂ln γ k, x ≠ 0 := by have := P285.lenM_zero γ k; simpa [ae_iff] using this
  rw [P283.disc, Measure.map_map meas_unc m1, Measure.map_map Complex.measurable_re (meas_unc.comp m1)]
  refine (Measure.map_congr (g := id) (h0.mono fun x hx => ?_)).trans Measure.map_id
  have e : Complex.exp (stripBoundary x) = x := by
    unfold stripBoundary
    rcases lt_or_gt_of_ne hx with h | h
    · rw [ite_eq_left h, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (abs_pos.2 hx), abs_of_neg h]; push_cast; ring
    · rw [ite_eq_right (not_lt.2 h.le), add_zero, ← Complex.ofReal_exp, Real.exp_log (abs_pos.2 hx), abs_of_pos h]
  show (uncayley (compactify (stripBoundary x))).re = x
  rw [uncay_comp (by rw [e]; exact (Complex.ofReal_im x).ge), e, Complex.ofReal_re]

theorem disc_one (γ : ℝ) (k : HField) : disc γ k {1} = 0 := by
  have m1 : Measurable fun x : ℝ => compactify (stripBoundary x) := P283.meas_bdm
  have h0 : ∀ᵐ x ∂ln γ k, x ≠ 0 := by have := P285.lenM_zero γ k; simpa [ae_iff] using this
  rw [P283.disc, Measure.map_apply m1 (measurableSet_singleton _)]
  refine measure_mono_null (t := {0}) (fun x hx => ?_) (P285.lenM_zero γ k)
  by_contra hn
  refine cpt_one (stripBoundary x) ?_ hx
  have e : (stripBoundary x).im = if x < 0 then Real.pi else 0 := by
    unfold stripBoundary; split_ifs <;> simp
  rw [Complex.exp_im, e]
  split_ifs <;> simp

theorem ar_disc {γ c : ℝ} (hγ : γ ≤ 2) {ω : StripNoise} (hc : chg γ quantumStrip Complex.exp (hl c γ ω) = st c ω) :
    (dA γ c ω).map uncayley = ar γ (hl c γ ω) := by
  have h0 : ∀ᵐ z ∂arM γ c ω, 0 ≤ (Complex.exp z).im := by
    have h := P98.area_off γ (st c ω) hγ
    have h2 : ∀ᵐ z ∂arM γ c ω, z ∈ points quantumStrip := by rw [ae_iff]; exact h
    exact h2.mono fun z hz => (im_exp hz).le
  unfold ar dA
  rw [hc, Measure.map_map meas_unc P98.measurable_compactify]
  exact Measure.map_congr (h0.mono fun z hz => uncay_comp hz)

theorem dA_one {γ c : ℝ} (hγ : γ ≤ 2) (ω : StripNoise) : dA γ c ω {1} = 0 := by
  rw [dA, Measure.map_apply P98.measurable_compactify (measurableSet_singleton _)]
  exact measure_mono_null (fun z hz hz' => cpt_one z (im_exp hz').le hz) (P98.area_off γ (st c ω) hγ)

/-- No atoms and full support, at the critical value. -/
theorem crit_dif (c₀ : ℝ) : ∀ᵐ ω ∂stripNoiseLaw, ln 2 (hl c₀ 2 ω) univ < ⊤ → Dif (ln 2 (hl c₀ 2 ω)) := by
  have hC := P149.local_chaos
  filter_upwards [P98.edge_critical hC, P283.le_ratio hC (Or.inr rfl), P283.st_chart, P283.crit_ae c₀] with ω h1 h2 h3 h5 hf
  have e : leM 2 (S04.drift 2) ω = S04.boundaryCritical hWin {0}ᶜ (P98.hlf 2 ω) := by
    rw [leM, P283.initial_two, ← h3]; rfl
  have d2 : leM 2 (S04.drift 2) ω ≪ leM 2 c₀ ω := by rw [h2 (S04.drift 2) c₀]; exact withDensity_absolutelyContinuous _ _
  have hs : ENNReal.ofReal (boundaryScale 2) ≠ 0 := (ENNReal.ofReal_pos.2 (P283.scale_pos P283.near_two)).ne'
  refine ⟨⟨hf⟩, h5.1, fun O hO hn => pos_iff_ne_zero.2 fun h0 => ?_⟩
  obtain ⟨x, hx, hx0⟩ : (O \ {0}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hc
    obtain ⟨y, hy⟩ := hn
    have := (isOpen_singleton_iff_nhds_eq_pure (0 : ℝ)).1 (by rwa [← (subset_singleton_iff_eq.1 hc).resolve_left (nonempty_iff_ne_empty.1 ⟨y, hy⟩)])
    exact (NeBot.ne (inferInstance : (𝓝[≠] (0 : ℝ)).NeBot)) (by rw [nhdsWithin, this, ← Filter.principal_singleton, inf_principal, inter_compl_self, principal_empty])
  have h4 := h1.2.2 (O \ {0}) (hO.sdiff isClosed_singleton) ⟨x, hx, hx0⟩ fun x hx => hx.2
  have h6 : ln 2 (hl c₀ 2 ω) (O \ {0}) = 0 := measure_mono_null sdiff_subset h0
  have h7 : leM 2 c₀ ω (O \ {0}) = 0 := (mul_eq_zero.1 (show ENNReal.ofReal (boundaryScale 2) * leM 2 c₀ ω (O \ {0}) = 0 from h6)).resolve_left hs
  rw [← e, d2 h7] at h4
  exact lt_irrefl _ h4

/-- What is known of a convergent sequence of beads. -/
structure Cv (u c : ℕ → ℝ) (c₀ : ℝ) (ω : StripNoise) : Prop where
  dif : Dif (ln 2 (hl c₀ 2 ω))
  arf : ar 2 (hl c₀ 2 ω) univ < ⊤
  lnf : ∀ n, ln (u n) (hl (c n) (u n) ω) univ < ⊤
  aref : ∀ n, ar (u n) (hl (c n) (u n) ω) univ < ⊤
  ln : Tendsto (fun n => fv (ln (u n) (hl (c n) (u n) ω))) atTop (𝓝 (fv (ln 2 (hl c₀ 2 ω))))
  ar : Tendsto (fun n => fv (ar (u n) (hl (c n) (u n) ω))) atTop (𝓝 (fv (ar 2 (hl c₀ 2 ω))))
  fld : P99.Conv (fun n => hl (c n) (u n) ω) (hl c₀ 2 ω)

/-- **The beads converge.** -/
theorem beads_conv : ∃ g ∈ Ico (3 / 2 : ℝ) 2, ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo g 2) → Tendsto u atTop (𝓝 2) → ∀ (c : ℕ → ℝ) (c₀ : ℝ), (∀ n, c n ∈ Icc (0 : ℝ) 1) →
    Tendsto c atTop (𝓝 c₀) → ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂stripNoiseLaw, Cv (u ∘ ms) (c ∘ ms) c₀ ω := by
  obtain ⟨g, hg, -, H⟩ := P283.pack P149.local_chaos 1
  refine ⟨max (3 / 2) g, ⟨le_max_left _ _, max_lt (by norm_num) hg.2⟩, fun u hu hu2 c c₀ hc hc₀ => ?_⟩
  have hu' : ∀ n, u n ∈ Ioo g 2 := fun n => ⟨(le_max_right _ _).trans_lt (hu n).1, (hu n).2⟩
  have hu3 : ∀ n, u n ∈ Ioo (3 / 2 : ℝ) 2 := fun n => ⟨(le_max_left _ _).trans_lt (hu n).1, (hu n).2⟩
  obtain ⟨ms, hms, h⟩ := H u hu' hu2 c c₀ hc hc₀
  refine ⟨ms, hms, ?_⟩
  have hb : ∀ n, 0 < boundaryScale (u n) := fun n => P99.scale_pos P149.untilted_limit P149.vanishing_tilt (Or.inl ⟨hg.1.trans (hu' n).1, (hu' n).2⟩)
  have hb₀ : 0 < boundaryScale 2 := P283.scale_pos P283.near_two
  have hbt : Tendsto (fun n => boundaryScale (u (ms n))) atTop (𝓝 (boundaryScale 2)) :=
    P283.scale_within.comp (tendsto_nhdsWithin_iff.2 ⟨hu2.comp hms.tendsto_atTop, Eventually.of_forall fun n => (hu3 _).2.le⟩)
  filter_upwards [h, crit_dif c₀, P98.hat_continuous, P283.hl_chart, P283.st_chart] with ω a1 a2 a3 a4 a5
  obtain ⟨f1, f2, f3, f4, f5⟩ := a1
  have dt : ∀ {γ c' : ℝ}, dB γ c' ω univ < ⊤ → disc γ (hl c' γ ω) univ < ⊤ := fun h => by
    rw [P283.disc_hl, Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  have lt : ∀ {γ c' : ℝ}, dB γ c' ω univ < ⊤ → ln γ (hl c' γ ω) univ < ⊤ := fun {γ c'} h => by
    have h1 := dt h
    rwa [P283.disc, Measure.map_apply P283.meas_bdm .univ, preimage_univ] at h1
  have at' : ∀ {γ c' : ℝ}, γ ≤ 2 → dA γ c' ω univ < ⊤ → P433.ar γ (hl c' γ ω) univ < ⊤ := fun {γ c'} hγ h => by
    rwa [← ar_disc hγ (a4 _ _), Measure.map_apply meas_unc .univ, preimage_univ]
  have hD : Tendsto (fun n => fv (disc (u (ms n)) (hl (c (ms n)) (u (ms n)) ω))) atTop (𝓝 (fv (disc 2 (hl c₀ 2 ω)))) := by
    simp only [P283.disc_hl, fv, P283.fv_smul hb₀, fun n => P283.fv_smul (hb n)]
    exact ((continuous_real_toNNReal.tendsto _).comp hbt).smul f5
  refine ⟨a2 (lt f3), at' le_rfl f2, fun n => lt (f1 _).2, fun n => at' (hu3 _).2.le (f1 _).1, ?_, ?_, ?_⟩
  · have h1 := undisc hD (fun n => dt (f1 _).2) (dt f3) (fun n => disc_one _ _) (disc_one _ _)
    have h2 := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1 Complex.continuous_re
    simpa only [fv_map Complex.measurable_re, ln_disc, Function.comp_apply] using h2
  · have h1 := undisc (M := fun n => dA (u (ms n)) (c (ms n)) ω) f4 (fun n => (f1 _).1) f2 (fun n => dA_one (hu3 _).2.le _) (dA_one le_rfl _)
    simpa only [ar_disc le_rfl (a4 c₀ 2), fun n => ar_disc (hu3 (ms n)).2.le (a4 (c (ms n)) (u (ms n))), Function.comp_apply] using h1
  · have h1 := P99.conv_chg Sk08.conf_log (hu2.comp hms.tendsto_atTop) two_ne_zero (P283.st_conv a3 (hc₀.comp hms.tendsto_atTop))
    simpa only [a5, Function.comp_apply] using h1

end CriticalFK.P433
