import CriticalFK.P210Contact
import CriticalFK.P210Chart
import IGBlueprint.Lib.N9_3FinPiece

/-! P210 (Lemma 6.5): the curve of a node on a boundary side, read in a chart, is unlikely to come
near a point which is far from the side; the bound is linear in the area of the chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N9_3Fin

/-- A cutoff with bounded derivative. -/
theorem bump {v r : ℝ} (hv : 0 < v) (hr : v < r) : ∃ (u : ℂ → ℝ) (M : ℝ), 0 < M ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ HasCompactSupport u ∧
    (∀ z ∈ closedBall (0 : ℂ) v, u z = 1) ∧ (∀ z ∉ ball (0 : ℂ) r, u z = 0) ∧ (∀ z, ‖fderiv ℝ u z‖ ≤ M) ∧ ∀ z ∉ closedBall (0 : ℂ) r, fderiv ℝ u z = 0 := by
  let F : ContDiffBump (0 : ℂ) := ⟨v, r, hv, hr⟩
  have hs : HasCompactSupport (F : ℂ → ℝ) := F.hasCompactSupport
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F : ℂ → ℝ) := F.contDiff
  have hd : Continuous (fderiv ℝ (F : ℂ → ℝ)) := hc.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hd
  refine ⟨F, max M 1, lt_max_of_lt_right one_pos, hc, hs, fun z hz => F.one_of_mem_closedBall hz, fun z hz => ?_, fun z => (hM z).trans (le_max_left _ _), fun z hz => ?_⟩
  · exact F.zero_of_le_dist (not_lt.1 hz)
  · by_contra h
    have h1 : z ∈ tsupport (fderiv ℝ (F : ℂ → ℝ)) := subset_tsupport _ h
    have h2 := tsupport_fderiv_subset ℝ h1
    rw [F.tsupport_eq] at h2; exact hz h2

/-- The energy of a cutoff in a chart, by the area of the chart. -/
theorem cut_area {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Sopen) (hi : InjOn G Sopen) {u : ℂ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) {f : ℂ → ℝ}
    (hf : ∀ z ∈ Sopen, f z = u (G z)) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∫⁻ w in G '' Sopen, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) ≤ ENNReal.ofReal E) :
    CutoffEnergy SWin f E := by
  obtain ⟨g, h, h1, h2, -⟩ := cut_energy hG hi hu hc hf le_rfl
  have hconf : QuantumZipper.K3.IsConformalOnto G Sopen (G '' Sopen) :=
    ⟨isOpen_Sopen, hG, hi, rfl, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_Sopen hG hi hz⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hue : ∀ z ∈ Sopen, f =ᶠ[𝓝 z] u ∘ G := fun z hz => Filter.eventually_of_mem (isOpen_Sopen.mem_nhds hz) hf
  have hfs : ContDiffOn ℝ 1 f Sopen := by
    refine ContDiffOn.congr (f := u ∘ G) ?_ hf
    exact (hu.comp_contDiffOn hconf.contDiffOn).of_le (by exact_mod_cast le_top)
  have h3 : ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal E := by
    calc _ = ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ (u ∘ G) z‖ ^ 2) :=
          setLIntegral_congr_fun isOpen_Sopen.measurableSet fun z hz => by rw [(hue z hz).fderiv_eq]
      _ = _ := QuantumZipper.K3.lintegral_norm_fderiv_sq_comp hconf hu
      _ ≤ _ := hE
  have hm : Measurable fun z => ‖fderiv ℝ f z‖ ^ 2 := (measurable_fderiv ℝ f).norm.pow_const 2
  have hfi : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) Sopen := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact h3.trans_lt ENNReal.ofReal_lt_top
  have hsq : ∀ z, ‖fderiv ℝ f z‖ ^ 2 = (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 := fun z => QuantumZipper.K3.norm_sq_clm_complex _
  have hpi : ∀ v : ℂ, (∀ z, (fderiv ℝ f z v) ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2) → IntegrableOn (fun z => (fderiv ℝ f z v) ^ 2) Sopen := fun v hv => by
    refine hfi.mono' ((measurable_fderiv_apply_const ℝ f v).pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hv z
  have hp := points_SWin
  refine ⟨fun z => fderiv ℝ f z 1, fun z => fderiv ℝ f z Complex.I,
    weak_of_contDiffOn (by rw [hp]; exact hfs) 1 (by rw [hp]; exact hpi 1 fun z => by rw [hsq]; nlinarith [sq_nonneg (fderiv ℝ f z Complex.I)]),
    weak_of_contDiffOn (by rw [hp]; exact hfs) Complex.I (by rw [hp]; exact hpi Complex.I fun z => by rw [hsq]; nlinarith [sq_nonneg (fderiv ℝ f z 1)]), ?_⟩
  rw [hp]
  simp only [← hsq]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hE0 h3

/-- **The test**, with the cost of a chart of small area. -/
theorem area_test {v r : ℝ} (hv : 0 < v) (hr : v < r) : ∃ M : ℝ, 0 < M ∧ ∀ {Φ : SphereMap} {s : Side}, N9_3Fin.Cht Φ →
    (∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) → Φ p ∉ pt '' ball (0 : ℂ) r) → ∀ {E : ℝ}, 0 ≤ E →
      ENNReal.ofReal (M ^ 2) * volume (localCoord Φ '' H ∩ ball 0 r) ≤ ENNReal.ofReal E →
        ∃ R : StripTest, R.valid ∧ R.atBank = s.opp ∧ R.cost = E ∧ R.area = nearArea Φ 0 v := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hr
  obtain ⟨u, M, hM, us, uc, u1, u0, uM, uz⟩ := bump hv hm1
  refine ⟨M, hM, fun {Φ s} hΦ hout {E} hE0 hE => ?_⟩
  have e0 : ((0 : ℝ) : ℂ) = 0 := rfl
  have hout' : ∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) → Φ p ∉ pt '' ball ((0 : ℝ) : ℂ) r := hout
  have hfc : ContinuousOn (fun z => ext u (Φ (logPoint z))) Sclosed :=
    (continuous_ext us.continuous uc).comp_continuousOn (continuousOn_read hΦ)
  have h00 : ∀ p : Sph, p ∉ pt '' ball (0 : ℂ) m → ext u p = 0 := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => exact u0 z fun h => hp ⟨z, h, rfl⟩
  have hb2 : pt '' ball (0 : ℂ) m ⊆ pt '' ball (0 : ℂ) r := image_mono (ball_subset_ball hm2.le)
  refine ⟨⟨nearArea Φ 0 v, univ, fun z => ext u (Φ (logPoint z)), E, s.opp⟩,
    ⟨isOpen_univ, fun z hz => hz.1, isClosed_nearArea hΦ 0 _, hfc, ?_, ?_,
      fun z _ hz => absurd (mem_univ z) hz, ?_, joining hΦ hr hout', hE0, ?_⟩, rfl, rfl, rfl⟩
  · rintro z ⟨-, ζ, hζ, e⟩
    show ext u (Φ (logPoint z)) = 1
    rw [← e]
    exact u1 ζ hζ
  · intro z hz hzb
    refine h00 _ fun h => ?_
    rw [N9_3Fin.opp_opp] at hzb
    exact hout _ (logPoint_mem hz) (Or.inr (Or.inr (logPoint_bank hzb))) (hb2 h)
  · have hcl : IsClosed (pt '' closedBall (0 : ℂ) m) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hcb : pt '' closedBall (0 : ℂ) m ⊆ pt '' ball (0 : ℂ) r := image_mono (closedBall_subset_ball hm2)
    have near : ∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) → ∀ᶠ q in 𝓝[closure half] p, ext u (Φ q) = 0 := fun p hp hp' => by
      have h2 := (hΦ.cont p hp).eventually (hcl.isOpen_compl.mem_nhds fun h => hout p hp hp' (hcb h))
      filter_upwards [h2] with q hq
      exact h00 _ fun h => hq (image_mono ball_subset_closedBall h)
    have n0 := near _ N17_2Chart.pt_zero_mem (Or.inl rfl)
    have n1 := near _ N17_2Chart.pole_mem (Or.inr (Or.inl rfl))
    obtain ⟨O0, hO0, hO0'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n0
    obtain ⟨O1, hO1, hO1'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n1
    have g0 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O0 := by
      obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (0 : ℂ)) hO0)
      filter_upwards [gt_mem_nhds hδ] with ρ hρ z hz
      exact h2 (by rwa [mem_ball_zero_iff, hz])
    have g1 : ∀ᶠ ρ in atTop, ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O1 := by
      have h2 := (N9_3Fin.tendsto_pt_pole_norm).eventually hO1
      rw [eventually_comap] at h2
      filter_upwards [h2] with ρ hρ z hz using hρ z hz
    obtain ⟨b0, hb0⟩ := eventually_atBot.1 (Real.tendsto_exp_atBot.eventually g0)
    obtain ⟨b1, hb1⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually g1)
    refine ⟨max |b0| |b1|, fun z hz hzB => ?_⟩
    have hzc := logPoint_mem hz
    rcases le_total 0 z.re with h2 | h2
    · rw [abs_of_nonneg h2] at hzB
      have h3 : b1 ≤ z.re := ((le_abs_self _).trans (le_max_right _ _)).trans hzB.le
      exact hO1' ⟨hb1 _ h3 _ (Complex.norm_exp z), hzc⟩
    · rw [abs_of_nonpos h2] at hzB
      have h3 : z.re ≤ b0 := by
        have := (neg_abs_le b0)
        have := (le_max_left |b0| |b1|)
        linarith
      exact hO0' ⟨hb0 _ h3 _ (Complex.norm_exp z), hzc⟩
  · have hGd : DifferentiableOn ℂ (localCoord Φ ∘ Complex.exp) Sopen :=
      hΦ.diff.comp Complex.differentiable_exp.differentiableOn fun z hz => logPoint_half hz
    refine cut_area (G := localCoord Φ ∘ Complex.exp) hGd (hΦ.injH.comp exp_inj fun z hz => logPoint_half hz) us uc ?_ hE0 (le_trans ?_ hE)
    · intro z hz
      show ext u (Φ (pt (Complex.exp z))) = u (localCoord Φ (Complex.exp z))
      rw [hΦ.pt_eq (logPoint_half hz)]
      rfl
    · have hsub : (localCoord Φ ∘ Complex.exp) '' Sopen ⊆ localCoord Φ '' H := by
        rw [image_comp]; exact image_mono (by rintro _ ⟨z, hz, rfl⟩; exact logPoint_half hz)
      calc ∫⁻ w in (localCoord Φ ∘ Complex.exp) '' Sopen, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)
          ≤ ∫⁻ w in localCoord Φ '' H, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := lintegral_mono_set hsub
        _ ≤ ∫⁻ w in localCoord Φ '' H, (ball (0 : ℂ) r).indicator (fun _ => ENNReal.ofReal (M ^ 2)) w := by
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ closedBall (0 : ℂ) m
            · rw [indicator_of_mem (closedBall_subset_ball hm2 hw)]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (uM w) 2)
            · show ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) ≤ _
              rw [uz w hw]; simp
        _ = _ := by
            rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball, inter_comm]

theorem side_cum (s : Side) : (∀ x, 0 ≤ x → (Ty.side s).word.cum s x ≤ 0) ∧ ∀ x, 0 ≤ x → avoid 4 ≤ (Ty.side s).word.cum s.opp x := by
  cases s
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · show (Word.adjacent (-1) 0).cum .left x ≤ 0
      rw [N7_1.cum_adj_left (-1) 0 hx]; norm_num
    · show avoid 4 ≤ (Word.adjacent (-1) 0).cum .right x
      rw [N7_1.cum_adj_right (-1) 0 hx]; unfold avoid; norm_num
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · show (Word.adjacent 0 (-1)).cum .right x ≤ 0
      rw [N7_1.cum_adj_right 0 (-1) hx]; norm_num
    · show avoid 4 ≤ (Word.adjacent 0 (-1)).cum .left x
      rw [N7_1.cum_adj_left 0 (-1) hx]; unfold avoid; norm_num

/-- **The barrier.** -/
theorem barrier {v r : ℝ} (hv : 0 < v) (hr : v < r) : ∃ C : ℝ≥0, ∀ (s : Side) (Φ : SphereMap), N9_3Fin.Cht Φ →
    (∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) → Φ p ∉ pt '' ball (0 : ℂ) r) →
      clw (.side s) {c | ∃ p ∈ c.trace, Φ p ∈ pt '' closedBall (0 : ℂ) v} ≤ C * volume (localCoord Φ '' H ∩ ball 0 r) := by
  obtain ⟨a, D, ha, hD, hdisk⟩ := disk_side Ty.ordinary_four le_rfl
  obtain ⟨C₀, hC₀, hext⟩ := N10_2Ext.exists_ext
  obtain ⟨L, c, hL, hc, hest⟩ := N10_2.n10_2_of_ext hC₀ hext D a hD ha
  obtain ⟨M, hM, htest⟩ := area_test hv hr
  refine ⟨Real.toNNReal ((1 + L / c) * M ^ 2), fun s Φ hΦ hout => ?_⟩
  obtain ⟨hw1, hw2⟩ := side_cum s
  have hw := (Ty.side s).word_ready
  have hP := prob_chordal Ty.ordinary_four hw
  rw [clw_live (τ := .side s) trivial]
  have hfin : volume (localCoord Φ '' H ∩ ball 0 r) ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  set A := (volume (localCoord Φ '' H ∩ ball 0 r)).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have eA : volume (localCoord Φ '' H ∩ ball 0 r) = ENNReal.ofReal A := (ENNReal.ofReal_toReal hfin).symm
  have hgoal : (((1 + L / c) * M ^ 2).toNNReal : ℝ≥0∞) * volume (localCoord Φ '' H ∩ ball 0 r) = ENNReal.ofReal ((1 + L / c) * (M ^ 2 * A)) := by
    rw [eA, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]; rfl
  rw [hgoal]
  set E := M ^ 2 * A with hEd
  have hE0 : 0 ≤ E := by positivity
  by_cases hE1 : E ≤ 1
  swap
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    push Not at hE1
    have : 0 ≤ L / c := by positivity
    nlinarith
  obtain ⟨R, hR, hb, hcost, harea⟩ := htest hΦ hout hE0 (by rw [eA, ← ENNReal.ofReal_mul (by positivity)])
  obtain ⟨g0, g1⟩ := hest 4 (Ty.side s).word Ty.ordinary_four hw (ι := Unit) (fun _ => R) E hE0 hE1 (fun _ => ⟨hR, fun y _ hyb => by
      rw [hb] at hyb; exact hdisk _ s hw hw1 hw2 y hyb⟩)
    (fun i j h => absurd rfl h) (fun F => by
      calc ∑ i ∈ F, R.cost ≤ ∑ i : Unit, R.cost :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by rw [hcost]; exact hE0
        _ = E := by simp [hcost])
  have hsub : ∀ᵐ c ∂chordal 4 (Ty.side s).word, (∃ p ∈ c.trace, Φ p ∈ pt '' closedBall (0 : ℂ) v) → ∃ _ : Unit, enters c R.area := by
    filter_upwards [N3_2.ae_trace Ty.ordinary_four.1 hw.1] with c hc
    rintro ⟨p, hp, hpx⟩
    have hpc := hc hp
    have hsb : pt '' closedBall (0 : ℂ) v ⊆ pt '' ball (0 : ℂ) r := image_mono (closedBall_subset_ball hr)
    have hp0 : p ≠ pt 0 := fun e => hout p hpc (Or.inl e) (hsb hpx)
    have hp1 : p ≠ pole := fun e => hout p hpc (Or.inr (Or.inl e)) (hsb hpx)
    obtain ⟨h4, h5⟩ := lg_spec hpc hp0 hp1
    refine ⟨(), lg p, ⟨h4, by show logPoint (lg p) ∈ c.trace; rwa [h5]⟩, ?_⟩
    rw [harea]
    exact ⟨h4, by rwa [h5]⟩
  rcases hE0.eq_or_lt with h0 | h0
  · have h1 := g0 h0.symm ()
    refine le_trans (le_of_eq ?_) (bot_le (a := ENNReal.ofReal ((1 + L / c) * E)))
    refine (measure_eq_zero_iff_ae_notMem).2 ?_
    filter_upwards [hsub] with c hc hcon
    obtain ⟨-, w, -, hw⟩ := hc hcon
    rw [h1] at hw; exact hw
  · have h1 := g1 h0
    refine (measure_mono_ae (t := {c | ∃ _ : Unit, enters c R.area}) hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    have h2 : Real.exp (-c / E) ≤ E / c := by
      rw [show -c / E = -(c / E) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith [Real.add_one_le_exp (c / E)]
    calc L * Real.exp (-c / E) ≤ L * (E / c) := by gcongr
      _ ≤ (1 + L / c) * E := by rw [show L * (E / c) = L / c * E by ring]; linarith

end CriticalFK.P210
