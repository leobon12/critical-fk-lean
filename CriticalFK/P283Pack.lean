import CriticalFK.P283Tight
import CriticalFK.P283Disc
import CriticalFK.P283Band
import CriticalFK.P88Canon

/-! P283: the two measures of the shapes converge weakly on the closed disk, with total masses, along subsequences; the moment of
order 3/4 of the length up to the critical value. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 (stripNoiseLaw StripNoise StripField compactify stripBoundary finiteVersion)
open CriticalFK.P98

theorem measurable_arM (γ c : ℝ) : Measurable (arM γ c) := (P99.measurable_stripArea γ).comp (measurable_st c)

theorem measurable_hl (c γ : ℝ) : Measurable (hl c γ) := by
  refine S03S2.meas_add measurable_snd ?_
  refine S03S2.meas_reg (u := fun (ω : StripNoise) z => hat 2 c ω.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) ?_ ?_
  · have hl : Measurable fun p : StripNoise × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
    exact ((measurable_hat 2 _).comp (measurable_fst.fst.prodMk hl)).sub (hl.const_mul _)
  · intro ω
    have hc : ContinuousOn (fun z : ℂ => condPos 2 c ω.1.2.2 (Real.log ‖z‖).toNNReal + condPos 2 c ω.1.2.1 (-Real.log ‖z‖).toNNReal)
        (points hWin) := by
      have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
        ContinuousOn.log continuous_norm.continuousOn fun z hz h0 => S03A6B.half_ne0' (norm_eq_zero.1 h0 ▸ hz)
      exact ((continuous_condPos 2 c ω.1.2.2).comp_continuousOn (continuous_real_toNNReal.comp_continuousOn hl)).add
        ((continuous_condPos 2 c ω.1.2.1).comp_continuousOn (continuous_real_toNNReal.comp_continuousOn hl.neg))
    have h2 : LocallyIntegrableOn (fun z : ℂ => Q γ * Real.log ‖z‖) (points hWin) := S03S2.loc_cont
      (continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun z hz h0 =>
        S03A6B.half_ne0' (norm_eq_zero.1 h0 ▸ hz)))
    refine LocallyIntegrableOn.sub ?_ h2
    refine LocallyIntegrableOn.mono (S03S2.loc_cont hc) ?_ ?_
    · exact ((measurable_hat 2 c).comp (measurable_const.prodMk (Real.measurable_log.comp measurable_norm))).aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      have p1 : ∀ (b : Fin 3 → MoT.HalfPath) (t : ℝ≥0), 0 ≤ condPos 2 c b t := fun b t => Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg (add_nonneg (p1 _ _) (p1 _ _))]
      unfold hat
      split_ifs
      · rw [norm_neg, Real.norm_of_nonneg (p1 _ _)]; linarith [p1 ω.1.2.1 (-Real.log ‖z‖).toNNReal]
      · rw [norm_neg, Real.norm_of_nonneg (p1 _ _)]; linarith [p1 ω.1.2.2 (Real.log ‖z‖).toNNReal]

theorem measurable_leM (γ c : ℝ) : Measurable (leM γ c) :=
  (P88.measurable_boundaryInitial γ S08L.flat_zero).comp (measurable_hl c γ)

theorem measurable_dA (γ c : ℝ) : Measurable (dA γ c) := (Measure.measurable_map _ measurable_compactify).comp (measurable_arM γ c)
theorem measurable_dB (γ c : ℝ) : Measurable (dB γ c) := (Measure.measurable_map _ measurable_bdmap).comp (measurable_leM γ c)

theorem dA_univ (γ c : ℝ) (ω : StripNoise) : dA γ c ω univ = arM γ c ω univ := by
  rw [dA, Measure.map_apply measurable_compactify MeasurableSet.univ, preimage_univ]
theorem dB_univ (γ c : ℝ) (ω : StripNoise) : dB γ c ω univ = leM γ c ω univ := by
  rw [dB, Measure.map_apply measurable_bdmap MeasurableSet.univ, preimage_univ]

/-! ## Compact parts of the disk -/

def box (k : ℕ) : Set ℂ := {z | |z.re| ≤ k ∧ 0 ≤ z.im ∧ z.im ≤ Real.pi}
def core' (k : ℕ) : Set ℂ := compactify '' box k

theorem box_compact (k : ℕ) : IsCompact (box k) := by
  have hc : IsClosed (box k) := (isClosed_le Complex.continuous_re.abs continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := k + Real.pi)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have h2 : |z.im| ≤ Real.pi := abs_le.2 ⟨by linarith [hz.2.1, Real.pi_pos], hz.2.2⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z, hz.1]

theorem box_im {k : ℕ} {z : ℂ} (hz : z ∈ box k) : 0 ≤ (Complex.exp z).im := by
  rw [Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2)

theorem core_compact' (k : ℕ) : IsCompact (core' k) :=
  (box_compact k).image_of_continuousOn (cayley_cont.comp Complex.continuous_exp.continuousOn fun _ hz => box_im hz)

theorem core_sub (k : ℕ) : core' k ⊆ D := by
  rintro _ ⟨z, hz, rfl⟩ h
  have hd := cayley_den (box_im hz)
  rcases h with h | h
  · have h : S04.cayley (Complex.exp z) = -1 := h
    unfold S04.cayley at h
    rw [div_eq_iff hd] at h
    exact Complex.exp_ne_zero z ((mul_eq_zero.1 (by linear_combination h : (2 : ℂ) * Complex.exp z = 0)).resolve_left two_ne_zero)
  · have h : S04.cayley (Complex.exp z) = 1 := h
    unfold S04.cayley at h
    rw [div_eq_iff hd] at h
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination -h : (2 : ℂ) * Complex.I = 0)

theorem dA_core {γ c : ℝ} (hγ : γ ≤ 2) (ω : StripNoise) (k : ℕ) :
    dA γ c ω (core' k)ᶜ ≤ arM γ c ω (Complex.exp ⁻¹' far ℂ k) := by
  rw [dA, Measure.map_apply measurable_compactify (core_compact' k).measurableSet.compl,
    P98.inter_eq (show arM γ c ω (points quantumStrip)ᶜ = 0 from area_off γ (st c ω) hγ)]
  refine measure_mono fun z hz => ?_
  obtain ⟨h1, h2⟩ := S06O2.mem_strip.1 hz.2
  show (k : ℝ) < |Real.log ‖Complex.exp z‖|
  rw [Complex.norm_exp, Real.log_exp]
  exact not_le.1 fun h => hz.1 ⟨z, ⟨h, h1.le, h2.le⟩, rfl⟩

theorem dB_core (γ c : ℝ) (ω : StripNoise) (k : ℕ) : dB γ c ω (core' k)ᶜ ≤ leM γ c ω (far ℝ k) := by
  rw [dB, Measure.map_apply measurable_bdmap (core_compact' k).measurableSet.compl]
  refine measure_mono fun x hx => ?_
  show (k : ℝ) < |Real.log ‖x‖|
  have h := boundary_im x
  exact not_le.1 fun h1 => hx ⟨stripBoundary x, ⟨by rw [boundary_re]; exact h1, h.1, h.2⟩, rfl⟩

/-- **The measures converge along subsequences**, and the length has a uniform moment of order 3/4. -/
theorem pack (hC : S04.U4_2_local_chaos) (D₀ : ℝ) : ∃ γ₀ : ℝ, S04.Subcritical γ₀ ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioc γ₀ 2, ∀ c ∈ Icc 0 D₀, ∫⁻ ω, leM γ c ω univ ^ (3 / 4 : ℝ) ∂stripNoiseLaw ≤ C) ∧
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo γ₀ 2) → Tendsto u atTop (𝓝 2) → ∀ (c : ℕ → ℝ) (c₀ : ℝ), (∀ n, c n ∈ Icc 0 D₀) →
      Tendsto c atTop (𝓝 c₀) → ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂stripNoiseLaw,
        (∀ n, dA (u n) (c n) ω univ < ⊤ ∧ dB (u n) (c n) ω univ < ⊤) ∧ dA 2 c₀ ω univ < ⊤ ∧ dB 2 c₀ ω univ < ⊤ ∧
        Tendsto (fun n => finiteVersion (dA (u (ms n)) (c (ms n)) ω)) atTop (𝓝 (finiteVersion (dA 2 c₀ ω))) ∧
        Tendsto (fun n => finiteVersion (dB (u (ms n)) (c (ms n)) ω)) atTop (𝓝 (finiteVersion (dB 2 c₀ ω))) := by
  obtain ⟨q, g₁, hq, hg₁, ⟨CA, hCA, a1⟩, a2⟩ := ar_moments P97.U4_2_whitney_of D₀
  obtain ⟨g₂, hg₂, C₂, hC₂, hb⟩ := latB_band hC
  obtain ⟨⟨CB, hCB, b1⟩, b2⟩ := le_moments (q := 3 / 4) (by norm_num) (by norm_num) hg₂ hC₂ hb D₀
  have hr : Real.sqrt (8 / 3) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨g₃, hg₃, hg₃'⟩ := exists_between hr
  let γ₀ := max g₃ (max g₁ g₂)
  have h0 : γ₀ < 2 := max_lt hg₃' (max_lt hg₁.2 hg₂.2)
  have hs0 : S04.Subcritical γ₀ := ⟨hg₃.trans_le (le_max_left _ _), h0⟩
  have m1 : ∀ γ ∈ Ioo γ₀ 2, γ ∈ Ioo g₁ 2 ∧ γ ∈ Ioo g₂ 2 ∧ S04.Subcritical γ := fun γ h =>
    ⟨⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt h.1, h.2⟩,
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt h.1, h.2⟩, ⟨hs0.1.trans h.1, h.2⟩⟩
  have hn : ∀ {u : ℕ → ℝ}, (∀ n, u n ∈ Ioo γ₀ 2) → Tendsto u atTop (𝓝 2) → Tendsto u atTop (𝓝[<] 2) := fun hu h2 =>
    tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun n => (hu n).2⟩
  have hfin : ∀ {u : ℕ → ℝ}, (∀ n, u n ∈ Ioo γ₀ 2) → ∀ n, u n ≤ 2 := fun hu n => (hu n).2.le
  refine ⟨γ₀, hs0, ⟨CB, hCB, fun γ hγ c hc => ?_⟩, fun u hu h2 c c₀ hc hc₀ => ?_⟩
  · rcases hγ.2.lt_or_eq with hlt | rfl
    · exact b1 γ (m1 γ ⟨hγ.1, hlt⟩).2.1 c hc
    · obtain ⟨u, -, hu, hu2⟩ := exists_seq_strictMono_tendsto' h0
      obtain ⟨ms, hms, H⟩ := disc_local hC (hn hu hu2) (fun n => (m1 _ (hu n)).2.2) (tendsto_const_nhds (x := c))
      have me : ∀ n, Measurable fun ω => dB (u (ms n)) c ω univ := fun n =>
        (Measure.measurable_coe MeasurableSet.univ).comp (measurable_dB _ _)
      have hm : ∀ n, ∫⁻ ω, dB (u (ms n)) c ω univ ^ (3 / 4 : ℝ) ∂stripNoiseLaw ≤ CB := fun n => by
        simp only [dB_univ]; exact b1 _ (m1 _ (hu _)).2.1 c hc
      have hL := H.mono fun ω h => h.2
      have hloc : S04.LocalMeasureProbability stripNoiseLaw D atTop (fun n ω => dB (u (ms n)) c ω) (dB 2 c) := by
        intro f hf hfc hfD
        obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
        exact inProb_iff.2 (tendstoInMeasure_of_tendsto_ae (fun n => int_meas (measurable_dB _ _)
          (fin_of_moment (me n) (by norm_num) hCB (hm n)) hf hB) (hL.mono fun ω h => h.2.2 f hf hfc hfD))
      have h3 := moment_limit isOpen_D Subset.rfl hloc (hL.mono fun ω h => h.2.1)
        (Eventually.of_forall fun n => ((Measure.measurable_coe isOpen_D.measurableSet).comp (measurable_dB _ _)).aemeasurable)
        (q := 3 / 4) (by norm_num) (Eventually.of_forall fun n =>
          (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) (by norm_num)).trans (hm n))
      refine le_trans (lintegral_mono_ae (hL.mono fun ω h => ?_)) h3
      show leM 2 c ω univ ^ _ ≤ dB 2 c ω D ^ _
      rw [← dB_univ, P98.inter_eq h.1 univ, univ_inter]
  · obtain ⟨ms, hms, H⟩ := disc_local hC (hn hu h2) (fun n => (m1 _ (hu n)).2.2) hc₀
    obtain ⟨m₁, hm₁, H₁⟩ := tight (M := fun n => dA (u (ms n)) (c (ms n))) isOpen_D (fun n => measurable_dA _ _) (measurable_dA 2 c₀)
      (H.mono fun ω h => h.1) hq hCA (fun n => by simp only [dA_univ]; exact a1 _ (m1 _ (hu _)).1 _ (hc _)) fun η hη => by
        obtain ⟨K, hK⟩ := a2 η hη
        exact ⟨core' K, core_compact' K, core_sub K, fun n =>
          (lintegral_mono fun ω => ENNReal.rpow_le_rpow (dA_core (hfin hu _) ω K) hq.le).trans (hK _ (m1 _ (hu _)).1 _ (hc _))⟩
    obtain ⟨m₂, hm₂, H₂⟩ := tight (M := fun n => dB (u (ms (m₁ n))) (c (ms (m₁ n)))) isOpen_D (fun n => measurable_dB _ _)
      (measurable_dB 2 c₀) (H.mono fun ω h => ⟨h.2.1, h.2.2.1, fun f a b d => (h.2.2.2 f a b d).comp hm₁.tendsto_atTop⟩)
      (q := 3 / 4) (by norm_num) hCB
      (fun n => by simp only [dB_univ]; exact b1 _ (m1 _ (hu _)).2.1 _ (hc _)) fun η hη => by
        obtain ⟨K, hK⟩ := b2 η hη
        exact ⟨core' K, core_compact' K, core_sub K, fun n =>
          (lintegral_mono fun ω => ENNReal.rpow_le_rpow (dB_core _ _ ω K) (by norm_num)).trans (hK _ (m1 _ (hu _)).2.1 _ (hc _))⟩
    have f1 : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, dA (u n) (c n) ω univ < ⊤ := ae_all_iff.2 fun n =>
      fin_of_moment ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_dA _ _)) hq hCA
        (by simp only [dA_univ]; exact a1 _ (m1 _ (hu _)).1 _ (hc _))
    have f2 : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, dB (u n) (c n) ω univ < ⊤ := ae_all_iff.2 fun n =>
      fin_of_moment ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_dB _ _)) (q := 3 / 4) (by norm_num) hCB
        (by simp only [dB_univ]; exact b1 _ (m1 _ (hu _)).2.1 _ (hc _))
    refine ⟨ms ∘ m₁ ∘ m₂, hms.comp (hm₁.comp hm₂), ?_⟩
    filter_upwards [H₁, H₂, f1, f2] with ω r1 r2 r3 r4
    exact ⟨fun n => ⟨r3 n, r4 n⟩, r1.2.1, r2.2.1, r1.2.2.comp hm₂.tendsto_atTop, r2.2.2⟩

end CriticalFK.P283
