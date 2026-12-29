import CriticalFK.P98AreaPack

/-! P98: the boundary length of the disk up to the critical value: moments, tails and convergence of all bounded tests. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape slab stripBoundary)

theorem measurable_lenIs (hC : S04.U4_2_local_chaos) (γ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun ω => lenI γ ω A := (Measure.measurable_coe hA).comp (measurable_lenI hC γ)

theorem lenI_local (hC : S04.U4_2_local_chaos) :
    S04.LocalMeasureProbability stripNoiseLaw {0}ᶜ (𝓝[<] (2 : ℝ)) lenI (lenI 2) := by
  intro f h1 h2 h3
  refine inProb_congr (edge_local hC f h1 h2 h3) ?_ (ae_of_all _ fun ω => by simp only [lenI_two])
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact ae_of_all _ fun ω => by
    show _ = ∫ x, f x ∂lenI γ ω
    rw [lenI_lt (ne_of_lt hγ)]; rfl

theorem lenB_off (γ : ℝ) (ω : StripNoise) : lenB γ ω ({0}ᶜ)ᶜ = 0 := by
  show _ * edgeLen γ {0}ᶜ (hlf γ ω) ({0}ᶜ)ᶜ = 0
  rw [edge_off, mul_zero]

theorem far_open (K : ℕ) : IsOpen (far ℝ K) := by
  have e : far ℝ K = {0}ᶜ ∩ (fun x : ℝ => |Real.log ‖x‖|) ⁻¹' Ioi (K : ℝ) := by
    ext x
    refine ⟨fun h => ⟨fun h0 => ?_, h⟩, fun h => h.2⟩
    have h1 : (K : ℝ) < |Real.log ‖x‖| := h
    rw [mem_singleton_iff.1 h0, norm_zero, Real.log_zero, abs_zero] at h1
    exact absurd h1 (not_lt.2 K.cast_nonneg)
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_compl_singleton isOpen_Ioi
  exact (ContinuousOn.log continuous_norm.continuousOn fun x hx => norm_ne_zero_iff.2 hx).abs

theorem far_sub (K : ℕ) : far ℝ K ⊆ {0}ᶜ := fun x h h0 => by
  have h1 : (K : ℝ) < |Real.log ‖x‖| := h
  rw [mem_singleton_iff.1 h0, norm_zero, Real.log_zero, abs_zero] at h1
  exact absurd h1 (not_lt.2 K.cast_nonneg)

/-- A compact part of the punctured line. -/
def annul (K : ℕ) : Set ℝ := (fun x : ℝ => ‖x‖) ⁻¹' Icc (Real.exp (-K)) (Real.exp K)

theorem ring_compact (K : ℕ) : IsCompact (annul K) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.exp K)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]; exact hz.2

theorem ring_sub (K : ℕ) : annul K ⊆ {0}ᶜ := fun x hx h0 => by
  have h1 : Real.exp (-K) ≤ ‖x‖ := hx.1
  rw [mem_singleton_iff.1 h0, norm_zero] at h1
  exact absurd h1 (not_le.2 (Real.exp_pos _))

theorem ring_compl (K : ℕ) : (annul K)ᶜ ∩ {0}ᶜ = far ℝ K := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have hp : 0 < ‖x‖ := norm_pos_iff.2 h2
    show (K : ℝ) < |Real.log ‖x‖|
    refine not_le.1 fun h => h1 ?_
    have h3 := abs_le.1 h
    exact ⟨(Real.le_log_iff_exp_le hp).1 h3.1, (Real.log_le_iff_le_exp hp).1 h3.2⟩
  · intro h
    have h2 := far_sub K h
    have hp : 0 < ‖x‖ := norm_pos_iff.2 h2
    refine ⟨fun h1 => ?_, h2⟩
    have h3 : (K : ℝ) < |Real.log ‖x‖| := h
    exact absurd h3 (not_lt.2 (abs_le.2 ⟨(Real.le_log_iff_exp_le hp).2 h1.1, (Real.log_le_iff_le_exp hp).2 h1.2⟩))

theorem len_pack (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ γ₀ < 2 ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioc γ₀ 2, ∫⁻ ω, lenI γ ω univ ^ q ∂stripNoiseLaw ≤ C) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ K : ℕ, ∀ γ ∈ Ioc γ₀ 2,
      stripNoiseLaw {ω | ENNReal.ofReal ε < lenI γ ω (far ℝ K)} ≤ ENNReal.ofReal δ) ∧
    ∀ F : ℝ → ℝ, ContinuousOn F {0}ᶜ → Measurable F → ∀ B : ℝ, 0 ≤ B → (∀ x, |F x| ≤ B) →
      S04.InProbability stripNoiseLaw (𝓝[<] (2 : ℝ)) (fun γ ω => ∫ x, F x ∂lenI γ ω) (fun ω => ∫ x, F x ∂lenI 2 ω) := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, ⟨C, hCt, h1⟩, h2⟩ := len_moments hC
  have hD : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  have hcr := edge_critical hC
  have hf₂ : ∀ᵐ ω ∂stripNoiseLaw, ∀ K, IsCompact K → K ⊆ {0}ᶜ → lenI 2 ω K < ⊤ := by
    filter_upwards [hcr] with ω hω K hK hKU
    rw [lenI_two]; exact hω.1.2 K hK hKU
  have hoff : ∀ᵐ ω ∂stripNoiseLaw, lenI 2 ω ({0}ᶜ)ᶜ = 0 := by
    filter_upwards [hcr] with ω hω
    rw [lenI_two]; exact hω.1.1
  have hev := Ioo_near hγ₀.2
  have hprob : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ K : ℕ, ∀ γ ∈ Ioc γ₀ 2,
      stripNoiseLaw {ω | ENNReal.ofReal ε < lenI γ ω (far ℝ K)} ≤ ENNReal.ofReal δ := fun ε δ hε hδ => by
    obtain ⟨K, hK⟩ := h2 (eta q ε δ) (eta_pos hε hδ)
    have hlt : ∀ γ ∈ Ioo γ₀ 2, stripNoiseLaw {ω | ENNReal.ofReal ε < lenI γ ω (far ℝ K)} ≤ ENNReal.ofReal δ := fun γ hγ =>
      prob_eta (measurable_lenIs hC γ (measurableSet_far ℝ K)).aemeasurable hq hε (by
        simp only [lenI_lt hγ.2.ne]; exact hK γ hγ)
    refine ⟨K, fun γ hγ => ?_⟩
    rcases hγ.2.lt_or_eq with h | rfl
    · exact hlt γ ⟨hγ.1, h⟩
    · exact prob_limit (far_open K) (far_sub K) (lenI_local hC) hf₂ (hev.mono hlt)
  refine ⟨q, γ₀, hq, hγ₀.2, ⟨C, hCt, fun γ hγ => ?_⟩, hprob, fun F hF hFm B hB0 hB => ?_⟩
  · rcases hγ.2.lt_or_eq with h | rfl
    · simp only [lenI_lt h.ne]; exact h1 γ ⟨hγ.1, h⟩
    · have h4 := moment_limit hD Subset.rfl (lenI_local hC) hf₂
        (Eventually.of_forall fun γ => (measurable_lenIs hC γ hD.measurableSet).aemeasurable) hq (C := C)
        (hev.mono fun γ hγ => (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) hq.le).trans (by
          simp only [lenI_lt hγ.2.ne]; exact h1 γ hγ))
      refine le_trans (le_of_eq (lintegral_congr_ae (hoff.mono fun ω hω => ?_))) h4
      show _ ^ q = _ ^ q
      rw [inter_eq hω univ, univ_inter]
  · refine weak_of_local hD (lenI_local hC) (hev.mono fun γ hγ => ae_of_all _ fun ω K hK hKU => by
      rw [lenI_lt hγ.2.ne]; exact edge_fin hγ.2 _ hK hKU) hf₂ (fun ε δ hε hδ => ?_) hF hFm hB0 hB
    obtain ⟨K, hK⟩ := hprob ε δ hε hδ
    refine ⟨annul K, ring_compact K, ring_sub K, hev.mono fun γ hγ => ?_, ?_⟩
    · refine le_trans (measure_mono fun ω hω => ?_) (hK γ ⟨hγ.1, hγ.2.le⟩)
      have h5 : ENNReal.ofReal ε < lenI γ ω (annul K)ᶜ := hω
      rw [inter_eq (by rw [lenI_lt hγ.2.ne]; exact lenB_off γ ω : lenI γ ω ({0}ᶜ)ᶜ = 0), ring_compl] at h5
      exact h5
    · refine le_trans (measure_mono_ae (hoff.mono fun ω h0 hω => ?_)) (hK 2 ⟨hγ₀.2, le_rfl⟩)
      have h5 : ENNReal.ofReal ε < lenI 2 ω (annul K)ᶜ := hω
      rw [inter_eq h0, ring_compl] at h5
      exact h5

end CriticalFK.P98
