import CriticalFK.P434Couple
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! P434, part 5: the coupling lemma for kernels. `G n` is a kernel of mass at most 1 from the reference sample to the `n`-th sample, its mean is
below the law `ν n`, and its mass tends to 1. Then one probability space carries the reference sample and samples with the exact laws `ν n`, and
almost surely the `n`-th pair is typical for `P ⊗ G n` for all large `n`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P434

/-- The normalized kernel, with `m` where the mass vanishes. -/
theorem exists_normal {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S] (G : Kernel Ω S) [IsFiniteKernel G] :
    ∃ N : Kernel Ω S, IsMarkovKernel N ∧ ∀ ω, G ω univ • N ω = G ω := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hm : Measurable fun ω => G ω univ := G.measurable_coe MeasurableSet.univ
  have hf : ∀ ω, G ω univ ≠ ⊤ := fun ω => measure_ne_top _ _
  set f : Ω → Measure S := fun ω => if G ω univ = 0 then Measure.dirac s₀ else (G ω univ)⁻¹ • G ω with hfd
  have hfm : Measurable f := by
    refine Measurable.ite (hm (measurableSet_singleton 0)) measurable_const (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hm.inv.mul (G.measurable_coe hB)
  refine ⟨⟨f, hfm⟩, ⟨fun ω => ?_⟩, fun ω => ?_⟩
  · show IsProbabilityMeasure (f ω)
    simp only [hfd]
    by_cases h0 : G ω univ = 0
    · rw [ite_eq_left h0]; infer_instance
    · rw [ite_eq_right h0]; exact ⟨by simp [ENNReal.inv_mul_cancel h0 (hf ω)]⟩
  · show G ω univ • f ω = G ω
    simp only [hfd]
    by_cases h0 : G ω univ = 0
    · rw [h0, zero_smul, Measure.measure_univ_eq_zero.1 h0]
    · rw [ite_eq_right h0, smul_smul, ENNReal.mul_inv_cancel h0 (hf ω), one_smul]

theorem couple_kernel {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] (P : Measure Ω)
    [IsProbabilityMeasure P] {ν : ℕ → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {G : ℕ → Kernel Ω S} (hG1 : ∀ n ω, G n ω univ ≤ 1)
    (h : ∀ n, (P ⊗ₘ G n).map Prod.snd ≤ ν n) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω univ) atTop (𝓝 1))
    {good : ℕ → Ω × S → Prop} (hg : ∀ n, ∀ᵐ x ∂P ⊗ₘ G n, good n x) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (π : Ω' → Ω) (W : ℕ → Ω' → S),
      MeasurePreserving π P' P ∧ (∀ n, Measurable (W n) ∧ P'.map (W n) = ν n) ∧ ∀ᵐ x ∂P', ∀ᶠ n in atTop, good n (π x, W n x) := by
  have hfin : ∀ n, IsFiniteKernel (G n) := fun n => ⟨1, ENNReal.one_lt_top, hG1 n⟩
  choose N hN hNG using fun n => exists_normal (G n)
  choose f hf hfN using fun n => Kernel.exists_measurable_map_eq_unitInterval (N n)
  set Λ : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume with hΛ
  set a : ℕ → Ω × (ℕ → unitInterval) → ℝ≥0∞ := fun n x => G n x.1 univ with ha
  set Y : ℕ → Ω × (ℕ → unitInterval) → S := fun n x => f n x.1 (x.2 n) with hY
  have ham : ∀ n, Measurable (a n) := fun n => ((G n).measurable_coe MeasurableSet.univ).comp measurable_fst
  have hYm : ∀ n, Measurable (Y n) := fun n => (hf n).comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
  have key : ∀ n, ((P.prod Λ).withDensity (a n)).map (fun x => (x.1, Y n x)) = P ⊗ₘ G n := fun n => by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hj : Measurable fun x => (x.1, Y n x) := measurable_fst.prodMk (hYm n)
    have hFj : Measurable fun x : Ω × (ℕ → unitInterval) => F (x.1, Y n x) := hF.comp hj
    rw [lintegral_map hF hj, lintegral_withDensity_eq_lintegral_mul _ (ham n) hFj, lintegral_prod _ ((ham n).mul hFj).aemeasurable,
      Measure.lintegral_compProd hF]
    refine lintegral_congr fun ω => ?_
    have h1 : Measurable fun v : unitInterval => F (ω, f n ω v) := hF.comp (measurable_const.prodMk ((hf n).comp (measurable_const.prodMk measurable_id)))
    have h2 : Measurable fun s => F (ω, s) := hF.comp (measurable_const.prodMk measurable_id)
    have h3 : Measurable (f n ω) := (hf n).comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ v, (a n * fun x => F (x.1, Y n x)) (ω, v) ∂Λ = ∫⁻ v, G n ω univ * F (ω, f n ω (v n)) ∂Λ := rfl
      _ = G n ω univ * ∫⁻ v, F (ω, f n ω (v n)) ∂Λ := lintegral_const_mul _ (h1.comp (measurable_pi_apply n))
      _ = G n ω univ * ∫⁻ v, F (ω, f n ω v) := by
          rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) n).lintegral_comp h1]
      _ = G n ω univ * ∫⁻ s, F (ω, s) ∂N n ω := by rw [← hfN n ω, lintegral_map h2 h3]
      _ = ∫⁻ s, F (ω, s) ∂G n ω := by rw [← smul_eq_mul, ← lintegral_smul_measure, hNG]
  have hj : ∀ n, Measurable fun x => (x.1, Y n x) := fun n => measurable_fst.prodMk (hYm n)
  obtain ⟨Ω', mΩ', P', hP', π, W, hπ, hW, hev⟩ := couple (P.prod Λ) (ν := ν) ham (fun n x => hG1 n x.1) hYm (fun n => by
    refine le_trans (le_of_eq ?_) (h n)
    rw [← key n, Measure.map_map measurable_snd (hj n)]; rfl)
    ((measurePreserving_fst (μ := P) (ν := Λ)).quasiMeasurePreserving.ae hlim)
  refine ⟨Ω', mΩ', P', hP', fun x => (π x).1, W, measurePreserving_fst.comp hπ, hW, ?_⟩
  have h4 : ∀ n, ∀ᵐ x ∂P.prod Λ, 0 < a n x → good n (x.1, Y n x) := fun n => by
    have h5 := hg n
    rw [← key n] at h5
    have h6 := (ae_withDensity_iff (ham n)).1 (ae_of_ae_map (hj n).aemeasurable h5)
    exact h6.mono fun x hx h0 => hx h0.ne'
  filter_upwards [hev, hπ.quasiMeasurePreserving.ae (ae_all_iff.2 h4)] with x h5 h6
  filter_upwards [h5] with n h7
  rw [h7.1]
  exact h6 n h7.2

end CriticalFK.P434
