import CriticalFK.P1302Fresh
import CriticalFK.P562Reindexed
import CriticalFK.P659ReadCode
import CriticalFK.P564FanBorel
import CriticalFK.P191Probability

/-! P1302: freshness of the private tapes under the finite Palm law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01 P562

theorem setTape_measurable : Measurable fun z : PalmSample × Seeds => setTape z.1 z.2 := by
  have hn : ∀ k, Nonempty (FiniteSample k × ST1.Flag (ST4.size k)) := fun k => by
    obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (ST1.sampleMeasure (ST4.size k))
    exact ⟨((s,0),default)⟩
  let r (k : ℕ) (x : PalmSample) : FiniteSample k × ST1.Flag (ST4.size k) :=
    if h : x.1 = k then h ▸ x.2 else (hn k).some
  have hr : ∀ k, Measurable (r k) := by
    intro k
    apply P191.measurable_sigma_out
    intro i
    by_cases h : i = k
    · subst h
      simp only [r, dite_true]
      exact measurable_id
    · simp only [r, h, dite_false]
      exact measurable_const
  have h1 : Measurable fun x : PalmSample => x.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  have h := P564.measurable_varying (g := fun z : PalmSample × Seeds => z.1.1)
    (f := fun z k => (⟨k,(((r k z.1).1.1,z.2),(r k z.1).2)⟩ : PalmSample)) (fun k => by
      refine (P191.measurable_sigma_in k).comp ?_
      have := (hr k).comp (measurable_fst : Measurable (Prod.fst : PalmSample × Seeds → PalmSample))
      exact ((measurable_fst.comp (measurable_fst.comp this)).prodMk measurable_snd).prodMk
        (measurable_snd.comp this)) (h1.comp measurable_fst)
  convert h using 1
  funext z
  simp [r, setTape]

/-- Integrals over the finite Palm source, the tape last but one. -/
theorem lintegral_palm (G : PalmSample → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G x ∂palmSource = ∑' k, ∫⁻ t, ∫⁻ s, ∫⁻ u, G ⟨k,((s,u),t)⟩ ∂seedsLaw
      ∂(ST1.sampleMeasure (ST4.size k)) ∂Measure.count := by
  rw [palmSource, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => (⟨k,z⟩ : PalmSample) :=
    P191.measurable_sigma_in (E := fun k => FiniteSample k × ST1.Flag (ST4.size k)) k
  rw [lintegral_map hG hk]
  have : SFinite (finiteLaw k) := by unfold finiteLaw; infer_instance
  refine (lintegral_prod_symm _ (hG.comp hk).aemeasurable).trans ?_
  refine lintegral_congr fun t => ?_
  have hj : Measurable fun y : FiniteSample k => (y,t) := by fun_prop
  rw [finiteLaw]
  exact lintegral_prod _ ((hG.comp hk).comp hj).aemeasurable

/-- Resampling the seeds of the range of f changes nothing in the law, and the old seeds
become independent of the new sample. -/
theorem resample {A : Type} [Countable A] (f : A → SeedKey) (hf : Function.Injective f)
    (F : PalmSample × (A → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, ∫⁻ v, F (setTape x (mix f (palmTape x) v), fun a => palmTape x (f a)) ∂seedsLaw
        ∂palmSource =
      ∫⁻ x, ∫⁻ a, F (x,a) ∂(Measure.infinitePi fun _ : A => seedLaw) ∂palmSource := by
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : A => seedLaw) := inferInstance
  have hset : Measurable fun z : PalmSample × Seeds => setTape z.1 z.2 := setTape_measurable
  have hL : Measurable fun z : PalmSample × Seeds =>
      F (setTape z.1 (mix f (palmTape z.1) z.2), fun a => palmTape z.1 (f a)) := by
    have ht := palmTape_measurable.comp (measurable_fst : Measurable (Prod.fst : PalmSample × Seeds → PalmSample))
    exact hF.comp ((hset.comp (measurable_fst.prodMk
      ((mix_measurable f).comp (ht.prodMk measurable_snd)))).prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply (f a)).comp ht))
  rw [lintegral_palm _ hL.lintegral_prod_right', lintegral_palm _ hF.lintegral_prod_right']
  refine tsum_congr fun k => lintegral_congr fun t => lintegral_congr fun s => ?_
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => (⟨k,z⟩ : PalmSample) :=
    P191.measurable_sigma_in (E := fun k => FiniteSample k × ST1.Flag (ST4.size k)) k
  have hs : Measurable fun z : Seeds × (A → ℝ) =>
      F (⟨k,((s,z.1),t)⟩,z.2) := by
    refine hF.comp ((hk.comp ?_).prodMk measurable_snd)
    fun_prop
  have h := congrArg (fun μ => ∫⁻ z, F (⟨k,((s,z.1),t)⟩,z.2) ∂μ) (mix_law f hf)
  rw [lintegral_map hs ((mix_measurable f).prodMk (by fun_prop)),
    lintegral_prod _ hs.aemeasurable, lintegral_prod] at h
  · exact h
  · exact (hs.comp ((mix_measurable f).prodMk (by fun_prop))).aemeasurable

theorem palmWeight_tape (P : ℝ) (x : PalmSample) (u : Seeds) :
    palmWeight P (setTape x u) = palmWeight P x := rfl

/-- FRESHNESS. The reindexed tape is independent of the shadow of any event. -/
theorem fresh {A : Type} [Countable A] (f : A → SeedKey) (hf : Function.Injective f) (P : ℝ)
    (E : Set PalmSample) (S : Set (A → ℝ)) (hS : MeasurableSet S) :
    pairLaw P {x | x ∈ E ∧ (fun a => palmTape x (f a)) ∈ S} ≤
      pairLaw P {x | ∃ u : Seeds, setTape x u ∈ E ∧ ∀ s ∉ range f, u s = palmTape x s} *
        (Measure.infinitePi fun _ : A => seedLaw) S := by
  set W := {x : PalmSample | ∃ u : Seeds, setTape x u ∈ E ∧ ∀ s ∉ range f, u s = palmTape x s}
  set ν := Measure.infinitePi fun _ : A => seedLaw
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hw := P659.palmWeight_measurable P
  set μ := palmSource.withDensity (palmWeight P) with hμ
  suffices h : μ {x | x ∈ E ∧ (fun a => palmTape x (f a)) ∈ S} ≤ μ W * ν S by
    unfold pairLaw S15.weightedPrototype
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [mul_assoc]
    gcongr
  set H := toMeasurable μ W
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  let F : PalmSample × (A → ℝ) → ℝ≥0∞ := fun z =>
    palmWeight P z.1 * (H ×ˢ S).indicator 1 z
  have hF : Measurable F := (hw.comp measurable_fst).mul (measurable_one.indicator (hH.prod hS))
  have hr := resample f hf F hF
  have h2 : ∫⁻ x, ∫⁻ a, F (x,a) ∂ν ∂palmSource = μ W * ν S := by
    have : ∀ x, ∫⁻ a, F (x,a) ∂ν = H.indicator (palmWeight P) x * ν S := by
      intro x
      by_cases hx : x ∈ H
      · have he : (fun a => F (x,a)) = fun a => palmWeight P x * S.indicator 1 a := by
          funext a; simp [F, Set.indicator, hx]
        rw [he, lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS,
          indicator_of_mem hx]
      · simp [F, hx]
    simp_rw [this]
    rw [lintegral_mul_const _ (hw.indicator hH), lintegral_indicator hH, ← withDensity_apply _ hH,
      ← hμ, measure_toMeasurable]
  rw [← h2, ← hr]
  set D := {x : PalmSample | x ∈ E ∧ (fun a => palmTape x (f a)) ∈ S}
  have hle : ∀ x ∈ D, palmWeight P x ≤
      ∫⁻ v, F (setTape x (mix f (palmTape x) v), fun a => palmTape x (f a)) ∂seedsLaw := by
    intro x hx
    have he : ∀ v, F (setTape x (mix f (palmTape x) v), fun a => palmTape x (f a)) =
        palmWeight P x := by
      intro v
      have hm : setTape x (mix f (palmTape x) v) ∈ H := by
        refine subset_toMeasurable _ _ ⟨palmTape x, hx.1, fun s hs => ?_⟩
        change palmTape x s = mix f (palmTape x) v s
        simp [mix, hs]
      have : (setTape x (mix f (palmTape x) v), fun a => palmTape x (f a)) ∈ H ×ˢ S := ⟨hm, hx.2⟩
      simp only [F, indicator_of_mem this, palmWeight_tape, Pi.one_apply, mul_one]
    simp only [he, lintegral_const, measure_univ, mul_one, le_refl]
  have hG : Measurable fun x => ∫⁻ v, F (setTape x (mix f (palmTape x) v),
      fun a => palmTape x (f a)) ∂seedsLaw := by
    have ht := palmTape_measurable.comp (measurable_fst : Measurable (Prod.fst : PalmSample × Seeds → PalmSample))
    exact Measurable.lintegral_prod_right' (hF.comp ((setTape_measurable.comp (measurable_fst.prodMk
      ((mix_measurable f).comp (ht.prodMk measurable_snd)))).prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply (f a)).comp ht)))
  calc μ D ≤ μ {x | palmWeight P x ≤ ∫⁻ v, F (setTape x (mix f (palmTape x) v),
        fun a => palmTape x (f a)) ∂seedsLaw} := measure_mono hle
    _ = _ := withDensity_apply _ (measurableSet_le hw hG)
    _ ≤ _ := setLIntegral_mono hG fun x hx => hx
    _ ≤ _ := setLIntegral_le_lintegral _ _

end CriticalFK.P1302
