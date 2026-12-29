import CriticalFK.P190Reservoir
import CriticalFK.S09StatementsExactVolume

/-! P190: transfer to a fixed number of edges. The only hypothesis is the
uniform local limit clause `ReservoirLocalLimit` of U5.18b. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P190
open CriticalFK.S09

theorem ConditionedErrorTransfer_of (hlim : CriticalFK.S09.ReservoirLocalLimit) :
    CriticalFK.S09.ConditionedErrorTransfer := by
  intro O _ ρ p N E hρ hp hN hE a b ha hab hwin hz
  obtain ⟨h1, h2, -⟩ := hlim a b ha hab
  let C : ℝ := 4 * Real.exp (-2) / a ^ 2 + 1
  have hC : Tendsto (fun n => ENNReal.ofReal C * ρ n (E n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hz (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hwin, h1 1 one_pos, eventually_gt_atTop 0] with n hw hn hn0
  have := hρ n
  have hH : Measurable (fun x : O × ℝ => (E n).indicator (fun _ => (1 : ℝ≥0∞)) x.1) :=
    (measurable_const.indicator (hE n)).comp measurable_fst
  have h := lintegral_exact (ρ n) (hp n) (hN n) hn0 hH
  have hl : ∀ x : O × (Σ k, S03.Disk k), (E n).indicator (fun _ => (1 : ℝ≥0∞)) x.1 =
      (Prod.fst ⁻¹' E n : Set (O × (Σ k, S03.Disk k))).indicator 1 x := fun _ => rfl
  simp only [hl] at h
  rw [lintegral_indicator_one (measurable_fst (hE n))] at h
  rw [h, ← setLIntegral_one, ← lintegral_indicator (hE n),
    ← lintegral_const_mul _ (measurable_const.indicator (hE n))]
  refine lintegral_mono_ae ?_
  filter_upwards [hw] with o ho
  refine mul_le_mul_left ?_ _
  rw [outsideDensity_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := (abs_lt.1 (hn (p n o) (N n o) ho.1 ho.2.1 ho.2.2)).2
  have h4 := (h2 (p n o / S03.B n) (1 - (N n o : ℝ) / (2 * n)) ho.1 ho.2.1).2
  simp only [C]
  linarith

theorem measurable_d : Measurable (fun x : ℝ × ℝ => S03.d x.1 x.2) := by
  unfold S03.d
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const

/-- A closed set which carries every measure of a weakly convergent sequence
carries the limit; tested by a continuous function vanishing exactly on it. -/
theorem ae_zero_of_weakly {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ → Measure X} {ν : Measure X} (h : FiniteWeakly μ ν)
    {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hz : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, g x = 0) : ∀ᵐ x ∂ν, g x = 0 := by
  have := h.2.1
  have ht := h.2.2 g hg ((Metric.isBounded_Icc (0 : ℝ) 1).subset (by
    rintro _ ⟨x, rfl⟩; exact ⟨hg0 x, hg1 x⟩))
  have h0 : ∫ x, g x ∂ν = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [hz] with n hn
    rw [integral_congr_ae hn, integral_zero]
  have hi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hg1 x)
  exact (integral_eq_zero_iff_of_nonneg hg0 hi).1 h0

theorem continuous_substitute {J : ℕ} (contains : Fin J → Bool) :
    Continuous (fun x : (Fin J → ℝ) × ℝ => substituteAncestorMass contains x.1 x.2) := by
  unfold substituteAncestorMass
  refine continuous_pi fun j => ?_
  split_ifs <;> fun_prop

theorem ExactVolumeKernelTransfer_of (hlim : CriticalFK.S09.ReservoirLocalLimit) :
    CriticalFK.S09.ExactVolumeKernelTransfer := by
  intro O E _ _ _ _ J ρ p N read a contains ν hρ hm ⟨ulo, uhi, hlo, hlohi, hwin⟩ hconv
  obtain ⟨hL, hB, hcont⟩ := hlim ulo uhi hlo hlohi
  have hν := hconv.2.1
  set X : ℕ → O → E × ℝ × ℝ × (Fin J → ℝ) := fun n o =>
    (read n o, (p n o : ℝ) / S03.B n, (N n o : ℝ) / (2 * n), a n o) with hX
  have hcast : Measurable (fun k : ℕ => (k : ℝ)) := measurable_from_nat
  have hXm : ∀ n, Measurable (X n) := fun n =>
    (hm n).2.2.1.prodMk (((hcast.comp (hm n).1).div_const _).prodMk
      (((hcast.comp (hm n).2.1).div_const _).prodMk (hm n).2.2.2))
  let Ψ : E × ℝ × ℝ × (Fin J → ℝ) → E × (Fin J → ℝ) := fun x =>
    (x.1, substituteAncestorMass contains x.2.2.2 x.2.2.1)
  have hΨ : Continuous Ψ := continuous_fst.prodMk
    ((continuous_substitute contains).comp (by fun_prop :
      Continuous fun x : E × ℝ × ℝ × (Fin J → ℝ) => (x.2.2.2, x.2.2.1)))
  -- the density, extended continuously from the window
  let D : E × ℝ × ℝ × (Fin J → ℝ) → ℝ := fun x =>
    S03.d (max ulo (min x.2.1 uhi)) (1 - max x.2.2.1 0)
  have hcl : ∀ u : ℝ, max ulo (min u uhi) ∈ Icc ulo uhi := fun u =>
    ⟨le_max_left _ _, max_le hlohi.le (min_le_right _ _)⟩
  have hD : Continuous D := by
    have : Continuous (fun x : E × ℝ × ℝ × (Fin J → ℝ) =>
        (max ulo (min x.2.1 uhi), max x.2.2.1 0)) := by fun_prop
    exact hcont.comp_continuous this fun x => ⟨hcl _, show (0 : ℝ) ≤ max x.2.2.1 0 from le_max_right _ _⟩
  let K : ℝ := 4 * Real.exp (-2) / ulo ^ 2
  have hD0 : ∀ x, 0 ≤ D x := fun x => (hB _ _ (hcl _).1 (hcl _).2).1
  have hDK : ∀ x, D x ≤ K := fun x => (hB _ _ (hcl _).1 (hcl _).2).2
  have hK : 0 ≤ K := by positivity
  have hDeq : ∀ x : E × ℝ × ℝ × (Fin J → ℝ), x.2.1 ∈ Icc ulo uhi → 0 ≤ x.2.2.1 →
      D x = S03.d x.2.1 (1 - x.2.2.1) := fun x h1 h2 => by
    simp only [D]
    rw [min_eq_left h1.2, max_eq_right h1.1, max_eq_left h2]
  -- the limit law lives on the window
  have hsupp : ∀ᵐ x ∂ν, x.2.1 ∈ Icc ulo uhi ∧ 0 ≤ x.2.2.1 := by
    let g : E × ℝ × ℝ × (Fin J → ℝ) → ℝ := fun x =>
      min 1 (max (ulo - x.2.1) 0 + max (x.2.1 - uhi) 0 + max (-x.2.2.1) 0)
    have hge : ∀ x : E × ℝ × ℝ × (Fin J → ℝ), g x = 0 ↔
        x.2.1 ∈ Icc ulo uhi ∧ 0 ≤ x.2.2.1 := by
      intro x
      have h1 := le_max_right (ulo - x.2.1) 0
      have h2 := le_max_right (x.2.1 - uhi) 0
      have h3 := le_max_right (-x.2.2.1) 0
      have h4 := le_max_left (ulo - x.2.1) 0
      have h5 := le_max_left (x.2.1 - uhi) 0
      have h6 := le_max_left (-x.2.2.1) 0
      constructor
      · intro h
        simp only [g] at h
        rcases min_choice 1 (max (ulo - x.2.1) 0 + max (x.2.1 - uhi) 0 + max (-x.2.2.1) 0)
          with h' | h' <;> rw [h'] at h
        · norm_num at h
        · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h7, h8⟩, h9⟩
        simp only [g]
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        norm_num
    have hgc : Continuous g := by fun_prop
    refine (ae_zero_of_weakly hconv hgc (fun x => by positivity)
      (fun x => min_le_left _ _) ?_).mono fun x hx => (hge x).1 hx
    filter_upwards [hwin] with n hn
    rw [ae_map_iff (hXm n).aemeasurable (measurableSet_eq_fun hgc.measurable measurable_const)]
    filter_upwards [hn] with o ho
    exact (hge _).2 ⟨⟨ho.1, ho.2.1⟩, by simp only [hX]; positivity⟩
  have hdm : Measurable (fun x : E × ℝ × ℝ × (Fin J → ℝ) => S03.d x.2.1 (1 - x.2.2.1)) :=
    measurable_d.comp (by fun_prop :
      Measurable fun x : E × ℝ × ℝ × (Fin J → ℝ) => (x.2.1, 1 - x.2.2.1))
  have hdens : (fun x : E × ℝ × ℝ × (Fin J → ℝ) =>
      ENNReal.ofReal (S03.d x.2.1 (1 - x.2.2.1))) =ᵐ[ν] fun x => ENNReal.ofReal (D x) :=
    hsupp.mono fun x hx => by simp only [hDeq x hx.1 hx.2]
  rw [withDensity_congr_ae hdens]
  have hfinlim : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (D x)) := by
    refine isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hDK x)) ?_))
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ⟨fun n => ?_, inferInstance, fun F hF hFb => ?_⟩
  · have := hρ n
    have := intensity_finite (ρ n) (hm n).1 (N n) n
    infer_instance
  obtain ⟨M, hM⟩ := hFb.exists_norm_le
  have hM' : ∀ x, ‖F x‖ ≤ M := fun x => hM _ (mem_range_self x)
  -- the unconditioned test
  let G : E × ℝ × ℝ × (Fin J → ℝ) → ℝ := fun x => D x * F (Ψ x)
  have hG : Continuous G := hD.mul (hF.comp hΨ)
  have hGb : ∀ x, ‖G x‖ ≤ K * M := fun x => by
    rw [norm_mul, Real.norm_of_nonneg (hD0 x)]
    exact mul_le_mul (hDK x) (hM' _) (norm_nonneg _) hK
  have hGlim := hconv.2.2 G hG (isBounded_iff_forall_norm_le.2
    ⟨K * M, by rintro _ ⟨x, rfl⟩; exact hGb x⟩)
  have hright : ∫ y, F y ∂(ν.withDensity fun x => ENNReal.ofReal (D x)).map Ψ =
      ∫ x, G x ∂ν := by
    rw [integral_map hΨ.measurable.aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hD.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hD0 x), smul_eq_mul, G]
  change Tendsto _ _ (𝓝 (∫ y, F y ∂(ν.withDensity fun x => ENNReal.ofReal (D x)).map Ψ))
  rw [hright]
  -- total masses converge, hence the uniform error is negligible
  have hmass : Tendsto (fun n => (ρ n).real univ) atTop (𝓝 (ν.real univ)) := by
    have h0 := hconv.2.2 (fun _ => 1) continuous_const
      ((Bornology.isBounded_singleton (x := (1 : ℝ))).subset (by rintro _ ⟨_, rfl⟩; rfl))
    simp only [integral_const, smul_eq_mul, mul_one] at h0
    refine h0.congr fun n => ?_
    exact (map_measureReal_apply (hXm n) .univ).trans (by rw [preimage_univ])
  have hdiff : Tendsto (fun n => ∫ y, F y ∂(exactVolumeIntensity
      (outsideFillings (ρ n) (p n)) (outsideTotal (N n)) n).map (fun x =>
        (read n x.1, fun j => a n x.1 j + if contains j then
          (S03.diskVolume x.2.2 : ℝ) / (2 * n) else 0)) -
      ∫ x, G x ∂(ρ n).map (X n)) atTop (𝓝 0) := by
    have hM0 : 0 ≤ |M| := abs_nonneg M
    have hR : 0 ≤ ν.real univ := measureReal_nonneg
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / ((|M| + 1) * (ν.real univ + 1) * 2)
    have hδ : 0 < δ := by positivity
    filter_upwards [hwin, hL δ hδ, eventually_gt_atTop 0,
      hmass.eventually_lt_const (lt_add_one _)] with n hw hn hn0 hms
    have := hρ n
    let T : O × ℝ → E × (Fin J → ℝ) := fun x =>
      (read n x.1, fun j => a n x.1 j + if contains j then x.2 else 0)
    have hT : Measurable T := by
      refine ((hm n).2.2.1.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j => ?_)
      refine ((measurable_pi_apply j).comp ((hm n).2.2.2.comp measurable_fst)).add ?_
      split_ifs
      · exact measurable_snd
      · exact measurable_const
    have hTe : ∀ o, T (o, 1 - (N n o : ℝ) / (2 * n)) = Ψ (X n o) := fun o => rfl
    have hdenm := measurable_outsideDensity (hm n).1 (hm n).2.1 n
    have hleft : ∫ y, F y ∂(exactVolumeIntensity
        (outsideFillings (ρ n) (p n)) (outsideTotal (N n)) n).map (fun x =>
          T (x.1, (S03.diskVolume x.2.2 : ℝ) / (2 * n))) =
        ∫ o, ((n : ℝ) * S03.volumeMass (p n o) (2 * (n : ℤ) - N n o)) *
          F (Ψ (X n o)) ∂ρ n := by
      rw [map_exact (ρ n) (hm n).1 (hm n).2.1 hn0 hT]
      simp only [hTe]
      have hΨX : Measurable (fun o => Ψ (X n o)) := hΨ.measurable.comp (hXm n)
      rw [integral_map hΨX.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdenm
          (ae_of_all _ fun o => by rw [outsideDensity_eq]; exact ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun o => ?_)
      simp only [outsideDensity_eq, smul_eq_mul]
      have h0 : 0 ≤ (n : ℝ) * S03.volumeMass (p n o) (2 * (n : ℤ) - N n o) :=
        mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
      rw [ENNReal.toReal_ofReal h0]
    have hae : ∀ᵐ o ∂ρ n, ‖((n : ℝ) * S03.volumeMass (p n o) (2 * (n : ℤ) - N n o)) *
        F (Ψ (X n o)) - G (X n o)‖ ≤ δ * (|M| + 1) := by
      filter_upwards [hw] with o ho
      have h1 := hn (p n o) (N n o) ho.1 ho.2.1 ho.2.2
      have h2 : D (X n o) = S03.d (p n o / S03.B n) (1 - (N n o : ℝ) / (2 * n)) :=
        hDeq (X n o) ⟨ho.1, ho.2.1⟩ (by simp only [hX]; positivity)
      simp only [G]
      rw [← sub_mul, norm_mul, h2, Real.norm_eq_abs]
      exact mul_le_mul h1.le ((hM' _).trans (by linarith [le_abs_self M]))
        (norm_nonneg _) hδ.le
    have hGi : Integrable (fun o => G (X n o)) (ρ n) :=
      Integrable.of_bound (hG.measurable.comp (hXm n)).aestronglyMeasurable (K * M)
        (ae_of_all _ fun o => hGb _)
    have hmm : Measurable (fun o => ((n : ℝ) *
        S03.volumeMass (p n o) (2 * (n : ℤ) - N n o)) * F (Ψ (X n o))) := by
      refine Measurable.mul ?_ (hF.measurable.comp (hΨ.measurable.comp (hXm n)))
      have : Measurable (fun x : ℕ × ℕ => (n : ℝ) *
        S03.volumeMass x.1 (2 * (n : ℤ) - x.2)) := .of_discrete
      exact this.comp ((hm n).1.prodMk (hm n).2.1)
    have hdi : Integrable (fun o => ((n : ℝ) *
        S03.volumeMass (p n o) (2 * (n : ℤ) - N n o)) * F (Ψ (X n o)) - G (X n o)) (ρ n) :=
      Integrable.of_bound
        (hmm.sub (hG.measurable.comp (hXm n))).aestronglyMeasurable _ hae
    have hfi : Integrable (fun o => ((n : ℝ) *
        S03.volumeMass (p n o) (2 * (n : ℤ) - N n o)) * F (Ψ (X n o))) (ρ n) := by
      refine (hdi.add hGi).congr (ae_of_all _ fun o => ?_)
      exact sub_add_cancel _ _
    rw [dist_zero_right]
    change ‖∫ y, F y ∂(exactVolumeIntensity
        (outsideFillings (ρ n) (p n)) (outsideTotal (N n)) n).map (fun x =>
          T (x.1, (S03.diskVolume x.2.2 : ℝ) / (2 * n))) - _‖ < ε
    rw [hleft, integral_map (hXm n).aemeasurable hG.aestronglyMeasurable,
      ← integral_sub hfi hGi]
    refine (norm_integral_le_of_norm_le_const hae).trans_lt ?_
    calc δ * (|M| + 1) * (ρ n).real univ
        ≤ δ * (|M| + 1) * (ν.real univ + 1) := by gcongr
      _ = ε / 2 := by simp only [δ]; field_simp
      _ < ε := by linarith
  have hsum := hdiff.add hGlim
  rw [zero_add] at hsum
  exact hsum.congr fun n => sub_add_cancel _ _

end CriticalFK.P190
