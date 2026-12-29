import CriticalFK.P1155Free

/-! P1155: the conditional characters on one event on which a fixed set `F` stays hidden. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N37_4Fin (lapT)
open scoped ENNReal NNReal
namespace CriticalFK.P1155
open P201 (gv)

theorem charG_split (m v : ℝ) : charGaussian m v = charGaussian 0 v * cis m := by
  unfold charGaussian cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem gv_off {U F : Window} (hF : F ≤ U) (a : Test U) (ha : tsupport a ⊆ (F : Set ℂ)ᶜ) :
    gv (F : Set ℂ) a = 0 := by
  have h1 := P201.gv_congr F (φ := a) (ψ := (0 : ℝ) • a) fun z hz => by
    show a z = 0 * a z
    rw [image_eq_zero_of_notMem_tsupport fun h => ha h hz, mul_zero]
  rw [h1, P201.gv_smul]; ring

namespace Free
variable {Ω : Type} {𝒮 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : Window} {X : Test U → Ω → ℝ} (hX : Free P U X)
  (hU : Bornology.IsBounded (points U)) (h𝒮 : 𝒮 ≤ mΩ) {F : Window} (hF : F ≤ U) {E : Set Ω}
  (hE : MeasurableSet[𝒮] E)
  (hoff : ∀ a : Test U, tsupport a ⊆ (F : Set ℂ)ᶜ → ∃ Y : Ω → ℝ, Measurable[𝒮] Y ∧ ∀ ω ∈ E, Y ω = X a ω)
  (hin : ∀ u : Test U, tsupport u ⊆ (F : Set ℂ) → ∀ A, MeasurableSet[𝒮] A → A ⊆ E →
    ∫ ω in A, cis (X (lapT U u) ω) ∂P = charGaussian 0 (ener u) * P.real A)
include hX hU h𝒮 hin

/-- The hidden part has mean zero. -/
theorem mean_zero {u : Test U} (hu : tsupport u ⊆ (F : Set ℂ)) {A : Set Ω} (hA : MeasurableSet[𝒮] A)
    (hAE : A ⊆ E) : ∫ ω in A, X (lapT U u) ω ∂P = 0 := by
  have hv : 0 ≤ ener u := P201.gv_nonneg hU le_rfl _
  have mX := hX.meas (lapT U u)
  have e : (P.restrict A).map (X (lapT U u)) = P A • gaussianReal 0 (ener u).toNNReal := by
    have f1 : IsFiniteMeasure ((P.restrict A).map (X (lapT U u))) := inferInstance
    have f2 : IsFiniteMeasure (P A • gaussianReal 0 (ener u).toNNReal) :=
      Measure.smul_finite _ (measure_ne_top _ _)
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map mX.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), charFun_apply_real, integral_smul_measure,
      ← charFun_apply_real, charFun_gaussianReal]
    have h1 := hin (t • u) ((tsupport_smul_subset_right (fun _ : ℂ => t) (u : ℂ → ℝ)).trans hu) A hA hAE
    have h2 : ener (t • u) = t ^ 2 * ener u := by unfold ener; rw [map_smul, P201.gv_smul]
    rw [h2] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1.trans ?_)
    · show Complex.exp (t * X (lapT U u) ω * Complex.I) = cis (X (lapT U (t • u)) ω)
      rw [map_smul, hX.smul]; unfold cis; push_cast; ring_nf
    · rw [Complex.real_smul, mul_comm]
      unfold charGaussian
      rw [Real.coe_toNNReal _ hv]
      show ((P A).toReal : ℂ) * _ = _
      congr 1; push_cast; ring_nf
  have h3 : ∫ x, x ∂((P.restrict A).map (X (lapT U u))) = ∫ ω in A, X (lapT U u) ω ∂P :=
    integral_map mX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
  rw [← h3, e, integral_smul_measure, integral_id_gaussianReal, smul_zero]

include hE hoff
/-- On `E` the conditional mean is the part off `F`. -/
theorem mean_off {u a : Test U} (hu : tsupport u ⊆ (F : Set ℂ)) (ha : tsupport a ⊆ (F : Set ℂ)ᶜ) :
    ∀ᵐ ω ∂P, ω ∈ E → P[X (lapT U u + a) | 𝒮] ω = X a ω := by
  obtain ⟨Y, hY, hYa⟩ := hoff a ha
  have iS := (hX.int_abs hU (lapT U u + a)).1
  have ia := (hX.int_abs hU a).1
  have iu := (hX.int_abs hU (lapT U u)).1
  have e0 : E.indicator Y = E.indicator (X a) := by
    funext ω; by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, hYa ω hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  have hEm := h𝒮 _ hE
  have h1 : E.indicator Y =ᵐ[P] P[E.indicator (X (lapT U u + a)) | 𝒮] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒮 (iS.indicator hEm)
      (fun s _ _ => by rw [e0]; exact (ia.indicator hEm).integrableOn) (fun s hs _ => ?_)
      (hY.stronglyMeasurable.indicator hE).aestronglyMeasurable
    rw [e0, setIntegral_indicator hEm, setIntegral_indicator hEm]
    have h2 := mean_zero hX hU h𝒮 hin hu (hs.inter hE) inter_subset_right
    have h3 : ∫ ω in s ∩ E, X (lapT U u + a) ω ∂P =
        (∫ ω in s ∩ E, X (lapT U u) ω ∂P) + ∫ ω in s ∩ E, X a ω ∂P := by
      rw [← integral_add iu.integrableOn ia.integrableOn]
      exact integral_congr_ae (ae_of_all _ fun ω => hX.add _ _ ω)
    rw [h3, h2, zero_add]
  filter_upwards [h1, condExp_indicator iS hE] with ω h2 h3 hω
  rw [h3, indicator_of_mem hω, indicator_of_mem hω, hYa ω hω] at h2
  exact h2.symm

/-- The characters factor. -/
theorem char_off {u a : Test U} (hu : tsupport u ⊆ (F : Set ℂ)) (ha : tsupport a ⊆ (F : Set ℂ)ᶜ)
    {A : Set Ω} (hA : MeasurableSet[𝒮] A) (hAE : A ⊆ E) :
    ∫ ω in A, cis (X (lapT U u + a) ω) ∂P = charGaussian 0 (ener u) * ∫ ω in A, cis (X a ω) ∂P := by
  obtain ⟨Y, hY, hYa⟩ := hoff a ha
  set e := charGaussian 0 (ener u) with he
  have hAm := h𝒮 _ hA
  have mL := hX.meas (lapT U u)
  have iZ : Integrable (A.indicator fun ω => cis (X (lapT U u) ω) - e) P :=
    ((cis_int mL).sub (integrable_const e)).indicator hAm
  have h1 := pull h𝒮 iZ (fun B hB => by
    rw [setIntegral_indicator hAm, integral_sub (cis_int mL).integrableOn (integrable_const e).integrableOn,
      hin u hu _ (hB.inter hA) (inter_subset_right.trans hAE), setIntegral_const, Complex.real_smul,
      mul_comm, sub_self]) (Y := fun ω => cis (Y ω)) (cis_meas.comp hY).stronglyMeasurable
    fun ω => (cis_norm _).le
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub (cis_int (hX.meas _)).integrableOn
    ((cis_int (hX.meas a)).const_mul e).integrableOn, ← integral_indicator hAm, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ A
  · show A.indicator _ ω = cis (Y ω) * A.indicator _ ω
    rw [indicator_of_mem hω, indicator_of_mem hω, hX.cis_add_test, hYa ω (hAE hω)]; ring
  · show A.indicator _ ω = cis (Y ω) * A.indicator _ ω
    rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]

include hF
/-- **Conditional characters on `E`, for every test.** -/
theorem chars (N : Finset ℂ) (hN : ∀ z ∈ closure (F : Set ℂ), z ∉ N → Good F z) (φ : Test U)
    {A : Set Ω} (hA : MeasurableSet[𝒮] A) (hAE : A ⊆ E) :
    ∫ ω in A, cis (X φ ω) ∂P = ∫ ω in A, charGaussian (P[X φ | 𝒮] ω) (gv (F : Set ℂ) φ) ∂P := by
  have hd : ∀ n : ℕ, ∃ u a : Test U, tsupport u ⊆ (F : Set ℂ) ∧ tsupport a ⊆ (F : Set ℂ)ᶜ ∧
      gv (points U) (φ - (lapT U u + a)) ≤ 1 / ((n : ℝ) + 1) := fun n =>
    dense hU hF N hN φ (by positivity)
  choose u a hu ha hg using hd
  let ψ : ℕ → Test U := fun n => lapT U (u n) + a n
  have hg0 : ∀ n, 0 ≤ gv (points U) (φ - ψ n) := fun n => P201.gv_nonneg hU le_rfl _
  have hlim : Tendsto (fun n => gv (points U) (φ - ψ n)) atTop (𝓝 0) :=
    squeeze_zero hg0 hg tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun n => Real.sqrt (gv (points U) (φ - ψ n))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hlim
    rwa [Real.sqrt_zero] at h1
  have l1 : Tendsto (fun n => ∫ ω in A, cis (X (ψ n) ω) ∂P) atTop (𝓝 (∫ ω in A, cis (X φ ω) ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs
    rw [norm_sub_rev]; exact hX.char_close hU φ (ψ n) A
  have mc : ∀ φ : Test U, Measurable (P[X φ | 𝒮]) := fun φ =>
    (stronglyMeasurable_condExp.mono h𝒮).measurable
  have l2 : Tendsto (fun n => ∫ ω in A, cis (P[X (ψ n) | 𝒮] ω) ∂P) atTop
      (𝓝 (∫ ω in A, cis (P[X φ | 𝒮] ω) ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs
    rw [norm_sub_rev, ← integral_sub (cis_int (mc _)).integrableOn (cis_int (mc _)).integrableOn]
    obtain ⟨i1, h1⟩ := hX.int_abs hU (φ - ψ n)
    have i2 : Integrable (P[X (φ - ψ n) | 𝒮]) P := integrable_condExp
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_
      ((integral_abs_condExp_le (m := 𝒮) (X (φ - ψ n))).trans h1))
    refine le_trans ?_ (setIntegral_le_integral (s := A) i2.abs (ae_of_all _ fun _ => abs_nonneg _))
    refine integral_mono_ae ((cis_int (mc _)).sub (cis_int (mc _))).norm.integrableOn
      i2.abs.integrableOn (ae_restrict_of_ae ?_)
    have h2 : P[X (φ - ψ n) | 𝒮] =ᵐ[P] P[X φ | 𝒮] - P[X (ψ n) | 𝒮] := by
      have : X (φ - ψ n) = X φ - X (ψ n) := funext fun ω => hX.sub _ _ ω
      rw [this]; exact condExp_sub (hX.int_abs hU φ).1 (hX.int_abs hU (ψ n)).1 𝒮
    filter_upwards [h2] with ω h3
    show ‖cis _ - cis _‖ ≤ |P[X (φ - ψ n) | 𝒮] ω|
    rw [h3]; exact cis_lip _ _
  have hen : ∀ n, gv (F : Set ℂ) (ψ n) = ener (u n) := fun n => by
    have h1 := gv_lap hU hF (a n) (u n) (hu n)
    have h2 : ∫ z, u n z * a n z = 0 := by
      refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
      show u n z * a n z = 0
      by_cases hz : z ∈ tsupport (u n)
      · rw [image_eq_zero_of_notMem_tsupport fun h => ha n h (hu n hz), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    show gv (F : Set ℂ) (lapT U (u n) + a n) = _
    rw [add_comm, h1, h2, gv_off hF _ (ha n)]; unfold ener; ring
  have l3 : Tendsto (fun n => ener (u n)) atTop (𝓝 (gv (F : Set ℂ) φ)) := by
    have h1 : Tendsto (fun n => gv (F : Set ℂ) (ψ n - φ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => P201.gv_nonneg hU hF _) (fun n => ?_) hlim
      rw [← P201.gv_neg, neg_sub]
      exact P201.gv_mono hU hF le_rfl _
    refine (P201.gv_tendsto hU hF φ h1).congr fun n => ?_
    rw [sub_add_cancel, hen]
  have l4 : Tendsto (fun n => charGaussian 0 (ener (u n))) atTop (𝓝 (charGaussian 0 (gv (F : Set ℂ) φ))) :=
    (P201.charG_cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds l3)
  have hAm := h𝒮 _ hA
  have he : ∀ n, ∫ ω in A, cis (X (ψ n) ω) ∂P =
      charGaussian 0 (ener (u n)) * ∫ ω in A, cis (P[X (ψ n) | 𝒮] ω) ∂P := fun n => by
    rw [char_off hX hU h𝒮 hE hoff hin (hu n) (ha n) hA hAE]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (mean_off hX hU h𝒮 hE hoff hin (hu n) (ha n)),
      ae_restrict_mem hAm] with ω h1 h2
    show _ = cis (P[X (lapT U (u n) + a n) | 𝒮] ω)
    rw [h1 (hAE h2)]
  have h5 := tendsto_nhds_unique l1 ((l4.mul l2).congr fun n => (he n).symm)
  rw [h5, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => (charG_split _ _).symm)

end Free
end CriticalFK.P1155
