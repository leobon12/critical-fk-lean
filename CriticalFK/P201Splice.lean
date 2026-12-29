import CriticalFK.P201Limit

/-! P201: the splice lemma. A Gaussian field with Green function `G_W` is the sum of its part in a
cell `V` and an independent remainder; a record made from the part in `V` alone splits the variance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one map_eq_gff)
open scoped ENNReal NNReal

namespace CriticalFK.P201

variable {U V W D : Window} {χ : ℕ → ℂ → ℝ}

/-- The characters of a Gaussian field with mean `m` and Green function of `W`. -/
def Chars (κ : Measure (Fld U)) (m : ℂ → ℝ) (W : Window) : Prop :=
  ∀ φ : Test U, ∫ T, cis (T φ) ∂κ = charGaussian (∫ z, m z * φ z) (gv (W : Set ℂ) φ)

/-- A record made from a field on `V` reveals the open set `N s` and the mean `n s`. -/
def Reveals {S : Type} [MeasurableSpace S] (V : Window) (ℓ : ℝ) (F : Fld V → S)
    (n : S → ℂ → ℝ) (N : S → Window) : Prop :=
  ∀ C : Set S, MeasurableSet C → ∀ ψ : Test V,
    ∫ T in F ⁻¹' C, cis (T ψ) ∂gffLaw V (fun _ => ℓ) =
      ∫ T in F ⁻¹' C, charGaussian (∫ z, n (F T) z * ψ z) (gv (N (F T) : Set ℂ) ψ)
        ∂gffLaw V (fun _ => ℓ)

theorem meas_eq {S E : Type} [MeasurableSpace S] [MeasurableSpace E] {f g : S → E}
    (hf : Measurable f) (h : ∀ s, g s = f s) : Measurable g := by
  rwa [show g = f from funext h]

theorem coe_up (hV : V ≤ U) (ψ : Test V) : (asTest U ψ : ℂ → ℝ) = ψ :=
  Lib.N2_3.coe_asTest ψ (ψ.tsupport_subset.trans hV)

theorem res_ap (hV : V ≤ U) (T : Fld U) (ψ : Test V) :
    restrictField V T ψ = T (asTest U ψ) := Lib.N2_3R.restrictField_apply hV T ψ

theorem res_meas (hV : V ≤ U) : Measurable (restrictField V : Fld U → Fld V) :=
  Lib.N2_3R.measurable_restrictField hV

theorem res_near (hV : V ≤ U) (h : Cut V χ) (φ : Test U) (j : ℕ) (T : Fld U) :
    restrictField V T (nearV h φ j) = T (near h φ j) := by
  rw [res_ap hV]; congr 1
  exact DFunLike.coe_injective (coe_up hV _)

section
variable (hU : Bornology.IsBounded (points U)) {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
include hU

/-- The part in the cell is a Dirichlet field with the constant mean. -/
theorem cell_law (hW : W ≤ U) (hD : D ≤ U) (hV : V ≤ U) (hDV : Disjoint (D : Set ℂ) V)
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ V) {m : ℂ → ℝ} {ℓ : ℝ} (hℓ : ∀ z ∈ (V : Set ℂ), m z = ℓ)
    (hκ : Chars κ m W) : κ.map (restrictField V) = gffLaw V (fun _ => ℓ) := by
  have hVa : LQGMetric.ZBAdmissible V := InteractingSLE.GFF.zbAdmissible_mono hV (adm hU)
  have hm : LocallyIntegrableOn (fun _ : ℂ => ℓ) (points V) :=
    (locallyIntegrable_const ℓ).locallyIntegrableOn _
  refine map_eq_gff hVa hm (Lib.N26_1Fin.gff_of_char hVa hm (res_meas hV) fun ψ => ?_)
  simp only [res_ap hV]
  rw [hκ, hWe, gv_union hU hDV hD hV]
  have e0 : gv (D : Set ℂ) (asTest U ψ) = 0 := by
    have : gv (D : Set ℂ) (asTest U ψ) = gv (D : Set ℂ) ((0 : ℝ) • asTest U ψ) :=
      gv_congr D fun z hz => by
        have h1 : (asTest U ψ) z = 0 := by
          rw [coe_up hV]
          exact image_eq_zero_of_notMem_tsupport fun h => hDV.le_bot ⟨hz, ψ.tsupport_subset h⟩
        show _ = (0 : ℝ) * _
        rw [h1, zero_mul]
    rw [this, gv_smul]; ring
  rw [e0, zero_add]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show m z * _ = ℓ * _
    rw [coe_up hV]
    by_cases hz : z ∈ (V : Set ℂ)
    · rw [hℓ z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h), mul_zero, mul_zero]
  · unfold gv; rw [coe_up hV]; rfl

/-- The limit of the remainders is independent of the part in the cell. -/
theorem factor_test (hW : W ≤ U) (hD : D ≤ U) (hV : V ≤ U) (hDV : Disjoint (D : Set ℂ) V)
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ V) {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) (hκ : Chars κ m W) (φ : Test U) (h : Cut V χ) {X : Fld U → ℝ}
    (hXl : ∀ᵐ T ∂κ, Tendsto (fun j => T (rem h φ j)) atTop (𝓝 (X T))) (ψ : Test V) :
    ∫ T, cis (X T) * cis (restrictField V T ψ) ∂κ =
      charGaussian (∫ z, (V : Set ℂ)ᶜ.indicator (fun z => m z * φ z) z) (gv (D : Set ℂ) φ) *
        ∫ T, cis (restrictField V T ψ) ∂κ := by
  set ψ' : Test U := asTest U ψ with hψ'
  have hψ0 : ∀ z ∉ (V : Set ℂ), ψ' z = 0 := fun z hz => by
    rw [hψ', coe_up hV]
    exact image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)
  have h1 : Tendsto (fun j => ∫ T, cis (T (rem h φ j + ψ')) ∂κ) atTop
      (𝓝 (∫ T, cis (X T) * cis (restrictField V T ψ) ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (cis_cont.measurable.comp (meas_ev _)).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun T => (norm_cis_one _).le) ?_
    filter_upwards [hXl] with T hT
    have := ((cis_cont.tendsto _).comp hT).mul_const (cis (T ψ'))
    rw [res_ap hV]
    refine this.congr fun j => ?_
    rw [map_add, cis_add]; rfl
  have e2 : ∀ j, ∫ T, cis (T (rem h φ j + ψ')) ∂κ =
      charGaussian ((∫ z, m z * rem h φ j z) + ∫ z, m z * ψ' z)
        (gv (D : Set ℂ) φ + gv (V : Set ℂ) (rem h φ j + ψ')) := by
    intro j
    rw [hκ, hWe, gv_union hU hDV hD hV]
    congr 1
    · rw [← integral_add (mul_int hm hB _) (mul_int hm hB _)]
      exact integral_congr_ae (ae_of_all _ fun z => by
        show m z * (rem h φ j z + ψ' z) = _; ring)
    · congr 1
      refine gv_congr D fun z hz => ?_
      have hz' : z ∉ (V : Set ℂ) := fun h => hDV.le_bot ⟨hz, h⟩
      show rem h φ j z + ψ' z = _
      rw [rem_off h φ j hz', hψ0 z hz', add_zero]
  have h3 : Tendsto (fun j => ∫ T, cis (T (rem h φ j + ψ')) ∂κ) atTop
      (𝓝 (charGaussian ((∫ z, (V : Set ℂ)ᶜ.indicator (fun z => m z * φ z) z) + ∫ z, m z * ψ' z)
        (gv (D : Set ℂ) φ + gv (V : Set ℂ) ψ'))) := by
    simp_rw [e2]
    exact (charG_cont.tendsto _).comp (((rem_lim h φ hm hB).add_const _).prodMk_nhds
      ((gv_tendsto hU hV ψ' (gv_rem hU h φ hV le_rfl)).const_add _))
  rw [tendsto_nhds_unique h1 h3, charG_add]
  congr 1
  simp_rw [res_ap hV]
  rw [hκ, hWe, gv_union hU hDV hD hV]
  congr 1
  have : gv (D : Set ℂ) ψ' = gv (D : Set ℂ) ((0 : ℝ) • ψ') := gv_congr D fun z hz => by
    show _ = (0 : ℝ) * _
    rw [hψ0 z fun h => hDV.le_bot ⟨hz, h⟩, zero_mul]
  rw [show gv (D : Set ℂ) (asTest U ψ) = 0 by rw [← hψ', this, gv_smul]; ring, zero_add]

/-- **The splice lemma.** -/
theorem splice {S : Type} [MeasurableSpace S]
    (hW : W ≤ U) (hD : D ≤ U) (hV : V ≤ U) (hDV : Disjoint (D : Set ℂ) V)
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ V) {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) {ℓ : ℝ} (hℓ : ∀ z ∈ (V : Set ℂ), m z = ℓ) (hκ : Chars κ m W)
    {F : Fld V → S} (hF : Measurable F) {n : S → ℂ → ℝ} {N : S → Window}
    (hn : ∀ s, Measurable (n s)) (hnB : ∀ s z, |n s z| ≤ B) (hN : ∀ s, N s ≤ V)
    (hR : Reveals V ℓ F n N)
    (hmn : ∀ φ : Test U, Measurable fun s => ∫ z, (V : Set ℂ).indicator (fun z => n s z * φ z) z)
    (hmN : ∀ φ : Test U, Measurable fun s => gv (N s : Set ℂ) φ)
    (C : Set S) (hC : MeasurableSet C) (φ : Test U) :
    ∫ T in (fun T => F (restrictField V T)) ⁻¹' C, cis (T φ) ∂κ =
      ∫ T in (fun T => F (restrictField V T)) ⁻¹' C,
        charGaussian ((∫ z, (V : Set ℂ)ᶜ.indicator (fun z => m z * φ z) z) +
            ∫ z, (V : Set ℂ).indicator (fun z => n (F (restrictField V T)) z * φ z) z)
          (gv (D : Set ℂ) φ + gv (N (F (restrictField V T)) : Set ℂ) φ) ∂κ := by
  have hVW : V ≤ W := fun z hz => by
    show z ∈ (W : Set ℂ); rw [hWe]; exact Or.inr hz
  obtain ⟨χ, h, X, hX, hXl⟩ := exists_limit hU hW hVW hm hB hκ φ
  have hr : Measurable (restrictField V : Fld U → Fld V) := res_meas hV
  have hE : MeasurableSet ((fun T : Fld U => F (restrictField V T)) ⁻¹' C) := (hF.comp hr) hC
  have hlaw := cell_law hU hW hD hV hDV hWe hℓ hκ
  set ρ := charGaussian (∫ z, (V : Set ℂ)ᶜ.indicator (fun z => m z * φ z) z) (gv (D : Set ℂ) φ)
  set E := (fun T : Fld U => F (restrictField V T)) ⁻¹' C
  -- first form of the limit
  have h1 : Tendsto (fun j => ∫ T in E, cis (X T) * cis (T (near h φ j)) ∂κ) atTop
      (𝓝 (∫ T in E, cis (T φ) ∂κ)) := by
    have hd : Tendsto (fun j => ∫ T in E, (cis (X T) * cis (T (near h φ j)) - cis (T φ)) ∂κ) atTop
        (𝓝 (∫ T in E, (0 : ℂ) ∂κ)) := by
      have mm : ∀ j, Measurable fun T : Fld U => cis (X T) * cis (T (near h φ j)) - cis (T φ) :=
        fun j => ((cis_cont.measurable.comp hX).mul (cis_cont.measurable.comp (meas_ev _))).sub
          (cis_cont.measurable.comp (meas_ev _))
      refine tendsto_integral_of_dominated_convergence (fun _ => 2)
        (fun j => (mm j).aestronglyMeasurable) (integrable_const _)
        (fun j => ae_of_all _ fun T => ?_) (ae_restrict_of_ae ?_)
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_cis_one, norm_cis_one, norm_cis_one]; norm_num
      · filter_upwards [hXl] with T hT
        have e : ∀ j, cis (X T) * cis (T (near h φ j)) - cis (T φ) =
            (cis (X T) - cis (T (rem h φ j))) * cis (T (near h φ j)) := fun j => by
          conv_lhs => rw [← rem_add_near h φ j, map_add, cis_add]
          rw [rem_add_near h φ j]; ring
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun j => ‖cis (X T) - cis (T (rem h φ j))‖) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := cis (X T))).sub ((cis_cont.tendsto _).comp hT)
          rw [sub_self] at this
          simpa using this.norm
        refine h2.congr fun j => ?_
        rw [e, norm_mul, norm_cis_one, mul_one]
    have hi : ∀ ψ : Test U, Integrable (fun T : Fld U => cis (T ψ)) (κ.restrict E) := fun ψ =>
      Integrable.of_bound (cis_cont.measurable.comp (meas_ev _)).aestronglyMeasurable 1
        (ae_of_all _ fun _ => (norm_cis_one _).le)
    have hi' : ∀ j, Integrable (fun T : Fld U => cis (X T) * cis (T (near h φ j))) (κ.restrict E) :=
      fun j => Integrable.of_bound ((cis_cont.measurable.comp hX).mul
        (cis_cont.measurable.comp (meas_ev _))).aestronglyMeasurable 1
        (ae_of_all _ fun _ => by rw [norm_mul, norm_cis_one, norm_cis_one, one_mul])
    rw [integral_zero] at hd
    have := hd.add_const (∫ T in E, cis (T φ) ∂κ)
    rw [zero_add] at this
    refine this.congr fun j => ?_
    rw [integral_sub (hi' j) (hi φ)]; ring
  -- the integrals, computed
  have h2 : ∀ j, ∫ T in E, cis (X T) * cis (T (near h φ j)) ∂κ =
      ρ * ∫ T in E, charGaussian (∫ z, n (F (restrictField V T)) z * near h φ j z)
        (gv (N (F (restrictField V T)) : Set ℂ) (near h φ j)) ∂κ := by
    intro j
    set Φ : Fld V → ℂ := (F ⁻¹' C).indicator fun g => cis (g (nearV h φ j))
    have hΦ : Measurable Φ := (cis_cont.measurable.comp (meas_ev _)).indicator (hF hC)
    have hΦ1 : ∀ g, ‖Φ g‖ ≤ 1 := fun g => by
      by_cases hg : g ∈ F ⁻¹' C
      · simp only [Φ, indicator_of_mem hg]; exact (norm_cis_one _).le
      · simp only [Φ, indicator_of_notMem hg, norm_zero]; exact zero_le_one
    have h3 := factor_all hX hr (factor_test hU hW hD hV hDV hWe hm hB hκ φ h hXl) hΦ hΦ1
    have e3 : ∫ T in E, cis (X T) * cis (T (near h φ j)) ∂κ =
        ∫ T, cis (X T) * Φ (restrictField V T) ∂κ := by
      rw [← integral_indicator hE]
      refine integral_congr_ae (ae_of_all _ fun T => ?_)
      by_cases hT : T ∈ E
      · have hT' : restrictField V T ∈ F ⁻¹' C := hT
        simp only [Φ, indicator_of_mem hT, indicator_of_mem hT', res_near hV]
      · have hT' : restrictField V T ∉ F ⁻¹' C := hT
        simp only [Φ, indicator_of_notMem hT, indicator_of_notMem hT', mul_zero]
    have e4 : ∫ T, Φ (restrictField V T) ∂κ =
        ∫ T in F ⁻¹' C, cis (T (nearV h φ j)) ∂gffLaw V (fun _ => ℓ) := by
      rw [← hlaw, ← integral_indicator (hF hC),
        integral_map hr.aemeasurable (f := Φ) hΦ.aestronglyMeasurable]
    have mG : Measurable fun s : S => charGaussian (∫ z, n s z * near h φ j z)
        (gv (N s : Set ℂ) (near h φ j)) := by
      refine charG_cont.measurable.comp (Measurable.prodMk ?_ (hmN _))
      refine meas_eq (hmn (near h φ j)) fun s => ?_
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (V : Set ℂ)
      · simp only [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz, near_apply, cut_off h j hz]; ring
    rw [e3, h3, e4, hR C hC, ← hlaw,
      setIntegral_map (f := fun T : Fld V => charGaussian (∫ z, n (F T) z * nearV h φ j z)
        (gv (N (F T) : Set ℂ) (nearV h φ j))) (hF hC)
        (mG.comp hF).aestronglyMeasurable hr.aemeasurable]
    rfl
  -- second form of the limit
  have h4 : Tendsto (fun j => ∫ T in E, charGaussian (∫ z, n (F (restrictField V T)) z * near h φ j z)
        (gv (N (F (restrictField V T)) : Set ℂ) (near h φ j)) ∂κ) atTop
      (𝓝 (∫ T in E, charGaussian (∫ z, (V : Set ℂ).indicator
          (fun z => n (F (restrictField V T)) z * φ z) z)
        (gv (N (F (restrictField V T)) : Set ℂ) φ) ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => ?_) (integrable_const _)
      (fun j => ae_of_all _ fun T => norm_charG (gv_nonneg hU ((hN _).trans hV) _))
      (ae_of_all _ fun T => (charG_cont.tendsto _).comp
        ((near_lim h φ (hn _) (hnB _)).prodMk_nhds (gv_near hU h φ hV (hN _))))
    have mG : Measurable fun s : S => charGaussian (∫ z, n s z * near h φ j z)
        (gv (N s : Set ℂ) (near h φ j)) := by
      refine charG_cont.measurable.comp (Measurable.prodMk ?_ (hmN _))
      refine meas_eq (hmn (near h φ j)) fun s => ?_
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (V : Set ℂ)
      · simp only [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz, near_apply, cut_off h j hz]; ring
    exact (mG.comp (hF.comp hr)).aestronglyMeasurable
  have h5 := (h4.const_mul ρ).congr fun j => (h2 j).symm
  rw [tendsto_nhds_unique h1 h5, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun T => (charG_add _ _ _ _).symm)

end
end CriticalFK.P201
