import CriticalFK.P1205Tests
import CriticalFK.P201Splice

/-! P1277: a Gaussian field in a fixed cell `V`. The part in the cell along the given cutoffs converges
almost surely, and it is independent of the remainder, also together with a record made in the cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open IGBlueprint.Lib.N27_1Fin (norm_cis_one)
open scoped Classical ENNReal
namespace CriticalFK.P1277
open S10 P201 P1205

variable {χ : ℕ → Window → PlaneTest} {U V W D : Window}

theorem isCut_cut (hχ : IsCut χ) (hV : Bornology.IsBounded (points V)) :
    P201.Cut V (fun j => (χ j V : ℂ → ℝ)) where
  smooth j := (χ j V).contDiff
  supp j := hχ.sub j V
  nonneg j z := (hχ.unit j V z).1
  le_one j z := (hχ.unit j V z).2
  event z hz := by
    filter_upwards [hχ.compact V hV {z} isCompact_singleton (singleton_subset_iff.2 hz)] with j hj
    exact hj z rfl

theorem cutT_near (h : P201.Cut V (fun j => (χ j V : ℂ → ℝ))) (φ : Test U) (j : ℕ) :
    cutT φ (χ j V) = near h φ j :=
  TestFunction.ext fun z => mul_comm (φ z) (χ j V z)

theorem moment (hU : Bornology.IsBounded (points U)) {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hW : W ≤ U) {m : ℂ → ℝ} (hκ : Chars κ m W) (ψ : Test U) :
    MemLp (fun T : Fld U => T ψ) 2 κ ∧
      ∫ T : Fld U, T ψ ^ 2 ∂κ = gv (W : Set ℂ) ψ + (∫ z, m z * ψ z) ^ 2 := by
  refine second_moment (meas_ev ψ) (gv_nonneg hU hW ψ) fun t => ?_
  have h1 := hκ (t • ψ)
  rw [gv_smul] at h1
  have e : ∫ z, m z * (t • ψ : Test U) z = t * ∫ z, m z * ψ z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by
      show m z * (t * ψ z) = _; ring)
  rw [e] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun T => by simp)

/-- A test which is small off a small set has a small first moment. -/
theorem first_moment (hU : Bornology.IsBounded (points U)) {κ : Measure (Fld U)}
    [IsProbabilityMeasure κ] (hW : W ≤ U) {m : ℂ → ℝ} {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) (hκ : Chars κ m W) {C : ℝ} (hC : 0 < C)
    (hP : ∀ φ : Test U, gv (W : Set ℂ) φ ≤ C * ∫ z in (W : Set ℂ), φ z ^ 2)
    {S : ℝ} (hS : 0 ≤ S) (δ : Test U) (hδ : ∀ z, |δ z| ≤ S) {E : Set ℂ}
    (h0 : ∀ z ∉ E, δ z = 0) {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 2) (hEv : volume E ≤ ENNReal.ofReal v)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ T : Fld U, ‖T δ‖ₑ ∂κ ≤
      ENNReal.ofReal (r + r⁻¹ * ((C * S ^ 2 + 2 * (B * S) ^ 2) * v)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨h1, h2⟩ := moment hU hW hκ δ
  have hEf : volume E < ∞ := hEv.trans_lt ENNReal.ofReal_lt_top
  have hEr : volume.real E ≤ v := ENNReal.toReal_le_of_le_ofReal hv hEv
  have hind (f : ℂ → ℝ) (hf : ∀ z ∉ E, f z = 0) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, |f z| ≤ M) :
      |∫ z, f z| ≤ M * v := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) hf]
    exact (norm_setIntegral_le_of_norm_le_const (f := f) (C := M) hEf fun z _ => hb z).trans
      (mul_le_mul_of_nonneg_left hEr hM)
  have h3 : ∫ z in (W : Set ℂ), δ z ^ 2 ≤ S ^ 2 * v := by
    refine (setIntegral_le_integral (sq_int δ.continuous δ.hasCompactSupport)
      (ae_of_all _ fun z => sq_nonneg _)).trans ((le_abs_self _).trans ?_)
    refine hind (fun z => δ z ^ 2) (fun z hz => by simp only [h0 z hz]; ring) (sq_nonneg _) fun z => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hδ z) 2
  have h4 : |∫ z, m z * δ z| ≤ B * S * v := by
    refine hind (fun z => m z * δ z) (fun z hz => by simp only [h0 z hz, mul_zero])
      (mul_nonneg hB0 hS) fun z => ?_
    rw [abs_mul]
    exact mul_le_mul (hB z) (hδ z) (abs_nonneg _) hB0
  have h5 : (∫ z, m z * δ z) ^ 2 ≤ 2 * (B * S) ^ 2 * v := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hv1 (mul_nonneg (sq_nonneg (B * S)) hv)]
  have h6 : ∫ T : Fld U, T δ ^ 2 ∂κ ≤ (C * S ^ 2 + 2 * (B * S) ^ 2) * v := by
    rw [h2]
    nlinarith [hP δ, mul_le_mul_of_nonneg_left h3 hC.le]
  have i1 : Integrable (fun T : Fld U => T δ) κ := h1.integrable (by norm_num)
  have i2 : Integrable (fun T : Fld U => T δ ^ 2) κ := h1.integrable_sq
  rw [← ofReal_integral_norm_eq_lintegral_enorm i1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : ∫ T : Fld U, ‖T δ‖ ∂κ ≤ ∫ T : Fld U, (r + r⁻¹ * T δ ^ 2) ∂κ := by
    refine integral_mono i1.norm ((integrable_const _).add (i2.const_mul _)) fun T => ?_
    show ‖T δ‖ ≤ r + r⁻¹ * T δ ^ 2
    rw [Real.norm_eq_abs, ← sq_abs (T δ)]
    have h8 : r + r⁻¹ * |T δ| ^ 2 - |T δ| = r⁻¹ * ((|T δ| - r / 2) ^ 2 + 3 / 4 * r ^ 2) := by
      field_simp; ring
    have h9 : 0 ≤ r⁻¹ * ((|T δ| - r / 2) ^ 2 + 3 / 4 * r ^ 2) := by positivity
    linarith
  refine h7.trans ?_
  rw [integral_add (integrable_const _) (i2.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hr.le))

/-- **The part in the cell converges almost surely along the given cutoffs.** -/
theorem ae_lim (hχ : IsCut χ) (hU : Bornology.IsBounded (points U)) {κ : Measure (Fld U)}
    [IsProbabilityMeasure κ] (hW : W ≤ U) (hV : V ≤ U) {m : ℂ → ℝ} {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) (hκ : Chars κ m W) (φ : Test U) :
    ∀ᵐ T ∂κ, Tendsto (fun k => T (cutT φ (χ k V))) atTop (𝓝 (inn χ V φ T)) := by
  have hVb : Bornology.IsBounded (points V) := hU.subset hV
  obtain ⟨C, hC, hP⟩ := gv_le_l2 hU
  obtain ⟨S, hS'⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hS : 0 ≤ S := (norm_nonneg _).trans (hS' 0)
  let δ (k : ℕ) : Test U := cutT φ (χ (k + 1) V) - cutT φ (χ k V)
  let E (k : ℕ) : Set ℂ := (points V ∩ {z | χ (k + 1) V z ≠ 1}) ∪ (points V ∩ {z | χ k V z ≠ 1})
  let Q : ℝ := C * S ^ 2 + 2 * (B * S) ^ 2
  have hoff (j : ℕ) {z : ℂ} (hz : z ∉ points V) : χ j V z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hχ.sub j V h)
  have hb (k : ℕ) : ∫⁻ T : Fld U, ‖T (δ k)‖ₑ ∂κ ≤
      ENNReal.ofReal ((1 / 2) ^ k + 2 * Q * (1 / 4) ^ k) := by
    have h1 : volume (E k) ≤ ENNReal.ofReal (2 * (1 / 8) ^ k) := by
      refine (measure_union_le _ _).trans ((add_le_add (hχ.volume _ V hVb) (hχ.volume _ V hVb)).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ((1 : ℝ) / 8) ^ (k + 1) ≤ (1 / 8) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      linarith
    have h2 : ((1 : ℝ) / 8) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (first_moment hU hW hB hκ hC (hP W hW) hS (δ k) (fun z => ?_) (E := E k) (fun z hz => ?_)
      (by positivity) (by linarith) h1 (r := (1 / 2) ^ k) (by positivity)).trans_eq ?_
    · show |φ z * χ (k + 1) V z - φ z * χ k V z| ≤ S
      rw [← mul_sub, abs_mul]
      have h3 : |χ (k + 1) V z - χ k V z| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hχ.unit (k + 1) V z, hχ.unit k V z, (hχ.unit (k + 1) V z).1,
          (hχ.unit k V z).1, (hχ.unit (k + 1) V z).2, (hχ.unit k V z).2]
      exact (mul_le_mul (hS' z) h3 (abs_nonneg _) hS).trans_eq (mul_one S)
    · show φ z * χ (k + 1) V z - φ z * χ k V z = 0
      by_cases hzV : z ∈ points V
      · have h3 : χ (k + 1) V z = 1 := by_contra fun h => hz (Or.inl ⟨hzV, h⟩)
        have h4 : χ k V z = 1 := by_contra fun h => hz (Or.inr ⟨hzV, h⟩)
        rw [h3, h4, sub_self]
      · rw [hoff _ hzV, hoff _ hzV, sub_self]
    · congr 1
      have h3 : (((1 : ℝ) / 2) ^ k)⁻¹ * (1 / 8) ^ k = (1 / 4) ^ k := by
        rw [← inv_pow, ← mul_pow]; norm_num
      rw [← h3]; ring
  have hQ : 0 ≤ Q := by positivity
  have hs : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k + 2 * Q * (1 / 4) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hfin : ∫⁻ T : Fld U, ∑' k, ‖T (δ k)‖ₑ ∂κ < ∞ := by
    rw [lintegral_tsum fun k => (meas_ev (δ k)).enorm.aemeasurable]
    refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun k => (meas_ev (δ k)).enorm) hfin.ne] with T hT
  have h1 : Summable fun k => ‖T (δ k)‖ := by
    have h2 := ENNReal.summable_toReal hT.ne
    simpa only [toReal_enorm] using h2
  have h3 : CauchySeq fun k => T (cutT φ (χ k V)) := by
    refine cauchySeq_of_summable_dist (h1.congr fun k => ?_)
    rw [dist_comm, Real.dist_eq, Real.norm_eq_abs, map_sub]
  exact h3.tendsto_limUnder

theorem measurable_inn_fix (φ : Test U) : Measurable fun T : Fld U => inn χ V φ T :=
  measurable_limUnder fun _ => meas_ev _

/-- **Independence of the remainder and of a record made in the cell.** -/
theorem cell_identity {S : Type} [MeasurableSpace S] (hχ : IsCut χ)
    (hU : Bornology.IsBounded (points U)) {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hW : W ≤ U) (hD : D ≤ U) (hV : V ≤ U) (hDV : Disjoint (D : Set ℂ) V)
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ V) {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) {ℓ : ℝ} (hℓ : ∀ z ∈ (V : Set ℂ), m z = ℓ) (hκ : Chars κ m W)
    {F : Fld V → S} (hF : Measurable F) {n : S → ℂ → ℝ} {N : S → Window} (hp : Presc V B n N)
    (hR : Reveals V ℓ F n N) {C : Set S} (hC : MeasurableSet C) (ψ φ : Test U) :
    ∫ T, cis (T ψ - inn χ V ψ T) *
        ((fun T => F (restrictField V T)) ⁻¹' C).indicator (fun T => cis (inn χ V φ T)) T ∂κ =
      ∫ T, cis (T ψ - inn χ V ψ T) *
        ((fun T => F (restrictField V T)) ⁻¹' C).indicator (fun T =>
          charGaussian (∫ z, (V : Set ℂ).indicator (fun z => n (F (restrictField V T)) z * φ z) z)
            (gv (N (F (restrictField V T)) : Set ℂ) φ)) T ∂κ := by
  have hVb : Bornology.IsBounded (points V) := hU.subset hV
  have h := isCut_cut hχ hVb
  have hr : Measurable (restrictField V : Fld U → Fld V) := res_meas hV
  let E := (fun T : Fld U => F (restrictField V T)) ⁻¹' C
  have hE : MeasurableSet E := (hF.comp hr) hC
  have hlaw := cell_law hU hW hD hV hDV hWe hℓ hκ
  let X : Fld U → ℝ := fun T => T ψ - inn χ V ψ T
  have hX : Measurable X := (meas_ev ψ).sub (measurable_inn_fix ψ)
  have hcX : Measurable fun T => cis (X T) := Lib.N27_1Fin.cis_cont.measurable.comp hX
  have hXl : ∀ᵐ T ∂κ, Tendsto (fun j => T (rem h ψ j)) atTop (𝓝 (X T)) := by
    filter_upwards [ae_lim hχ hU hW hV hB hκ ψ] with T hT
    refine (hT.const_sub (T ψ)).congr fun j => ?_
    rw [cutT_near h, ← map_sub]; rfl
  let Φ (j : ℕ) : Fld V → ℂ := (F ⁻¹' C).indicator fun g => cis (g (nearV h φ j))
  let G (j : ℕ) (s : S) : ℂ := charGaussian (∫ z, n s z * nearV h φ j z) (gv (N s : Set ℂ) (nearV h φ j))
  have hG (j : ℕ) : Measurable (G j) := hp.meas _
  have hG1 (j : ℕ) (s : S) : ‖G j s‖ ≤ 1 := hp.nrm hVb _ _
  let Φ' (j : ℕ) : Fld V → ℂ := (F ⁻¹' C).indicator fun g => G j (F g)
  have hΦ (j : ℕ) : Measurable (Φ j) := (Lib.N27_1Fin.cis_cont.measurable.comp (meas_ev _)).indicator (hF hC)
  have hΦ' (j : ℕ) : Measurable (Φ' j) := ((hG j).comp hF).indicator (hF hC)
  have ind1 {Y : Type} (A : Set Y) (f : Y → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (y : Y) :
      ‖A.indicator f y‖ ≤ 1 := (norm_indicator_le_norm_self f y).trans (hf y)
  have hb (j : ℕ) (g : Fld V) : ‖Φ j g‖ ≤ 1 := ind1 _ _ (fun _ => (norm_cis_one _).le) g
  have hb' (j : ℕ) (g : Fld V) : ‖Φ' j g‖ ≤ 1 := ind1 _ _ (fun _ => hG1 j _) g
  have hft := factor_test hU hW hD hV hDV hWe hm hB hκ ψ h hXl
  -- equality at every stage
  have key (j : ℕ) : ∫ T, cis (X T) * Φ j (restrictField V T) ∂κ =
      ∫ T, cis (X T) * Φ' j (restrictField V T) ∂κ := by
    rw [factor_all hX hr hft (hΦ j) (hb j), factor_all hX hr hft (hΦ' j) (hb' j)]
    congr 1
    rw [← integral_map hr.aemeasurable (f := Φ j) (hΦ j).aestronglyMeasurable,
      ← integral_map hr.aemeasurable (f := Φ' j) (hΦ' j).aestronglyMeasurable, hlaw,
      integral_indicator (hF hC), integral_indicator (hF hC)]
    exact hR C hC _
  have pull (f : Fld V → ℂ) (T : Fld U) :
      (F ⁻¹' C).indicator f (restrictField V T) = E.indicator (fun T => f (restrictField V T)) T := rfl
  have lim1 : Tendsto (fun j => ∫ T, cis (X T) * Φ j (restrictField V T) ∂κ) atTop
      (𝓝 (∫ T, cis (X T) * E.indicator (fun T => cis (inn χ V φ T)) T ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (hcX.mul ((hΦ j).comp hr)).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun T => ?_) ?_
    · rw [norm_mul, norm_cis_one, one_mul]; exact hb j _
    · filter_upwards [ae_lim hχ hU hW hV hB hκ φ] with T hT
      refine Tendsto.const_mul _ ?_
      simp only [Φ, pull]
      by_cases hTE : T ∈ E
      · simp only [indicator_of_mem hTE, res_near hV]
        refine ((Lib.N27_1Fin.cis_cont.tendsto _).comp hT).congr fun j => ?_
        rw [Function.comp_apply, cutT_near h]
      · simp only [indicator_of_notMem hTE]; exact tendsto_const_nhds
  have lim2 : Tendsto (fun j => ∫ T, cis (X T) * Φ' j (restrictField V T) ∂κ) atTop
      (𝓝 (∫ T, cis (X T) * E.indicator (fun T =>
          charGaussian (∫ z, (V : Set ℂ).indicator (fun z => n (F (restrictField V T)) z * φ z) z)
            (gv (N (F (restrictField V T)) : Set ℂ) φ)) T ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (hcX.mul ((hΦ' j).comp hr)).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun T => ?_) (ae_of_all _ fun T => ?_)
    · rw [norm_mul, norm_cis_one, one_mul]; exact hb' j _
    · refine Tendsto.const_mul _ ?_
      simp only [Φ', pull]
      by_cases hTE : T ∈ E
      · simp only [indicator_of_mem hTE]
        exact (charG_cont.tendsto _).comp ((near_lim h φ (hp.mz _) (hp.bd _)).prodMk_nhds
          (gv_near hU h φ hV (hp.le _)))
      · simp only [indicator_of_notMem hTE]; exact tendsto_const_nhds
  exact tendsto_nhds_unique lim1 (lim2.congr fun j => (key j).symm)

end CriticalFK.P1277
