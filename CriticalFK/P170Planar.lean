import CriticalFK.P170TimeChange

/-! P170: conformal invariance of planar Brownian motion (up to the exit time). -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P170

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℂ} {z : ℂ} {V D : Set ℂ} {φ Φ : ℂ → ℂ} {ρ : ℂ → ℝ} {c C : ℝ}

/-- The image process, continued by the increments of the original motion. -/
def imageY (Φ : ℂ → ℂ) (V : Set ℂ) (B : ℝ≥0 → Ω → ℂ) (z : ℂ) (T t : ℝ≥0) (ω : Ω) : ℂ :=
  Φ (B (min t (exitCut V B T ω)) ω) - Φ z + (B t ω - B (min t (exitCut V B T ω)) ω)

/-- Its clock. -/
def imageC (ρ : ℂ → ℝ) (V : Set ℂ) (B : ℝ≥0 → Ω → ℂ) (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) : ℝ :=
  areaClock ρ B (min t (exitCut V B T ω)) ω + (t - (min t (exitCut V B T ω) : ℝ≥0))

theorem along_add (e v w : ℂ) : along e (v + w) = along e v + along e w := by
  simp [along, mul_add]

theorem areaClock_mono (hB : IsPlanarBrownian 𝓕 B P) (hρ : Continuous ρ) (hρc : ∀ w, c ≤ ρ w) (ω : Ω)
    {s t : ℝ≥0} (hst : s ≤ t) : c * (t - s) ≤ areaClock ρ B t ω - areaClock ρ B s ω := by
  have hc : Continuous fun r : ℝ => ρ (B r.toNNReal ω) :=
    hρ.comp ((hB.continuous ω).comp continuous_real_toNNReal)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)
  have h2 : ∫ _ in (s : ℝ)..t, c ≤ ∫ r in (s : ℝ)..t, ρ (B r.toNNReal ω) :=
    intervalIntegral.integral_mono_on (NNReal.coe_le_coe.2 hst) (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun r _ => hρc _
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  simp only [areaClock]; linarith

theorem imageC_facts (hB : IsPlanarBrownian 𝓕 B P) (hρ : Continuous ρ) (hc : 0 < c) (hρc : ∀ w, c ≤ ρ w)
    (T : ℝ≥0) (ω : Ω) : Continuous (imageC ρ V B T ω) ∧ StrictMono (imageC ρ V B T ω) ∧
      imageC ρ V B T ω 0 = 0 ∧ ∀ r, min c 1 * r ≤ imageC ρ V B T ω r := by
  set S := exitCut V B T ω with hS
  have hm : Continuous fun t : ℝ≥0 => min t S := continuous_id.min continuous_const
  have h0 : imageC ρ V B T ω 0 = 0 := by simp [imageC, areaClock]
  have hinc : ∀ s t : ℝ≥0, s ≤ t → min c 1 * (t - s) ≤ imageC ρ V B T ω t - imageC ρ V B T ω s := by
    intro s t hst
    have h1 := areaClock_mono hB hρ hρc ω (min_le_min_right S hst)
    have h2 : (0 : ℝ) ≤ (min t S : ℝ≥0) - (min s S : ℝ≥0) :=
      sub_nonneg.2 (NNReal.coe_le_coe.2 (min_le_min_right S hst))
    have h3 : (0 : ℝ) ≤ (t - (min t S : ℝ≥0)) - (s - (min s S : ℝ≥0)) := by
      rcases le_total t S with h | h
      · rw [min_eq_left h, min_eq_left (hst.trans h)]; simp
      · rw [min_eq_right h]
        rcases le_total s S with h' | h'
        · rw [min_eq_left h']; have := NNReal.coe_le_coe.2 h; linarith
        · rw [min_eq_right h']; have := NNReal.coe_le_coe.2 hst; linarith
    have h4 : min c 1 * ((min t S : ℝ≥0) - (min s S : ℝ≥0) : ℝ) ≤ c * ((min t S : ℝ≥0) - (min s S : ℝ≥0)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) h2
    have h5 : min c 1 * ((t - (min t S : ℝ≥0)) - (s - (min s S : ℝ≥0)) : ℝ) ≤
        1 * ((t - (min t S : ℝ≥0)) - (s - (min s S : ℝ≥0))) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) h3
    simp only [imageC, ← hS]
    linarith
  have hc1 : 0 < min c 1 := lt_min hc one_pos
  refine ⟨((continuous_areaClock hB hρ ω).comp hm).add
    (NNReal.continuous_coe.sub (NNReal.continuous_coe.comp hm)), fun s t hst => ?_, h0, fun r => ?_⟩
  · have h1 := hinc s t hst.le
    have h2 : 0 < min c 1 * ((t : ℝ) - s) := mul_pos hc1 (sub_pos.2 (NNReal.coe_lt_coe.2 hst))
    linarith
  · have h1 := hinc 0 r zero_le
    rw [h0] at h1; simpa using h1

theorem continuous_imageY (hB : IsPlanarBrownian 𝓕 B P) (hΦ : Continuous Φ) (T : ℝ≥0) (ω : Ω) :
    Continuous fun t => imageY Φ V B z T t ω := by
  have hm : Continuous fun t : ℝ≥0 => min t (exitCut V B T ω) := continuous_id.min continuous_const
  have h1 := (hB.continuous ω).comp hm
  exact ((hΦ.comp h1).sub continuous_const).add ((hB.continuous ω).sub h1)

theorem measurable_imageY (hB : IsPlanarBrownian 𝓕 B P) (hV : IsOpen V) (hΦ : Continuous Φ) (T t : ℝ≥0) :
    Measurable[𝓕 t] (imageY Φ V B z T t) := by
  have h1 := stop_adapted hB.measurable hB.continuous (exitCut_stop hB hV T) t
  exact ((hΦ.measurable.comp h1).sub measurable_const).add ((hB.measurable t).sub h1)

theorem measurable_imageC (hB : IsPlanarBrownian 𝓕 B P) (hV : IsOpen V) (hρ : Continuous ρ) (T t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => imageC ρ V B T ω t := by
  have h1 := stop_adapted (measurable_areaClock hB hρ) (continuous_areaClock hB hρ)
    (exitCut_stop hB hV T) t
  have h2 := stop_adapted (𝓕 := 𝓕) (X := fun s _ => (s : ℝ)) (fun s => measurable_const)
    (fun ω => NNReal.continuous_coe) (exitCut_stop hB hV T) t
  exact h1.add (measurable_const.sub h2)

/-- **The exponential martingales of the image process.** -/
theorem martingale_image (hB : IsPlanarBrownian 𝓕 B P) (hz : ∀ ω, B 0 ω = z) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hzV : z ∈ V) (hD : IsOpen D) (hVD : closure V ⊆ D)
    (hφ : DifferentiableOn ℂ φ D) (hΦ : Continuous Φ) (hΦφ : ∀ w ∈ closure V, Φ w = φ w)
    (hρ : Continuous ρ) (hρc : ∀ w, 0 ≤ ρ w ∧ ρ w ≤ C)
    (hρφ : ∀ w ∈ closure V, ρ w = ‖deriv φ w‖ ^ 2) {e : ℂ} (he : ‖e‖ = 1) (T : ℝ≥0) (ν : ℝ) :
    Martingale (fun t ω => Real.exp (ν * along e (imageY Φ V B z T t ω) -
      ν ^ 2 * imageC ρ V B T ω t / 2)) 𝓕 P := by
  have hPr := hB.isProbabilityMeasure
  have hb := direction_bm hB he
  have hbc (ω : Ω) : Continuous fun t => along e (B t ω - B 0 ω) :=
    (continuous_along e).comp ((hB.continuous ω).sub continuous_const)
  have hS := exitCut_stop hB hV T
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ w ∈ closure V, ‖w‖ ≤ K ∧ ‖Φ w‖ ≤ K := by
    obtain ⟨K1, h1⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨K2, h2⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn hΦ.continuousOn
    exact ⟨max K1 K2, fun w hw => ⟨(h1 w hw).trans (le_max_left _ _), (h2 w hw).trans (le_max_right _ _)⟩⟩
  let m : ℝ≥0 → Ω → ℝ≥0 := fun u ω => min u (exitCut V B T ω)
  have hmem (u : ℝ≥0) (ω : Ω) : B (m u ω) ω ∈ closure V := exitCut_mem hB hV hz hzV (min_le_right _ _)
  let R : ℝ≥0 → Ω → ℝ := fun u ω => Real.exp (ν * (along e (Φ (B (m u ω) ω)) - along e (Φ z)) -
    ν ^ 2 / 2 * areaClock ρ B (m u ω) ω - (ν * along e (B (m u ω) ω - B 0 ω) - ν ^ 2 * (m u ω : ℝ) / 2))
  have hRb (u : ℝ≥0) (ω : Ω) : |R u ω| ≤ Real.exp (|ν| * (4 * K) + ν ^ 2 * T / 2) := by
    rw [Real.abs_exp]
    refine Real.exp_le_exp.2 ?_
    have hz' : z ∈ closure V := subset_closure hzV
    have a1 : |along e (Φ (B (m u ω) ω)) - along e (Φ z)| ≤ 2 * K := by
      refine (abs_sub _ _).trans ?_
      linarith [(along_le he (Φ (B (m u ω) ω))).trans (hK _ (hmem u ω)).2,
        (along_le he (Φ z)).trans (hK _ hz').2]
    have a2 : |along e (B (m u ω) ω - B 0 ω)| ≤ 2 * K := by
      rw [along_sub, hz ω]
      refine (abs_sub _ _).trans ?_
      linarith [(along_le he (B (m u ω) ω)).trans (hK _ (hmem u ω)).1, (along_le he z).trans (hK _ hz').1]
    have a3 : 0 ≤ areaClock ρ B (m u ω) ω :=
      intervalIntegral.integral_nonneg (m u ω).coe_nonneg fun r _ => (hρc _).1
    have a4 : ((m u ω : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 ((min_le_right _ _).trans (exitCut_le T ω))
    have b1 := (le_abs_self _).trans ((abs_mul ν _).le.trans (mul_le_mul_of_nonneg_left a1 (abs_nonneg ν)))
    have b2 := (neg_abs_le _).trans' (neg_le_neg ((abs_mul ν _).le.trans
      (mul_le_mul_of_nonneg_left a2 (abs_nonneg ν))))
    have b3 : 0 ≤ ν ^ 2 / 2 * areaClock ρ B (m u ω) ω := mul_nonneg (by positivity) a3
    have b4 : ν ^ 2 * (m u ω : ℝ) ≤ ν ^ 2 * T := mul_le_mul_of_nonneg_left a4 (sq_nonneg ν)
    linarith
  have hBm (u : ℝ≥0) : Measurable[𝓕 u] fun ω => B (m u ω) ω := stop_adapted hB.measurable hB.continuous hS u
  have hAm (u : ℝ≥0) : Measurable[𝓕 u] fun ω => areaClock ρ B (m u ω) ω :=
    stop_adapted (measurable_areaClock hB hρ) (continuous_areaClock hB hρ) hS u
  have hmm (u : ℝ≥0) : Measurable[𝓕 u] fun ω => (m u ω : ℝ) :=
    stop_adapted (𝓕 := 𝓕) (X := fun s _ => (s : ℝ)) (fun s => measurable_const)
      (fun ω => NNReal.continuous_coe) hS u
  have hB0 (u : ℝ≥0) : Measurable[𝓕 u] (B 0) := (hB.measurable 0).mono (𝓕.mono zero_le) le_rfl
  have hRm (u : ℝ≥0) : Measurable[𝓕 u] (R u) :=
    Real.measurable_exp.comp ((((((continuous_along e).measurable.comp (hΦ.measurable.comp (hBm u))).sub
      measurable_const).const_mul ν).sub ((hAm u).const_mul _)).sub
      ((((continuous_along e).measurable.comp ((hBm u).sub (hB0 u))).const_mul ν).sub
        (((hmm u).const_mul (ν ^ 2)).div_const 2)))
  have hmc (ω : Ω) : Continuous fun u => m u ω := continuous_id.min continuous_const
  have hRc (ω : Ω) : Continuous fun u => R u ω := by
    have c1 := (hB.continuous ω).comp (hmc ω)
    have c2 := (continuous_areaClock hB hρ ω).comp (hmc ω)
    exact Real.continuous_exp.comp (((continuous_const.mul (((continuous_along e).comp (hΦ.comp c1)).sub
      continuous_const)).sub (continuous_const.mul c2)).sub ((continuous_const.mul
      ((continuous_along e).comp (c1.sub continuous_const))).sub
      ((continuous_const.mul (NNReal.continuous_coe.comp (hmc ω))).div_const 2)))
  have hRp : IsStronglyProgressive 𝓕 R :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun u => (hRm u).stronglyMeasurable) hRc
  have hsm := martingale_expForm hB hz hV hVb hzV hD hVD hφ hρ hρc hρφ he ν T
  have hRE (u : ℝ≥0) (ω : Ω) : R u ω * ZhanGT4.wald ν (fun t ω => along e (B t ω - B 0 ω)) (m u ω) ω =
      Real.exp (-(ν * along e (Φ z))) * (Real.exp (-(ν ^ 2 / 2 * areaClock ρ B (m u ω) ω)) *
        expForm φ e ν (B (m u ω) ω)) := by
    rw [ZhanGT4.wald, expForm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hΦφ _ (hmem u ω)]
    congr 1; ring
  have hst1 (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
      ∫ ω in A, R t ω * ZhanGT4.wald ν (fun t ω => along e (B t ω - B 0 ω)) (m t ω) ω ∂P =
        ∫ ω in A, R s ω * ZhanGT4.wald ν (fun t ω => along e (B t ω - B 0 ω)) (m s ω) ω ∂P := by
    simp only [hRE]
    rw [integral_const_mul, integral_const_mul]
    exact congrArg _ (hsm.setIntegral_eq hst hA).symm
  have hRm' (u : ℝ≥0) (ω : Ω) : R (min u (exitCut V B T ω)) ω = R u ω := by
    simp only [R, m, min_assoc, min_self]
  have hsp (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
      ∫ ω in A, R t ω * ZhanGT4.wald ν (fun t ω => along e (B t ω - B 0 ω)) t ω ∂P =
        ∫ ω in A, R s ω * ZhanGT4.wald ν (fun t ω => along e (B t ω - B 0 ω)) s ω ∂P :=
    ZhanGT4.setIntegral_mul_wald_eq_of_stopped hb hbc hS ν hRb hRm hRp hRm'
      (fun {s t} hst {A} hA => hst1 s t hst A hA) hst hA
  have hall (t : ℝ≥0) (ω : Ω) : Real.exp (ν * along e (imageY Φ V B z T t ω) -
      ν ^ 2 * imageC ρ V B T ω t / 2) = R t ω * ZhanGT4.wald ν (fun t ω => along e (B t ω - B 0 ω)) t ω := by
    rw [ZhanGT4.wald, ← Real.exp_add]
    congr 1
    simp only [imageY, imageC, along_add, along_sub, m]
    ring
  have hwi := ZhanGT4.martingale_wald hb ν
  refine QuantumZipper.ItoLite.martingale_of_setIntegral_eq_nnreal (fun t => ?_) (fun t => ?_)
    fun s t hst A hA => ?_
  · have := (hRm t).mul (hwi.1 t).measurable
    refine Measurable.stronglyMeasurable ?_
    simp only [hall]
    exact this
  · simp only [hall]
    exact (hwi.integrable t).bdd_mul ((hRm t).mono (𝓕.le t) le_rfl).aestronglyMeasurable (ae_of_all _ (hRb t))
  · simp only [hall]
    exact (hsp s t hst A hA).symm

/-- **Conformal invariance.** The image of a planar Brownian motion, up to the exit from `V` (cut at
`T`), is a planar Brownian motion run with the clock `∫ |φ'(B)|²`. -/
theorem time_changed (hB : IsPlanarBrownian 𝓕 B P) (hz : ∀ ω, B 0 ω = z) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hzV : z ∈ V) (hD : IsOpen D) (hVD : closure V ⊆ D)
    (hφ : DifferentiableOn ℂ φ D) (hΦ : Continuous Φ) (hΦφ : ∀ w ∈ closure V, Φ w = φ w)
    (hρ : Continuous ρ) (hc : 0 < c) (hρc : ∀ w, c ≤ ρ w ∧ ρ w ≤ C)
    (hρφ : ∀ w ∈ closure V, ρ w = ‖deriv φ w‖ ^ 2) (T : ℝ≥0) :
    ∃ (Z : ℝ≥0 → Ω → ℂ) (𝓗 : Filtration ℝ≥0 mΩ), IsPlanarBrownian 𝓗 Z P ∧ (∀ ω, Z 0 ω = Φ z) ∧
      ∀ ω t, t ≤ exitCut V B T ω → Z (areaClock ρ B t ω).toNNReal ω = Φ (B t ω) := by
  have hPr := hB.isProbabilityMeasure
  have hC := imageC_facts (V := V) hB hρ hc (fun w => (hρc w).1) T
  have hc1 : 0 < min c 1 := lt_min hc one_pos
  have hYc := continuous_imageY (V := V) (z := z) hB hΦ T
  have hY0 (ω : Ω) : imageY Φ V B z T 0 ω = 0 := by simp [imageY, hz]
  let C' : Ω → ℝ≥0 → ℝ := fun ω => imageC ρ V B T ω
  have hinv := fun u ω => ZhanGT4.invClock_eq_coe (C := C') (fun ω => (hC ω).1) (fun ω => (hC ω).2.2.1) hc1
    (fun ω => (hC ω).2.2.2) u ω
  have hbm := fun (e : ℂ) (he : ‖e‖ = 1) => ZhanGT4.isFilteredBrownianReal_timeChange (𝓕 := 𝓕) (Q := P)
    (Y := fun t ω => along e (imageY Φ V B z T t ω)) (C := C') (c := min c 1)
    (fun ω => (continuous_along e).comp (hYc ω))
    (fun t => (continuous_along e).measurable.comp (measurable_imageY hB hV hΦ T t))
    (fun ω => by simp only [hY0]; simp [along]) (fun ω => (hC ω).1) (fun ω => (hC ω).2.1)
    (fun ω => (hC ω).2.2.1) hc1 (fun ω => (hC ω).2.2.2) (fun r => measurable_imageC hB hV hρ T r)
    (fun ν => martingale_image hB hz hV hVb hzV hD hVD hφ hΦ hΦφ hρ
      (fun w => ⟨hc.le.trans (hρc w).1, (hρc w).2⟩) hρφ he T ν)
  let Z : ℝ≥0 → Ω → ℂ := fun u ω => Φ z + imageY Φ V B z T (ZhanGT4.invClockT C' u ω) ω
  have hZc (ω : Ω) : Continuous (Z · ω) :=
    continuous_const.add ((hYc ω).comp (ZhanGT4.continuous_invClockT (fun ω => (hC ω).1)
      (fun ω => (hC ω).2.1) (fun ω => (hC ω).2.2.1) hc1 (fun ω => (hC ω).2.2.2) ω))
  have hZe (e : ℂ) : (fun u ω => along e (Z u ω - Φ z)) =
      fun u ω => along e (imageY Φ V B z T (ZhanGT4.invClockT C' u ω) ω) := by
    funext u ω; simp only [Z, add_sub_cancel_left]
  have hZ := planar_of_directions (P := P) (Z := Z) (Φ z) hZc (fun e he => by
    rw [hZe]; exact hbm e he)
  refine ⟨Z, _, hZ, fun ω => ?_, fun ω t ht => ?_⟩
  · have h0 : ZhanGT4.invClockT C' 0 ω = 0 := by simpa using (hinv 0 ω).2.2
    simp only [Z, h0, hY0, add_zero]
  · have hCt : C' ω t = areaClock ρ B t ω := by
      simp only [C', imageC, min_eq_left ht, sub_self, add_zero]
    have hA0 : 0 ≤ areaClock ρ B t ω :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun r _ => hc.le.trans (hρc _).1
    have hit : ZhanGT4.invClockT C' (areaClock ρ B t ω).toNNReal ω = t := by
      apply (hC ω).2.1.injective
      refine ((hinv _ ω).2.1).trans ?_
      rw [Real.coe_toNNReal _ hA0]; exact hCt.symm
    simp only [Z, hit, imageY, min_eq_left ht]
    ring

end CriticalFK.P170
