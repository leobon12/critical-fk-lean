import CriticalFK.P191Window
import CriticalFK.P191FiniteMass
import CriticalFK.S03StatementsLeading
import CriticalFK.S09StatementsExactVolume

/-! The masses of the finite windows converge to the mass of the window of the sphere: the first
clause of `S09.FixedSizeMarkedComparison`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P191
open S08 S03

/-- The perimeter-area intensity as a real density. -/
def realPalm (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 then
    1 / (2 * Real.pi ^ 2) * (1 / p.1 ^ 5 * d p.1 p.2 * d p.1 (1 - p.2)) else 0

theorem d_nonneg (s y : ℝ) : 0 ≤ d s y := by unfold d; split_ifs <;> positivity

theorem areaDensity_eq (s v : ℝ) : S04.areaDensity 1 s v = ENNReal.ofReal (d s v) := by
  unfold S04.areaDensity d
  split_ifs with hv
  · congr 1
    rw [Real.Gamma_one, show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (-1 - (1 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    norm_cast
    field_simp
  · simp

theorem palmDensity_eq (p : ℝ × ℝ) :
    palmDensity 1 criticalPalmConstant p = ENNReal.ofReal (realPalm p) := by
  unfold palmDensity realPalm
  split_ifs with h
  · have h0 := h.1
    rw [areaDensity_eq, areaDensity_eq, show (-2 * (1 : ℝ) - 3) = ((-5 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, ← ENNReal.ofReal_mul (by unfold criticalPalmConstant; positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by unfold criticalPalmConstant; positivity) (d_nonneg _ _))]
    congr 1
    rw [criticalPalmConstant, zpow_neg]
    norm_cast
    ring
  · simp

theorem realPalm_nonneg (p : ℝ × ℝ) : 0 ≤ realPalm p := by
  unfold realPalm
  split_ifs with h
  · have := h.1; have := d_nonneg p.1 p.2; have := d_nonneg p.1 (1 - p.2); positivity
  · exact le_rfl

theorem realPalm_measurable : Measurable realPalm := by
  have h := (P170.measurable_palmDensity 1 criticalPalmConstant).ennreal_toReal
  convert h using 1
  funext p
  rw [palmDensity_eq, ENNReal.toReal_ofReal (realPalm_nonneg p)]

/-- Tests which only read the perimeter: the limiting intensity is the integral over the law of
perimeter and area of the pair. -/
theorem limiting_palm {t : ℝ → ℝ} (ht : Measurable t) {A a b : ℝ} (ha : 0 < a)
    (hA : ∀ s, |t s| ≤ A) (h0 : ∀ s, s ∉ Icc a b → t s = 0) :
    limitingIntensity (fun p => t p.1) = ∫ p, t p.1 ∂palmParameterLaw 1 criticalPalmConstant := by
  have mP := P170.measurable_palmDensity 1 criticalPalmConstant
  have mt : Measurable (fun p : ℝ × ℝ => t p.1) := ht.comp measurable_fst
  have hfin : palmParameterLaw 1 criticalPalmConstant {p | a ≤ p.1 ∧ p.1 ≤ b} < ⊤ :=
    palmWindow_finite ha (by unfold criticalPalmConstant; positivity)
  have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hi : Integrable (fun p : ℝ × ℝ => t p.1) (palmParameterLaw 1 criticalPalmConstant) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => t p.1) {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b}
        (palmParameterLaw 1 criticalPalmConstant) :=
      Measure.integrableOn_of_bounded hfin.ne mt.aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hA _)
    refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 h1
    by_contra hc
    exact hp (h0 _ hc)
  have hlt : ∀ᵐ p : ℝ × ℝ, palmDensity 1 criticalPalmConstant p < ⊤ :=
    ae_of_all _ fun p => by rw [palmDensity_eq]; exact ENNReal.ofReal_lt_top
  have e1 (p : ℝ × ℝ) : (palmDensity 1 criticalPalmConstant p).toReal • t p.1 =
      realPalm p * t p.1 := by
    rw [palmDensity_eq, ENNReal.toReal_ofReal (realPalm_nonneg p), smul_eq_mul]
  have hi2 : Integrable (fun p : ℝ × ℝ => realPalm p * t p.1) := by
    have := (integrable_withDensity_iff_integrable_smul' mP hlt).1 hi
    simpa only [e1] using this
  rw [palmParameterLaw, integral_withDensity_eq_integral_toReal_smul mP hlt]
  simp_rw [e1]
  rw [Measure.volume_eq_prod, integral_prod _ hi2, limitingIntensity, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  by_cases hs : 0 < s
  · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), ← integral_const_mul,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    unfold realPalm
    by_cases hv : 0 < v ∧ v < 1
    · rw [indicator_of_mem (show v ∈ Icc (0 : ℝ) 1 from ⟨hv.1.le, hv.2.le⟩), ite_eq_left ⟨hs, hv⟩]
      ring
    · rw [ite_eq_right fun h => hv h.2, zero_mul]
      by_cases hv2 : v ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hv2]
        have : d s v = 0 ∨ d s (1 - v) = 0 := by
          rcases eq_or_lt_of_le hv2.1 with h | h
          · left; simp [d, ← h]
          · right
            have : v = 1 := le_antisymm hv2.2 (not_lt.1 fun h' => hv ⟨h, h'⟩)
            simp [d, this]
        rcases this with h | h <;> simp [h]
      · rw [indicator_of_notMem hv2]
  · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
    simp [realPalm, hs]

/-- Trapezoid: one on `[a,b]`, zero outside the `δ`-neighbourhood. -/
def bump (a b δ s : ℝ) : ℝ := max 0 (1 - max (max (a - s) (s - b)) 0 / δ)

theorem bump_cont (a b δ : ℝ) : Continuous (bump a b δ) := by unfold bump; fun_prop

theorem bump_nonneg (a b δ s : ℝ) : 0 ≤ bump a b δ s := le_max_left _ _

theorem bump_le {a b δ : ℝ} (hδ : 0 < δ) (s : ℝ) : bump a b δ s ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ max (max (a - s) (s - b)) 0 / δ := div_nonneg (le_max_right _ _) hδ.le
  linarith

theorem bump_in {a b δ s : ℝ} (h : a ≤ s ∧ s ≤ b) : bump a b δ s = 1 := by
  have : max (max (a - s) (s - b)) 0 = 0 :=
    max_eq_right (max_le (by linarith [h.1]) (by linarith [h.2]))
  simp [bump, this]

theorem bump_out {a b δ s : ℝ} (hδ : 0 < δ) (h : s ∉ Icc (a - δ) (b + δ)) : bump a b δ s = 0 := by
  refine max_eq_left ?_
  have h1 : δ ≤ max (max (a - s) (s - b)) 0 := by
    rcases not_and_or.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (by linarith))
    · exact le_max_of_le_left (le_max_of_le_right (by linarith))
  have := (one_le_div hδ).2 h1
  linarith

theorem window_le_bump {a b δ : ℝ} (s : ℝ) : windowTest a b s ≤ bump a b δ s := by
  unfold windowTest
  split_ifs with h
  · rw [bump_in h]
  · exact bump_nonneg _ _ _ _

theorem bump_le_window {a b δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    bump (a + δ) (b - δ) δ s ≤ windowTest a b s := by
  unfold windowTest
  split_ifs with h
  · exact bump_le hδ s
  · rw [bump_out hδ]
    intro h'
    exact h ⟨by linarith [h'.1], by linarith [h'.2]⟩

theorem intensity_mono {φ ψ : ℝ × ℝ → ℝ} (h : ∀ p, φ p ≤ ψ p) (n : ℕ) :
    loopIntensity n φ ≤ loopIntensity n ψ := by
  unfold loopIntensity
  split_ifs with hn
  · have := P85.modelFinite ⟨n, hn⟩
    exact integral_mono Integrable.of_finite Integrable.of_finite fun M =>
      Finset.sum_le_sum fun L _ => h _
  · exact le_rfl

theorem bump_test {a b δ : ℝ} (hδ : 0 < δ) (hda : δ < a) (hab : a - δ < b + δ) :
    IsIntensityTest (fun p => bump a b δ p.1) :=
  ⟨((bump_cont a b δ).comp continuous_fst).continuousOn,
    fun _ _ => bump_out hδ fun h => absurd h.1 (by simp only [not_le]; linarith),
    a - δ, b + δ, by linarith, hab, fun _ _ _ hs => bump_out hδ hs⟩

theorem test_window (a b : ℝ) : Measurable (windowTest a b) :=
  Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const

/-- Shrinking trapezoids converge in the intensity, from outside and from inside. -/
theorem bump_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun δ => limitingIntensity (fun p => bump a b δ p.1)) (𝓝[>] 0)
      (𝓝 (limitingIntensity (fun p => windowTest a b p.1))) ∧
    Tendsto (fun δ => limitingIntensity (fun p => bump (a + δ) (b - δ) δ p.1)) (𝓝[>] 0)
      (𝓝 (limitingIntensity (fun p => windowTest a b p.1))) := by
  set Q := palmParameterLaw 1 criticalPalmConstant with hQ
  let W : Set (ℝ × ℝ) := {p | a / 2 ≤ p.1 ∧ p.1 ≤ b + 1}
  have hm : MeasurableSet W := (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hfin : Q W < ⊤ := palmWindow_finite (half_pos ha) (by unfold criticalPalmConstant; positivity)
  have hbd : Integrable (W.indicator fun _ => (1 : ℝ)) Q :=
    (integrable_indicator_iff hm).2 (integrableOn_const hfin.ne)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < a / 2 ∧ δ < 1 ∧ δ < (b - a) / 4 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos ha)),
      nhdsWithin_le_nhds (gt_mem_nhds one_pos),
      nhdsWithin_le_nhds (gt_mem_nhds (show 0 < (b - a) / 4 by linarith))] with δ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have wbd (s : ℝ) : |windowTest a b s| ≤ 1 := by
    unfold windowTest; split_ifs <;> simp
  have e0 : limitingIntensity (fun p => windowTest a b p.1) = ∫ p, windowTest a b p.1 ∂Q :=
    limiting_palm (test_window a b) ha wbd fun s hs => ite_eq_right hs
  -- the two lines `s = a` and `s = b` have no mass
  have line (c : ℝ) : ∀ᵐ p ∂Q, p.1 ≠ c := by
    have h : ∀ᵐ p : ℝ × ℝ, p.1 ≠ c := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume c)
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  have key (f : ℝ → ℝ → ℝ) (hf : ∀ δ, Continuous (f δ)) (h0 : ∀ δ s, 0 ≤ f δ s)
      (h1 : ∀ δ, 0 < δ → ∀ s, f δ s ≤ 1)
      (hs : ∀ δ, 0 < δ ∧ δ < a / 2 ∧ δ < 1 ∧ δ < (b - a) / 4 → ∀ s, s ∉ Icc (a / 2) (b + 1) → f δ s = 0)
      (hl : ∀ s, s ≠ a → s ≠ b → ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ s = windowTest a b s) :
      Tendsto (fun δ => limitingIntensity (fun p => f δ p.1)) (𝓝[>] 0)
        (𝓝 (limitingIntensity (fun p => windowTest a b p.1))) := by
    rw [e0]
    refine Tendsto.congr' (f₁ := fun δ => ∫ p, f δ p.1 ∂Q) ?_ ?_
    · filter_upwards [hsmall] with δ hδ
      exact (limiting_palm (hf δ).measurable (half_pos ha) (A := 1)
        (fun s => by rw [abs_of_nonneg (h0 δ s)]; exact h1 δ hδ.1 s) (hs δ hδ)).symm
    · refine tendsto_integral_filter_of_dominated_convergence (W.indicator fun _ => (1 : ℝ))
        (Eventually.of_forall fun δ => ((hf δ).comp continuous_fst).aestronglyMeasurable) ?_ hbd ?_
      · filter_upwards [hsmall] with δ hδ
        refine ae_of_all _ fun p => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 δ _)]
        by_cases hp : p ∈ W
        · rw [indicator_of_mem hp]; exact h1 δ hδ.1 _
        · rw [indicator_of_notMem hp, hs δ hδ _ hp]
      · filter_upwards [line a, line b] with p hpa hpb
        exact tendsto_const_nhds.congr' ((hl p.1 hpa hpb).mono fun δ h => h.symm)
  constructor
  · refine key (fun δ => bump a b δ) (bump_cont a b) (bump_nonneg a b) (fun δ h => bump_le h)
      (fun δ hδ s hs => bump_out hδ.1 fun h => hs ⟨by linarith [h.1, hδ.2.1], by linarith [h.2, hδ.2.2.1]⟩)
      fun s hsa hsb => ?_
    by_cases h : a ≤ s ∧ s ≤ b
    · exact Eventually.of_forall fun δ => by rw [bump_in h, windowTest, ite_eq_left h]
    · have h2 : 0 < max (a - s) (s - b) := by
        rcases not_and_or.1 h with h | h
        · exact lt_max_of_lt_left (by linarith)
        · exact lt_max_of_lt_right (by linarith)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h2)] with δ h3 h4
      rw [windowTest, ite_eq_right h, bump_out h3]
      rintro ⟨h5, h6⟩
      exact absurd (max_le (by linarith) (by linarith)) (not_le.2 h4)
  · refine key (fun δ => bump (a + δ) (b - δ) δ) (fun δ => bump_cont _ _ _)
      (fun δ => bump_nonneg _ _ _) (fun δ h => bump_le h)
      (fun δ hδ s hs => bump_out hδ.1 fun h => hs ⟨by linarith [h.1, hδ.2.1], by linarith [h.2, hδ.2.2.1]⟩)
      fun s hsa hsb => ?_
    by_cases h : a ≤ s ∧ s ≤ b
    · have h2 : 0 < min (s - a) (b - s) :=
        lt_min (sub_pos.2 (lt_of_le_of_ne h.1 (Ne.symm hsa))) (sub_pos.2 (lt_of_le_of_ne h.2 hsb))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h2)] with δ h4
      have h5 := lt_min_iff.1 h4
      rw [windowTest, ite_eq_left h, bump_in ⟨by linarith, by linarith⟩]
    · filter_upwards [self_mem_nhdsWithin] with δ h3
      refine le_antisymm (bump_le_window h3 s) ?_
      rw [windowTest, ite_eq_right h]; exact bump_nonneg _ _ _ _

theorem intensity_window (h : CriticalFK.S03.E3_1b) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n => loopIntensity n (fun p => windowTest a b p.1)) atTop
      (𝓝 (limitingIntensity (fun p => windowTest a b p.1))) := by
  obtain ⟨u, l⟩ := bump_limit ha hab
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < a / 2 ∧ δ < (b - a) / 4 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos ha)),
      nhdsWithin_le_nhds (gt_mem_nhds (show 0 < (b - a) / 4 by linarith))] with δ h1 h2 h4
    exact ⟨h1, h2, h4⟩
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨δ, h1, h2, h3, h4⟩ := ((l.eventually (lt_mem_nhds hc)).and hsmall).exists
    have t := h _ (bump_test (a := a + δ) (b := b - δ) h2 (by linarith) (by linarith))
    filter_upwards [t.eventually (lt_mem_nhds h1)] with n hn
    exact hn.trans_le (intensity_mono (fun p => bump_le_window h2 p.1) n)
  · intro c hc
    obtain ⟨δ, h1, h2, h3, h4⟩ := ((u.eventually (gt_mem_nhds hc)).and hsmall).exists
    have t := h _ (bump_test (a := a) (b := b) h2 (by linarith) (by linarith))
    filter_upwards [t.eventually (gt_mem_nhds h1)] with n hn
    exact (intensity_mono (fun p => window_le_bump p.1) n).trans_lt hn

/-- **Convergence of the window masses**: the first clause of `S09.GoodSubsequences` for the
marked comparison. -/
theorem windowMass_tendsto (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.E3_1b)
    (h3 : CriticalFK.S08.P5_9) (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S08.U5_9_measurable) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n => S09.finiteWindowLaw a b n univ) atTop (𝓝 (S09.sphereWindowLaw a b univ)) := by
  have hs : ∀ k, SFinite (criticalDisk k) := fun k => inferInstance
  have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hfin : palmParameterLaw 1 criticalPalmConstant {p | a ≤ p.1 ∧ p.1 ≤ b} < ⊤ :=
    palmWindow_finite ha (by unfold criticalPalmConstant; positivity)
  simp_rw [finiteWindow_mass h1 hs ha]
  have e : S09.sphereWindowLaw a b univ =
      ENNReal.ofReal (limitingIntensity (fun p => windowTest a b p.1)) := by
    rw [sphereWindow_mass h3 h4 h5, limiting_palm (test_window a b) ha (A := 1) (b := b)
      (fun s => by unfold windowTest; split_ifs <;> simp) (fun s hs => ite_eq_right hs)]
    have e2 : (fun p : ℝ × ℝ => windowTest a b p.1) =
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b}.indicator (fun _ => (1 : ℝ)) := by
      funext p; simp only [windowTest, indicator_apply, mem_ofPred_eq]
    rw [e2, integral_indicator_const _ hm, smul_eq_mul, mul_one, Measure.real,
      ENNReal.ofReal_toReal hfin.ne]
  rw [e]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    ((intensity_window h2 ha hab).comp (tendsto_add_atTop_nat 1))

#print axioms windowMass_tendsto
end CriticalFK.P191
