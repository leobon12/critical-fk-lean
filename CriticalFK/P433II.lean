import CriticalFK.P433Key2
import CriticalFK.P433Det

/-! P433, part I: the integral over the beads without a tag converges, and so does the integral of the window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- The limit of the integrals over the beads. -/
def I2 (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ m : ℝ, ∫⁻ ω, Ob χ G m ω ∂S04.stripNoiseLaw

/-- Good beads for the main term. -/
theorem ae_bd (hη : η ∈ Ioo (0 : ℝ) 2) : ∀ᵐ ω ∂S04.stripNoiseLaw, (∀ d, Continuous (hat 2 d ω.1)) ∧ LG η ω.2 := by
  have m3 : MeasurePreserving (Prod.snd : TwoSided × HField → HField) (twoSided.prod latL) latL := measurePreserving_snd
  filter_upwards [P98.hat_continuous, m3.quasiMeasurePreserving.ae (ae_LG hη)] with ω h1 h2
  exact ⟨h1, h2⟩

/-- The mean of the test over the beads of height `m`. -/
def Em (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η m : ℝ) : ℝ≥0∞ := ∫⁻ ω, thB χ G η (bd (dDr η) η m ω.1 ω.2) ∂S04.stripNoiseLaw

theorem mEm (hχ : Measurable χ) (hG : Measurable G) : Measurable (Em χ G η) := by
  have h : Measurable fun p : ℝ × (TwoSided × HField) => thB χ G η (bd (dDr η) η p.1 p.2.1 p.2.2) := (measurable_thB hχ hG).comp (measurable_bd (dDr η))
  exact h.lintegral_prod_right' (ν := S04.stripNoiseLaw)

theorem mbd (hχ : Measurable χ) (hG : Measurable G) (m : ℝ) : Measurable fun ω : TwoSided × HField => thB χ G η (bd (dDr η) η m ω.1 ω.2) := by
  have h : Measurable fun p : ℝ × (TwoSided × HField) => thB χ G η (bd (dDr η) η p.1 p.2.1 p.2.2) := (measurable_thB hχ hG).comp (measurable_bd (dDr η))
  exact Measurable.comp (g := fun p : ℝ × (TwoSided × HField) => thB χ G η (bd (dDr η) η p.1 p.2.1 p.2.2)) (f := fun ω : TwoSided × HField => (m, ω)) h measurable_prodMk_left

theorem II_eq : II χ G η = ∫⁻ m : ℝ, eh η m * Em χ G η m := rfl

/-- The bound in the height. -/
theorem em_bd : ∃ (q g : ℝ) (C : ℝ≥0∞), 0 < q ∧ g ∈ Ico (3 / 2 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tst χ G B δ →
    ∀ m : ℝ, Em χ G η m ≤ KD B δ * C * ENNReal.ofReal (Real.exp (-(q * |m|))) := by
  obtain ⟨q₀, g₁, C₁, hq, hq1, hg₁, hC₁, h1⟩ := bead_mom
  obtain ⟨g₂, C₂, hg₂, hC₂, h2⟩ := hl_neg one_pos le_rfl
  refine ⟨q₀ / 6, max (3 / 2) (max g₁ g₂), (3 + ED 0) + C₁ + C₂, by positivity, ⟨le_max_left _ _, max_lt (by norm_num) (max_lt hg₁.2 hg₂.2)⟩, ?_, ?_⟩
  · have : ED 0 < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨by norm_num, this⟩, hC₁⟩, hC₂⟩
  intro η hη χ G B δ T m
  simp only [mem_Ioo, max_lt_iff] at hη
  obtain ⟨⟨e0, e1, e2⟩, e4⟩ := hη
  have h32 : η ∈ Ioo (3 / 2 : ℝ) 2 := ⟨e0, e4⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, e4⟩
  have hP : IsProbabilityMeasure S04.stripNoiseLaw := by unfold S04.stripNoiseLaw; infer_instance
  let W : TwoSided × HField → ℝ≥0∞ := fun ω => ln η (hl (dDr η) η ω) univ
  let J : TwoSided × HField → ℝ≥0∞ := fun ω => ln η (hl (dDr η) η ω) Jp
  have g1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one)
  have T0 : ENNReal.ofReal (Real.exp (η / 2 * ((0 : ℝ) + 0))) * (1 : ℝ≥0∞)⁻¹ = 1 := by simp
  have key : ∀ᵐ ω ∂S04.stripNoiseLaw, thB χ G η (bd (dDr η) η m ω.1 ω.2) ≤
      KD B δ * ENNReal.ofReal (Real.exp (-(q₀ / 6 * |m|))) * VV q₀ 1 (W ω) 0 (J ω) (ED 0) := (ae_bd hη0).mono fun ω h => by
    have e : ∀ S, ln η (bd (dDr η) η m ω.1 ω.2) S = ENNReal.ofReal (Real.exp (η / 2 * m)) * ln η (hl (dDr η) η ω) S := fun S => by
      rw [bd_ln hη0 (h.1 _) h.2, Measure.smul_apply, smul_eq_mul]
    have h3 := T.obs (η := η) (p := 0) (B := Iio 0) (k := bd (dDr η) η m ω.1 ω.2)
    have p1 : ln η (bd (dDr η) η m ω.1 ω.2) (Ioi 0) ≤ ENNReal.ofReal (Real.exp (η / 2 * m)) *
        (ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (Real.exp (η / 2 * ((0 : ℝ) + 0))) * (1 : ℝ≥0∞)⁻¹ * W ω) + (1 : ℝ≥0∞)⁻¹ * 0) := by
      rw [e, T0, one_mul, mul_zero, add_zero]
      exact mul_le_mul_right ((measure_mono (subset_univ _)).trans (le_mul_of_one_le_left' g1)) _
    have p2 : ENNReal.ofReal (Real.exp (η / 2 * m)) * (ENNReal.ofReal (Real.exp (η / 2 * ((0 : ℝ) + 0))) * (1 : ℝ≥0∞)⁻¹ * J ω) ≤
        ENNReal.ofReal (Real.exp 1) * ln η (bd (dDr η) η m ω.1 ω.2) (Ioi 0) := by
      rw [T0, one_mul, e]
      exact (mul_le_mul_right (measure_mono fun x hx => (Jp_small hx).1) _).trans (le_mul_of_one_le_left' g1)
    have h4 := pw_main (q₀ := q₀) (q := q₀ / 3) (s := 0) one_ne_zero ENNReal.one_ne_top ⟨by linarith, e4.le⟩ (by norm_num : |(0 : ℝ)| ≤ 3) ⟨le_rfl, by norm_num⟩
      (by positivity) (by linarith) (by linarith) T.d0 T.d1 h3.1 h3.2 p1 p2
    rw [neg_zero, ENNReal.rpow_zero, one_mul, show q₀ / 3 / 2 = q₀ / 6 by ring] at h4
    exact h4
  have mW : Measurable W := (measurable_ln .univ).comp (P283.measurable_hl _ _)
  have mJ : Measurable J := (measurable_ln measurableSet_Ioo).comp (P283.measurable_hl _ _)
  have v : ∫⁻ ω, VV q₀ 1 (W ω) 0 (J ω) (ED 0) ∂S04.stripNoiseLaw ≤ (3 + ED 0) + C₁ + C₂ := by
    have e : ∀ ω, VV q₀ 1 (W ω) 0 (J ω) (ED 0) = (3 + ED 0) + W ω ^ q₀ + J ω ^ (-1 : ℝ) := fun ω => by
      unfold VV
      rw [ENNReal.one_rpow, ENNReal.one_rpow, ENNReal.zero_rpow_of_pos hq]; ring
    simp only [e]
    refine (lintegral_add_left (f := fun ω => (3 + ED 0) + W ω ^ q₀) (measurable_const.add (mW.pow_const _)) _).trans_le ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add (add_le_add le_rfl (h1 η ⟨e1, e4⟩ _ (dDr_mem h32) q₀ ⟨hq, le_rfl⟩).1) (h2 η ⟨e2, e4⟩ _ (dDr_mem h32))
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (KD_lt T.St δ).ne ENNReal.ofReal_ne_top), mul_right_comm]
  gcongr

theorem dDr_tend {η : ℕ → ℝ} (h : ∀ n, η n ∈ Ioo (3 / 2 : ℝ) 2) (h2 : Tendsto η atTop (𝓝 2)) : Tendsto (fun n => dDr (η n)) atTop (𝓝 0) := by
  have h3 := (Tendsto.div (tendsto_const_nhds (x := (2 : ℝ))) h2 two_ne_zero).sub (h2.div_const 2)
  rw [div_self two_ne_zero, sub_self] at h3
  exact h3.congr fun n => (dDr_eq (by linarith [(h n).1])).symm

/-- **The integrals over the beads converge**, and the bound passes to the limit. -/
theorem ii_tend : ∃ g ∈ Ico (3 / 2 : ℝ) 2, ∀ η : ℕ → ℝ, (∀ n, η n ∈ Ioo g 2) → Tendsto η atTop (𝓝 2) →
    ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tst χ G B δ → Continuous χ → Continuous G → (∀ p, χ p ≠ ⊤) → (∀ y, G y ≠ ⊤) →
      Tendsto (fun n => II χ G (η n)) atTop (𝓝 (I2 χ G)) ∧ I2 χ G < ⊤ := by
  obtain ⟨q, g₁, C, hq, hg₁, hC, h1⟩ := em_bd
  obtain ⟨g₂, hg₂, h2⟩ := beads_conv
  let g := max (max g₁ g₂) (2 - q / 4)
  have hg : 3 / 2 ≤ g := hg₁.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨g, ⟨hg, max_lt (max_lt hg₁.2 hg₂.2) (by linarith)⟩, fun η hη hη2 χ G B δ T hχ hG fχ fG => ?_⟩
  have h32 : ∀ n, η n ∈ Ioo (3 / 2 : ℝ) 2 := fun n => ⟨hg.trans_lt (hη n).1, (hη n).2⟩
  have hη0 : ∀ n, η n ∈ Ioo (0 : ℝ) 2 := fun n => ⟨by linarith [(h32 n).1], (h32 n).2⟩
  have hP : IsProbabilityMeasure S04.stripNoiseLaw := by unfold S04.stripNoiseLaw; infer_instance
  have hd := dDr_tend h32 hη2
  -- one height
  have one : ∀ m : ℝ, Tendsto (fun n => Em χ G (η n) m) atTop (𝓝 (∫⁻ ω, Ob χ G m ω ∂S04.stripNoiseLaw)) := fun m => by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, hms, h3⟩ := h2 (η ∘ ns) (fun n => ⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hη _).1, (hη _).2⟩) (hη2.comp hns) (fun n => dDr (η (ns n))) 0
      (fun n => dDr_mem (h32 _)) (hd.comp hns)
    have hθ : Tendsto (fun j => ns (ms j)) atTop atTop := hns.comp hms.tendsto_atTop
    refine ⟨ms, tendsto_lintegral_of_dominated_convergence (fun _ => B) (fun j => ?_) (fun j => ae_of_all _ fun ω => T.le _ _) (by simpa using T.St.ne) ?_⟩
    · exact mbd hχ.measurable (cont_meas hG) m
    · filter_upwards [h3, ae_all_iff.2 fun n => ae_bd (hη0 n)] with ω C h4
      have Bb : Bd (fun j => η (ns (ms j))) (fun j => dDr (η (ns (ms j)))) (fun _ => m) m ω :=
        ⟨fun j => h32 _, hη2.comp hθ, C, fun j => ⟨(rd_edge (hη0 _) ((h4 (ns (ms j))).1 _) (h4 _).2).1, (rd_area (hη0 _) ((h4 (ns (ms j))).1 _) (h4 _).2).1⟩, tendsto_const_nhds⟩
      exact Bb.obs hχ hG fχ fG
  have hE := exp_fin hq
  have hKC : KD B δ * C < ⊤ := ENNReal.mul_lt_top (KD_lt T.St δ) hC
  have bd1 : ∀ n m, eh (η n) m * Em χ G (η n) m ≤ KD B δ * C * ENNReal.ofReal (Real.exp (-(q / 2 * |m|))) := fun n m => by
    refine (mul_le_mul_right (h1 (η n) ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hη n).1, (hη n).2⟩ χ G B δ T m) _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (eh_le (dDr_mem (h32 n)).1 (dDr_small (h32 n) ((le_max_right _ _).trans_lt (hη n).1))) _
  have pw : ∀ m : ℝ, Tendsto (fun n => eh (η n) m * Em χ G (η n) m) atTop (𝓝 (∫⁻ ω, Ob χ G m ω ∂S04.stripNoiseLaw)) := fun m => by
    have h5 : Tendsto (fun n => eh (η n) m) atTop (𝓝 1) := exp_one (by simpa using (hd.mul_const m).neg)
    have h6 : ∫⁻ ω, Ob χ G m ω ∂S04.stripNoiseLaw ≠ ⊤ := ne_top_of_le_ne_top T.St.ne ((lintegral_mono fun ω => T.le _ _).trans (by simp))
    simpa using ENNReal.Tendsto.mul h5 (Or.inl one_ne_zero) (one m) (Or.inr ENNReal.one_ne_top)
  constructor
  · simp only [II_eq]
    exact tendsto_lintegral_of_dominated_convergence (fun m => KD B δ * C * ENNReal.ofReal (Real.exp (-(q / 2 * |m|))))
      (fun n => meh.mul (mEm hχ.measurable (cont_meas hG))) (fun n => ae_of_all _ (bd1 n))
      (by rw [lintegral_const_mul' _ _ hKC.ne]; exact (ENNReal.mul_lt_top hKC hE).ne) (ae_of_all _ pw)
  · refine lt_of_le_of_lt (lintegral_mono fun m => ?_) (show ∫⁻ m : ℝ, KD B δ * C * ENNReal.ofReal (Real.exp (-(q / 2 * |m|))) < ⊤ by
      rw [lintegral_const_mul' _ _ hKC.ne]; exact ENNReal.mul_lt_top hKC hE)
    exact le_of_tendsto' (pw m) fun n => bd1 n m

/-- The window. -/
theorem Wd.ph_tend {φ : ℝ → ℝ} (W : Wd φ) {η : ℕ → ℝ} (h32 : ∀ n, η n ∈ Ioo (3 / 2 : ℝ) 2) (h2 : Tendsto η atTop (𝓝 2)) :
    Tendsto (fun n => Ph φ (η n)) atTop (𝓝 (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x))) := by
  refine tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal (φ x * (1 + x ^ 2))) (fun n => W.meas _)
    (fun n => (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal (W.le (h32 n) hx))) W.fin.ne
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ENNReal.tendsto_ofReal ?_))
  have h3 : Tendsto (fun n => 2 * dDr (η n) / η n) atTop (𝓝 0) := by
    have := Tendsto.div ((dDr_tend h32 h2).const_mul 2) h2 two_ne_zero
    rw [mul_zero, zero_div] at this
    exact this
  have h4 : Tendsto (fun n => x ^ (2 * dDr (η n) / η n)) atTop (𝓝 (x ^ (0 : ℝ))) := (Real.continuousAt_const_rpow (ne_of_gt hx)).tendsto.comp h3
  rw [Real.rpow_zero] at h4
  simpa using h4.const_mul (φ x)

end CriticalFK.P433
