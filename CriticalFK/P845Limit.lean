import CriticalFK.P93Limit
import CriticalFK.P53ProbabilityAlgebra

/-! P845, measure theory only: total masses on the interval `(-π, π)` converge in probability when the masses of tests with compact support converge and
the mass near the two ends is controlled by the mass near 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real
namespace CriticalFK.P845
open CriticalFK.P93

/-- The part of the interval near the two ends. -/
def ends (δ : ℝ) : Set ℝ := Ioo (-π) π \ Icc (-π + δ + δ) (π - δ - δ)

theorem meas_ends (δ : ℝ) : MeasurableSet (ends δ) := measurableSet_Ioo.diff measurableSet_Icc

variable {a b δ : ℝ} (h0 : 0 < δ) (h : a + 2 * δ < b)

theorem tst_nonneg (ν : Measure ℝ) : 0 ≤ tst h0 h ν := by rw [tst_eq]; exact ENNReal.toReal_nonneg

theorem tst_le_real {ν : Measure ℝ} (hν : ν univ < ⊤) {S : Set ℝ} (hS : Ioo a b ⊆ S) : tst h0 h ν ≤ (ν S).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal ((measure_mono (subset_univ _)).trans_lt hν).ne).1 ((tst_le h0 h ν).trans (measure_mono hS))

theorem diff_le {ν : Measure ℝ} (hν : ν univ < ⊤) (hJ : ν (Ioo (-π) π)ᶜ = 0) (h1 : -π + δ + 2 * δ < π - δ) :
    |(ν univ).toReal - tst h0 h1 ν| ≤ (ν (ends δ)).toReal := by
  have f : ∀ S, ν S ≠ ⊤ := fun S => ((measure_mono (subset_univ _)).trans_lt hν).ne
  have a1 := tst_le_real h0 h1 hν (subset_univ _)
  have a2 : (ν (Icc (-π + δ + δ) (π - δ - δ))).toReal ≤ tst h0 h1 ν :=
    ENNReal.toReal_le_of_le_ofReal (tst_nonneg h0 h1 ν) (le_tst h0 h1 (lt_top_iff_ne_top.2 (f _)))
  have a3 : ν univ ≤ ν (Icc (-π + δ + δ) (π - δ - δ)) + ν (ends δ) := by
    have : (univ : Set ℝ) ⊆ (Icc (-π + δ + δ) (π - δ - δ) ∪ ends δ) ∪ (Ioo (-π) π)ᶜ := fun x _ => by
      by_cases h1 : x ∈ Ioo (-π) π
      · by_cases h2 : x ∈ Icc (-π + δ + δ) (π - δ - δ)
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h1
    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
    rw [hJ, add_zero]; exact measure_union_le _ _
  have a4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f _, f _⟩) a3
  rw [ENNReal.toReal_add (f _) (f _)] at a4
  rw [abs_of_nonneg (by linarith)]; linarith

def dl (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
theorem dl_pos (n : ℕ) : 0 < dl n := by unfold dl; positivity
theorem dl_le (n : ℕ) : dl n ≤ 1 / 2 := by
  unfold dl; exact one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
theorem dl_anti : Antitone dl := fun m n h => by
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast h
  unfold dl; exact one_div_le_one_div_of_le (by positivity) (by linarith)
theorem dl_lim : Tendsto dl atTop (𝓝 0) := by
  unfold dl
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem lim_ends {ν : Measure ℝ} (hν : ν univ < ⊤) : Tendsto (fun n => (ν (ends (dl n))).toReal) atTop (𝓝 0) := by
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => ends (dl n)) (fun n => (meas_ends _).nullMeasurableSet)
    (fun m n h x hx => ⟨hx.1, fun h2 => hx.2 ⟨by linarith [h2.1, dl_anti h], by linarith [h2.2, dl_anti h]⟩⟩)
    ⟨0, ((measure_mono (subset_univ _)).trans_lt hν).ne⟩
  have h2 : ⋂ n, ends (dl n) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h3 := (mem_iInter.1 hx 0).1
    have h4 : 0 < min (x + π) (π - x) / 2 := half_pos (lt_min (by linarith [h3.1]) (by linarith [h3.2]))
    obtain ⟨n, hn⟩ := (dl_lim.eventually (gt_mem_nhds h4)).exists
    have h5 := min_le_left (x + π) (π - x)
    have h6 := min_le_right (x + π) (π - x)
    exact (mem_iInter.1 hx n).2 ⟨by linarith, by linarith⟩
  rw [h2, measure_empty] at h1
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h5
  exact h5

theorem lim_mid {ν : Measure ℝ} (hν : ν univ < ⊤) (h0 : ν {0} = 0) :
    Tendsto (fun n => (ν (Icc (-(4 * dl n)) (4 * dl n))).toReal) atTop (𝓝 0) := by
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => Icc (-(4 * dl n)) (4 * dl n)) (fun n => measurableSet_Icc.nullMeasurableSet)
    (fun m n h x hx => ⟨by linarith [hx.1, dl_anti h], by linarith [hx.2, dl_anti h]⟩)
    ⟨0, ((measure_mono (subset_univ _)).trans_lt hν).ne⟩
  have h2 : ⋂ n, Icc (-(4 * dl n)) (4 * dl n) ⊆ {0} := fun x hx => by
    by_contra h3
    have h4 : 0 < |x| / 4 := by have := abs_pos.2 h3; positivity
    obtain ⟨n, hn⟩ := (dl_lim.eventually (gt_mem_nhds h4)).exists
    have := abs_le.2 (mem_iInter.1 hx n)
    linarith
  rw [measure_mono_null h2 h0] at h1
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h5
  exact h5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem small_of {f : ℕ → Ω → ℝ} (hf : ∀ n, AEMeasurable (f n) P) (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {θ : ℝ≥0∞} (hθ : 0 < θ) : ∀ᶠ n in atTop, P {ω | ε ≤ f n ω} ≤ θ := by
  have h1 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) h) ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 θ hθ] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  show ε ≤ ‖f n ω - 0‖
  rw [sub_zero]; exact le_trans hω (le_abs_self _)

/-- **The total mass converges.** -/
theorem lim_total {ν : ℝ → Ω → Measure ℝ} {ν₂ : Ω → Measure ℝ}
    (hf : ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ᵐ ω ∂P, ν γ ω univ < ⊤ ∧ ν γ ω (Ioo (-π) π)ᶜ = 0)
    (hm : AEMeasurable ν₂ P) (hf2 : ∀ᵐ ω ∂P, ν₂ ω univ < ⊤ ∧ ν₂ ω (Ioo (-π) π)ᶜ = 0 ∧ ν₂ ω {0} = 0)
    (ht : ∀ (a b δ : ℝ) (h0 : 0 < δ) (h : a + 2 * δ < b), Icc a b ⊆ Ioo (-π) π →
      TendstoInMeasure P (fun γ ω => tst h0 h (ν γ ω)) (𝓝[<] (2 : ℝ)) fun ω => tst h0 h (ν₂ ω))
    (hr : ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ c : ℝ≥0∞,
      P {ω | 2 * c ≤ ν γ ω (ends δ)} ≤ 2 * P {ω | c ≤ ν γ ω (Icc (-(2 * δ)) (2 * δ))}) :
    TendstoInMeasure P (fun γ ω => (ν γ ω univ).toReal) (𝓝[<] (2 : ℝ)) fun ω => (ν₂ ω univ).toReal := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hθ : 0 < η / 6 := ENNReal.div_pos hη.ne' (by simp)
  have ms : ∀ S, MeasurableSet S → AEMeasurable (fun ω => (ν₂ ω S).toReal) P := fun S hS =>
    ((Measure.measurable_coe hS).comp_aemeasurable hm).ennreal_toReal
  obtain ⟨n, n1, n2⟩ := ((small_of (fun n => ms _ (meas_ends (dl n))) (hf2.mono fun ω h => lim_ends h.1) (by linarith : 0 < ε / 3) hθ).and
    (small_of (fun n => ms (Icc (-(4 * dl n)) (4 * dl n)) measurableSet_Icc) (hf2.mono fun ω h => lim_mid h.1 h.2.2) (by linarith : 0 < ε / 12) hθ)).exists
  set δ := dl n
  have d0 : 0 < δ := dl_pos n
  have d1 : δ ≤ 1 / 2 := dl_le n
  have hpi := Real.pi_gt_three
  have q1 : -π + δ + 2 * δ < π - δ := by linarith
  have q2 : -(4 * δ) + 2 * (2 * δ) < 4 * δ := by linarith
  have d2 : 0 < 2 * δ := by linarith
  have t1 := ENNReal.tendsto_nhds_zero.1 (tendstoInMeasure_iff_norm.1 (ht _ _ _ d0 q1 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (ε / 3) (by linarith)) _ hθ
  have t2 := ENNReal.tendsto_nhds_zero.1 (tendstoInMeasure_iff_norm.1 (ht _ _ _ d2 q2 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (ε / 12) (by linarith)) _ hθ
  filter_upwards [t1, t2, Ioo_mem_nhdsLT (show (0 : ℝ) < 2 by norm_num)] with γ g1 g2 hγ
  -- the middle
  have m1 : P {ω | ENNReal.ofReal (ε / 6) ≤ ν γ ω (Icc (-(2 * δ)) (2 * δ))} ≤ η / 6 + η / 6 := by
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add g2 n2))
    filter_upwards [hf γ hγ, hf2] with ω h1 h2 h3
    have h3 : ENNReal.ofReal (ε / 6) ≤ ν γ ω (Icc (-(2 * δ)) (2 * δ)) := h3
    have h4 := le_tst d2 q2 (ν := ν γ ω) ((measure_mono (subset_univ _)).trans_lt h1.1)
    rw [show -(4 * δ) + 2 * δ = -(2 * δ) by ring, show 4 * δ - 2 * δ = 2 * δ by ring] at h4
    have h5 : ε / 6 ≤ tst d2 q2 (ν γ ω) := (ENNReal.ofReal_le_ofReal_iff (tst_nonneg _ _ _)).1 (h3.trans h4)
    have h6 := tst_le_real d2 q2 h2.1 Ioo_subset_Icc_self
    by_cases h7 : ε / 12 ≤ (ν₂ ω (Icc (-(4 * δ)) (4 * δ))).toReal
    · exact Or.inr h7
    · refine Or.inl ?_
      show ε / 12 ≤ ‖tst d2 q2 (ν γ ω) - tst d2 q2 (ν₂ ω)‖
      exact le_trans (by linarith) (le_abs_self _)
  have m2 := (hr γ hγ δ ⟨d0, d1⟩ (ENNReal.ofReal (ε / 6))).trans (mul_le_mul_right m1 2)
  have key : P {ω | ε ≤ ‖(ν γ ω univ).toReal - (ν₂ ω univ).toReal‖} ≤ 2 * (η / 6 + η / 6) + (η / 6 + η / 6) := by
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add m2 ((measure_union_le _ _).trans (add_le_add g1 n1))))
    filter_upwards [hf γ hγ, hf2] with ω h1 h2 h3
    have h3 : ε ≤ |(ν γ ω univ).toReal - (ν₂ ω univ).toReal| := h3
    have a1 := diff_le d0 h1.1 h1.2 q1
    have a2 := diff_le d0 h2.1 h2.2.1 q1
    by_cases c1 : ε / 3 ≤ (ν γ ω (ends δ)).toReal
    · refine Or.inl ?_
      show 2 * ENNReal.ofReal (ε / 6) ≤ ν γ ω (ends δ)
      have : 2 * ENNReal.ofReal (ε / 6) = ENNReal.ofReal (ε / 3) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le]; congr 1; ring
      rw [this]
      exact (ENNReal.ofReal_le_iff_le_toReal ((measure_mono (subset_univ _)).trans_lt h1.1).ne).2 c1
    by_cases c2 : ε / 3 ≤ (ν₂ ω (ends δ)).toReal
    · exact Or.inr (Or.inr c2)
    refine Or.inr (Or.inl ?_)
    show ε / 3 ≤ |tst d0 q1 (ν γ ω) - tst d0 q1 (ν₂ ω)|
    by_contra c3
    have b1 := abs_le.1 a1; have b2 := abs_le.1 a2; have b3 := abs_lt.1 (not_le.1 c3)
    have : |(ν γ ω univ).toReal - (ν₂ ω univ).toReal| < ε := abs_lt.2 ⟨by linarith [b1.1, b2.2, b3.1], by linarith [b1.2, b2.1, b3.2]⟩
    linarith
  refine key.trans (le_of_eq ?_)
  have : 2 * (η / 6 + η / 6) + (η / 6 + η / 6) = 6 * (η / 6) := by ring
  rw [this, ENNReal.mul_div_cancel (by simp) (by simp)]

end CriticalFK.P845
