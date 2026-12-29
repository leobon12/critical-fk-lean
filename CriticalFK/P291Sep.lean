import CriticalFK.P291Shift
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! P291, part 4: countably many potentials separate the points of the closed half-plane, and the exponentials of them
determine a finite measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace CriticalFK.P291

/-- The difference of two kernels is large near the first point. -/
theorem lat_near {z₁ z₂ : ℂ} (h1 : 0 ≤ z₁.im) (h2 : 0 ≤ z₂.im) (h0 : z₁ ≠ 0) (hne : z₁ ≠ z₂) :
    ∃ ε > 0, ∀ w : ℂ, 0 < w.im → w ≠ z₁ → ‖w - z₁‖ < ε → w ≠ z₂ ∧ 0 < latH z₁ w - latH z₂ w := by
  have hd : 0 < ‖z₁ - z₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hz : 0 < ‖z₁‖ := norm_pos_iff.2 h0
  set d := ‖z₁ - z₂‖
  set C := Real.log (2 * ‖z₁‖ + 1) - 2 * Real.log ‖z₁‖ - 2 * Real.log (d / 2) + 2 * Real.log (‖z₂‖ + ‖z₁‖ + 1) with hC
  refine ⟨min (d / 2) (min 1 (Real.exp (-C))), by positivity, fun w hw hw1 hwε => ?_⟩
  have e1 : ‖w - z₁‖ < d / 2 := hwε.trans_le (min_le_left _ _)
  have e2 : ‖w - z₁‖ < 1 := hwε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ‖w - z₁‖ < Real.exp (-C) := hwε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpos : 0 < ‖w - z₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1)
  have hwn : ‖w‖ ≤ ‖z₁‖ + 1 := by have := norm_sub_norm_le w z₁; linarith
  have f1 : d / 2 ≤ ‖z₂ - w‖ := by
    have : d ≤ ‖w - z₁‖ + ‖z₂ - w‖ := by
      calc d = ‖(w - z₁) + (z₂ - w)‖ := by rw [show d = ‖z₂ - z₁‖ from norm_sub_rev _ _]; congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  have f2 : ‖z₂ - w‖ ≤ ‖z₂ - star w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg h2 hw.le]
  have hd2 : 0 < d / 2 := by positivity
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, sub_self, norm_zero] at f1; linarith
  have g1 : Real.log ‖z₁ - w‖ < -C := by
    rw [norm_sub_rev, ← Real.log_exp (-C)]; exact Real.log_lt_log hpos e3
  have g2 : Real.log ‖z₁ - star w‖ ≤ Real.log (2 * ‖z₁‖ + 1) := by
    have h3 : ‖z₁ - star w‖ ≤ 2 * ‖z₁‖ + 1 := by
      have := norm_sub_le z₁ (star w); rw [norm_star] at this; linarith
    have h4 : ‖z₁ - w‖ ≤ ‖z₁ - star w‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_nonneg h1 hw.le]
    rw [norm_sub_rev] at hpos
    exact Real.log_le_log (hpos.trans_le h4) h3
  have g3 : Real.log ‖z₁‖ ≤ Real.log (max ‖z₁‖ ‖w‖) := Real.log_le_log hz (le_max_left _ _)
  have g4 : Real.log (d / 2) ≤ Real.log ‖z₂ - w‖ := Real.log_le_log hd2 f1
  have g5 : Real.log (d / 2) ≤ Real.log ‖z₂ - star w‖ := Real.log_le_log hd2 (f1.trans f2)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at hw; simp at hw
  have g6 : Real.log (max ‖z₂‖ ‖w‖) ≤ Real.log (‖z₂‖ + ‖z₁‖ + 1) :=
    Real.log_le_log (hw0.trans_le (le_max_right _ _)) (max_le (by linarith) (by linarith [norm_nonneg z₂]))
  unfold latH
  linarith

theorem lat_cont {z w : ℂ} (hw : 0 < w.im) (hz : 0 ≤ z.im) (hne : w ≠ z) : ContinuousAt (fun v => latH z v) w := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at hw; simp at hw
  have h1 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne.symm)
  have h2 : ‖z - star w‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  unfold latH
  refine ContinuousAt.add (ContinuousAt.sub (ContinuousAt.neg (ContinuousAt.log (by fun_prop) h1)) (ContinuousAt.log (by fun_prop) h2))
    (continuousAt_const.mul (ContinuousAt.log (by fun_prop) (hw0.trans_le (le_max_right _ _)).ne'))

/-- A bump about a point of the half-plane. -/
def bmp (p : ℂ × ℕ) : HTest :=
  if h : Metric.closedBall p.1 (1 / (p.2 + 1 : ℝ)) ⊆ points hWin then
    let b : ContDiffBump p.1 := ⟨1 / (p.2 + 1 : ℝ) / 2, 1 / (p.2 + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
    ⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact h⟩
  else 0

theorem bmp_spec {q : ℂ} {n : ℕ} (h : Metric.closedBall q (1 / (n + 1 : ℝ)) ⊆ points hWin) :
    (∀ w, 0 ≤ bmp (q, n) w) ∧ (∀ w, bmp (q, n) w ≠ 0 → ‖w - q‖ < 1 / (n + 1 : ℝ)) ∧ 0 < ∫ w, bmp (q, n) w := by
  let b : ContDiffBump q := ⟨1 / (n + 1 : ℝ) / 2, 1 / (n + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
  have e : ∀ w, bmp (q, n) w = b w := fun w => by unfold bmp; rw [dite_eq_left h]; rfl
  refine ⟨fun w => by rw [e]; exact b.nonneg, fun w hw => ?_, ?_⟩
  · rw [e] at hw
    have : w ∈ Function.support b := hw
    rw [b.support_eq] at this
    exact mem_ball_iff_norm.1 this
  · simp only [e]; exact b.integral_pos

/-- The countable family. -/
def fam : AddSubmonoid HTest := AddSubmonoid.closure (range fun p : ℕ × ℕ => bmp (TopologicalSpace.denseSeq ℂ p.1, p.2))

theorem fam_countable : (fam : Set HTest).Countable := by
  unfold fam
  rw [AddSubmonoid.closure_eq_mrange, AddMonoidHom.coe_mrange]
  have : Countable (range fun p : ℕ × ℕ => bmp (TopologicalSpace.denseSeq ℂ p.1, p.2)) := (countable_range _).to_subtype
  have : Countable (FreeAddMonoid (range fun p : ℕ × ℕ => bmp (TopologicalSpace.denseSeq ℂ p.1, p.2))) :=
    inferInstanceAs (Countable (List _))
  exact countable_range _

theorem fam_sep {z₁ z₂ : ℂ} (h1 : 0 ≤ z₁.im) (h2 : 0 ≤ z₂.im) (hne : z₁ ≠ z₂) : ∃ ρ ∈ fam, pote ρ z₁ ≠ pote ρ z₂ := by
  wlog h0 : z₁ ≠ 0 generalizing z₁ z₂
  · have h0' : z₂ ≠ 0 := fun h => h0 fun h' => hne (h'.trans h.symm)
    obtain ⟨ρ, h, h'⟩ := this h2 h1 hne.symm h0'
    exact ⟨ρ, h, h'.symm⟩
  by_contra! H
  obtain ⟨ε, hε, hk⟩ := lat_near h1 h2 h0 hne
  set O : Set ℂ := {w | 0 < w.im} ∩ Metric.ball z₁ ε ∩ {z₁}ᶜ
  have hO : IsOpen O := ((isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball).inter isOpen_compl_singleton
  have hOn : O.Nonempty := by
    refine ⟨z₁ + (ε / 2 : ℝ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < (z₁ + (ε / 2 : ℝ) * Complex.I).im
      simp; linarith
    · rw [mem_ball_iff_norm]; simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]; linarith
    · intro h
      have : ((ε / 2 : ℝ) : ℂ) * Complex.I = 0 := by simpa using h
      simp at this; linarith
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hO hOn
  set q := TopologicalSpace.denseSeq ℂ i
  obtain ⟨⟨q1, q2⟩, q3⟩ := hi
  obtain ⟨hq2, hq⟩ := hk q q1 q3 (mem_ball_iff_norm.1 q2)
  set k : ℂ → ℝ := fun w => latH z₁ w - latH z₂ w
  have hkc : ContinuousAt k q := (lat_cont q1 h1 q3).sub (lat_cont q1 h2 hq2)
  -- `k > 0` on a small ball
  have hev : ∀ᶠ w in 𝓝 q, 0 < k w ∧ w ∈ points hWin := (hkc.eventually (lt_mem_nhds hq)).and (hWin.isOpen.mem_nhds q1)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hsub : Metric.closedBall q (1 / (n + 1 : ℝ)) ⊆ points hWin := fun w hw => (hb w (Metric.closedBall_subset_ball hn hw)).2
  obtain ⟨b1, b2, b3⟩ := bmp_spec hsub
  have hz := H _ (AddSubmonoid.subset_closure ⟨(i, n), rfl⟩)
  change pote (bmp (q, n)) z₁ = pote (bmp (q, n)) z₂ at hz
  have hint := (int_latH (bmp (q, n)) z₁).sub (int_latH (bmp (q, n)) z₂)
  have h3 : ∫ w, k w * bmp (q, n) w = 0 := by
    have : ∫ w, k w * bmp (q, n) w = pote (bmp (q, n)) z₁ - pote (bmp (q, n)) z₂ := by
      unfold pote S03F1.potT
      rw [← integral_sub (int_latH _ _) (int_latH _ _)]
      exact integral_congr_ae (Eventually.of_forall fun w => sub_mul _ _ _)
    rw [this, hz, sub_self]
  have hkn : ∀ w, 0 ≤ k w * bmp (q, n) w := fun w => by
    by_cases hw : bmp (q, n) w = 0
    · rw [hw, mul_zero]
    · exact mul_nonneg (hb w (mem_ball_iff_norm.2 ((b2 w hw).trans hn))).1.le (b1 w)
  have hint' : Integrable fun w => k w * bmp (q, n) w := hint.congr (Eventually.of_forall fun w => (sub_mul _ _ _).symm)
  have h4 := (integral_eq_zero_iff_of_nonneg hkn hint').1 h3
  have h5 : (fun w => bmp (q, n) w) =ᵐ[volume] 0 := h4.mono fun w hw => by
    by_contra h
    exact (mul_pos (hb w (mem_ball_iff_norm.2 ((b2 w h).trans hn))).1 (lt_of_le_of_ne (b1 w) (Ne.symm h))).ne' hw
  rw [integral_congr_ae h5] at b3
  simp at b3

/-! ## Measures -/

section Ext
variable {E : Type} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}

/-- `exp (pote ρ ∘ f)`. -/
def ex (hf : Continuous f) (ρ : HTest) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (pote ρ (f x))) (Real.continuous_exp.comp ((pote_cont ρ).comp hf))
    (Real.exp (pote_bdd ρ).choose) fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans ((pote_bdd ρ).choose_spec _))

theorem ex_apply (hf : Continuous f) (ρ : HTest) (x : E) : ex hf ρ x = Real.exp (pote ρ (f x)) := rfl

/-- The exponentials are closed under products. -/
def exM (hf : Continuous f) : Submonoid (E →ᵇ ℝ) where
  carrier := ex hf '' fam
  one_mem' := ⟨0, fam.zero_mem, by ext x; rw [ex_apply, pote_zero, Real.exp_zero]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨ρ, h, rfl⟩ ⟨ρ', h', rfl⟩
    refine ⟨ρ + ρ', fam.add_mem h h', ?_⟩
    ext x
    rw [BoundedContinuousFunction.mul_apply, ex_apply, ex_apply, ex_apply, pote_add, Real.exp_add]

theorem ext_exp (hf : Continuous f) (hi : Function.Injective f) (h0 : ∀ x, 0 ≤ (f x).im) {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ ρ ∈ fam, ∫⁻ x, ENNReal.ofReal (Real.exp (pote ρ (f x))) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (pote ρ (f x))) ∂ν) : μ = ν := by
  let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { Algebra.adjoin ℝ (exM hf : Set (E →ᵇ ℝ)) with
      star_mem' := fun {a} ha => by
        have : star a = a := by ext x; simp
        rwa [this] }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := A) ?_ ?_
  · intro x y hxy
    obtain ⟨ρ, hρ, hne⟩ := fam_sep (h0 x) (h0 y) (hi.ne hxy)
    refine ⟨_, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (ex hf ρ), ⟨ex hf ρ, Algebra.subset_adjoin ⟨ρ, hρ, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    exact fun e => hne (Real.exp_injective e)
  · intro g hg
    have hg' : g ∈ Submodule.span ℝ (exM hf : Set (E →ᵇ ℝ)) := by
      have h1 : g ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (exM hf : Set (E →ᵇ ℝ))) := hg
      rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h1
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨ρ, hρ, rfl⟩ := hg
      have m : ∀ κ : Measure E, ∫ x, ex hf ρ x ∂κ = (∫⁻ x, ENNReal.ofReal (Real.exp (pote ρ (f x))) ∂κ).toReal := fun κ =>
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le) (ex hf ρ).continuous.aestronglyMeasurable
      rw [m, m, h ρ hρ]
    | zero => simp
    | add g g' _ _ h1 h2 =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (g.integrable μ) (g'.integrable μ), integral_add (g.integrable ν) (g'.integrable ν), h1, h2]
    | smul c g _ h1 =>
      simp only [BoundedContinuousFunction.coe_smul]
      rw [integral_smul, integral_smul, h1]

end Ext

end CriticalFK.P291
