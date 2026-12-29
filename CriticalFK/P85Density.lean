import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The inverse exponential density is jointly continuous away from s = 0; a quantitative
Riemann-sum lemma, used for the parity lattice and for the perimeter sum. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P85
open CriticalFK.S03

theorem d_nonneg (s y : ℝ) : 0 ≤ d s y := by
  unfold d; split_ifs <;> positivity

theorem d_of_nonpos (s : ℝ) {y : ℝ} (hy : y ≤ 0) : d s y = 0 := by
  simp [d, not_lt.mpr hy]

theorem d_le {s : ℝ} (hs : 0 < s) (y : ℝ) : d s y ≤ 2/s^2 := by
  unfold d; split_ifs with hy
  swap
  · positivity
  have h := quadratic_le_exp_of_nonneg (x := s^2/y) (by positivity)
  have hx : 0 < s^2/y := by positivity
  have h1 : (s^2/y)^2/2 ≤ exp (s^2/y) := by linarith
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have : s^2/y^2*s^2 = (s^2/y)^2 := by field_simp
  rw [this]; linarith

theorem d_le_linear {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) : d s y ≤ 6*y/s^4 := by
  unfold d; split_ifs with hy
  swap
  · positivity
  have hx : 0 < s^2/y := by positivity
  have h1 : (s^2/y)^3/6 ≤ exp (s^2/y) := by
    have := pow_div_factorial_le_exp (s^2/y) hx.le 3
    simpa [Nat.factorial] using this
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have : s^2/y^2*s^4 = 6*y*((s^2/y)^3/6) := by field_simp
  rw [this]; gcongr

theorem d_continuousOn : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨s, y⟩ ⟨hs, -⟩
  have hs : 0 < s := hs
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have : (fun _ => (0:ℝ)) =ᶠ[𝓝 (s,y)] fun p : ℝ × ℝ => d p.1 p.2 := by
      filter_upwards [(continuous_snd.tendsto (s,y)).eventually (gt_mem_nhds hy)] with p hp
      exact (d_of_nonpos _ hp.le).symm
    exact continuousAt_const.congr this
  · have h0 : d s 0 = 0 := d_of_nonpos _ le_rfl
    have hc : ContinuousAt (fun p : ℝ × ℝ => 6*|p.2|/p.1^4) (s,0) := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have hc' : Tendsto (fun p : ℝ × ℝ => 6*|p.2|/p.1^4) (𝓝 (s,0)) (𝓝 0) := by
      simpa using hc.tendsto
    change Tendsto _ _ (𝓝 (d s 0))
    rw [h0]
    refine squeeze_zero' (Eventually.of_forall fun p => d_nonneg _ _) ?_ hc'
    filter_upwards [(continuous_fst.tendsto (s,(0:ℝ))).eventually (lt_mem_nhds hs)] with p hp
    have hp : 0 < p.1 := hp
    rcases le_total p.2 0 with h | h
    · rw [d_of_nonpos _ h]; positivity
    · rw [abs_of_nonneg h]; exact d_le_linear hp h
  · have : (fun p : ℝ × ℝ => p.1^2/p.2^2*exp (-p.1^2/p.2)) =ᶠ[𝓝 (s,y)]
        fun p : ℝ × ℝ => d p.1 p.2 := by
      filter_upwards [(continuous_snd.tendsto (s,y)).eventually (lt_mem_nhds hy)] with p hp
      exact (ite_eq_left hp).symm
    refine ContinuousAt.congr ?_ this
    have hy' : y ≠ 0 := hy.ne'
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)) ?_
    exact continuous_exp.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop) hy')

/-- Projection to [0,1]; only values of tests in [0,1] are ever used. -/
def clip (v : ℝ) : ℝ := max 0 (min v 1)

theorem clip_continuous : Continuous clip := by unfold clip; fun_prop
theorem clip_mem (v : ℝ) : clip v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
theorem clip_eq {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : clip v = v := by
  unfold clip; rw [min_eq_left hv.2, max_eq_right hv.1]

/-- Limiting density with a test inserted. -/
def dens (ψ : ℝ × ℝ → ℝ) (s v : ℝ) : ℝ := ψ (s, clip v) * d s v * d s (1-v)

theorem dens_continuousOn {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ => dens ψ p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold dens
  refine ContinuousOn.mul (ContinuousOn.mul ?_ d_continuousOn) ?_
  · exact hψ.comp (f := fun p : ℝ × ℝ => (p.1, clip p.2))
      (by have := clip_continuous; fun_prop) fun p hp => ⟨hp.1, clip_mem _⟩
  · exact d_continuousOn.comp (f := fun p : ℝ × ℝ => (p.1, 1-p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, mem_univ _⟩

theorem dens_continuous {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) {s : ℝ}
    (hs : 0 < s) : Continuous (dens ψ s) := by
  rw [← continuousOn_univ]
  exact (dens_continuousOn hψ).comp (f := fun v : ℝ => (s, v)) (by fun_prop)
    fun v _ => ⟨hs, mem_univ _⟩

theorem dens_nonpos (ψ : ℝ × ℝ → ℝ) (s : ℝ) {v : ℝ} (hv : v ≤ 0) : dens ψ s v = 0 := by
  simp [dens, d_of_nonpos s hv]
theorem dens_ge_one (ψ : ℝ × ℝ → ℝ) (s : ℝ) {v : ℝ} (hv : 1 ≤ v) : dens ψ s v = 0 := by
  simp [dens, d_of_nonpos s (sub_nonpos.mpr hv)]

theorem dens_integral (ψ : ℝ × ℝ → ℝ) (s : ℝ) :
    ∫ v in Icc (0:ℝ) 1, ψ (s,v) * d s v * d s (1-v) = ∫ v in (0:ℝ)..1, dens ψ s v := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun v hv => by simp [dens, clip_eq hv]

/-- Uniform modulus on a compact rectangle, for a function continuous off s = 0. -/
theorem uniform_modulus {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Ioi 0 ×ˢ univ)) {a : ℝ}
    (ha : 0 < a) (b L w : ℝ) (hw : 0 < w) : ∃ δ : ℝ, 0 < δ ∧
      ∀ s s' y y' : ℝ, s ∈ Icc a b → s' ∈ Icc a b → y ∈ Icc (-L) L → y' ∈ Icc (-L) L →
        |s-s'| < δ → |y-y'| < δ → |F (s,y) - F (s',y')| ≤ w := by
  have hK : IsCompact (Icc a b ×ˢ Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous (hF.mono fun p hp =>
    ⟨lt_of_lt_of_le ha hp.1.1, mem_univ _⟩)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu w hw
  refine ⟨δ, hδ, fun s s' y y' h1 h2 h3 h4 h5 h6 => ?_⟩
  have := h (s,y) ⟨h1,h3⟩ (s',y') ⟨h2,h4⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h5 h6)
  rw [Real.dist_eq] at this
  exact this.le

theorem mass_continuousOn {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) :
    ContinuousOn (fun s => ∫ v in (0:ℝ)..1, dens ψ s v) (Ioi 0) := by
  intro s hs
  have hs : 0 < s := hs
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro e he
  obtain ⟨δ, hδ, h⟩ := uniform_modulus (dens_continuousOn hψ) (half_pos hs) (2*s) 1 (e/2)
    (half_pos he)
  refine ⟨min δ (s/2), by positivity, fun {t} ht => ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have h1 := ht.trans_le (min_le_left _ _)
  have h2 := abs_lt.mp (ht.trans_le (min_le_right _ _))
  have ht0 : 0 < t := by linarith
  rw [← intervalIntegral.integral_sub ((dens_continuous hψ ht0).intervalIntegrable _ _)
    ((dens_continuous hψ hs).intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun v => dens ψ t v - dens ψ s v) (C := e/2) fun v hv => by
      rw [uIoc_of_le zero_le_one] at hv
      have hm : v ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
      exact h t s v v ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hm hm h1 (by simpa)
  rw [Real.norm_eq_abs] at this
  norm_num at this
  linarith

/-- Left Riemann sums with an explicit modulus. -/
theorem riemann {G : ℝ → ℝ} (hG : Continuous G) {h w : ℝ} (hh : 0 ≤ h) (x : ℝ) (N : ℕ)
    (hw : ∀ i < N, ∀ t ∈ Icc (x+i*h) (x+i*h+h), |G (x+i*h) - G t| ≤ w) :
    |(∑ i ∈ Finset.range N, h * G (x+i*h)) - ∫ t in x..(x+N*h), G t| ≤ N*(h*w) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih fun i hi => hw i (hi.trans N.lt_succ_self)
    have e : x + ((N+1:ℕ):ℝ)*h = x+N*h+h := by push_cast; ring
    rw [Finset.sum_range_succ, e, ← intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable x (x+N*h)) (hG.intervalIntegrable _ _)]
    have h2 : |h*G (x+N*h) - ∫ t in (x+N*h)..(x+N*h+h), G t| ≤ h*w := by
      have e2 : h*G (x+N*h) - ∫ t in (x+N*h)..(x+N*h+h), G t =
          ∫ t in (x+N*h)..(x+N*h+h), (G (x+N*h) - G t) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hG.intervalIntegrable _ _)]
        simp
      rw [e2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x+N*h) (b := x+N*h+h)
        (f := fun t => G (x+N*h) - G t) (C := w) fun t ht => by
          rw [uIoc_of_le (by linarith)] at ht
          exact hw N N.lt_succ_self t ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at this
      linarith
    push_cast
    calc _ = |((∑ i ∈ Finset.range N, h * G (x+i*h)) - ∫ t in x..(x+N*h), G t) +
          (h*G (x+N*h) - ∫ t in (x+N*h)..(x+N*h+h), G t)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- Sum over one parity class of the lattice of mesh 1/(2n). -/
theorem riemann_parity {G : ℝ → ℝ} (hG : Continuous G) (h0 : ∀ v ≤ 0, G v = 0)
    (h1 : ∀ v, 1 ≤ v → G v = 0) {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ 1) {w : ℝ}
    (hw : ∀ s t, s ∈ Icc (-3:ℝ) 3 → t ∈ Icc (-3:ℝ) 3 → |s-t| ≤ 1/n → |G s - G t| ≤ w) :
    |(∑ i ∈ Finset.range (n+1), 1/(n:ℝ) * G (((2*i+r:ℕ):ℝ)/(2*n))) - ∫ t in (0:ℝ)..1, G t|
      ≤ 3*w := by
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hi1 : 1/(n:ℝ) ≤ 1 := by rw [div_le_one hnp]; exact hn0
  have hip : 0 < 1/(n:ℝ) := by positivity
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hw 0 0 (by norm_num) (by norm_num) (by simp))
  set x : ℝ := r/(2*n) with hx
  have hr' : (r:ℝ) ≤ 1 := by exact_mod_cast hr
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1/n := by
    rw [hx, div_le_div_iff₀ (by positivity) hnp]; nlinarith
  have e : ∀ i : ℕ, ((2*i+r:ℕ):ℝ)/(2*n) = x+i*(1/n) := by
    intro i; rw [hx]; push_cast; field_simp; ring
  simp_rw [e]
  have hend : (n+1:ℕ)*(1/(n:ℝ)) = 1+1/n := by push_cast; field_simp
  have hR := riemann hG hip.le x (n+1) (w := w) fun i hi t ht => by
    have hi' : (i:ℝ)*(1/n) ≤ 1 := by
      rw [mul_one_div, div_le_one hnp]; exact_mod_cast Nat.lt_succ_iff.mp hi
    have hi0 : 0 ≤ (i:ℝ)*(1/n) := by positivity
    refine hw _ _ ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  rw [hend] at hR
  have hI := fun p q => hG.intervalIntegrable (μ := volume) p q
  have a1 : ∫ t in (1:ℝ)..(x+(1+1/n)), G t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le (by linarith)] at ht; exact h1 t ht.1
  have a2 : |∫ t in (0:ℝ)..x, G t| ≤ w := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (f := G) (C := w) fun t ht => by
        rw [uIoc_of_le hx0] at ht
        have := hw t 0 ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num) (by
          rw [sub_zero, abs_of_pos ht.1]; linarith [ht.2])
        rwa [h0 0 le_rfl, sub_zero] at this
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx0] at this
    nlinarith
  have a3 : ∫ t in (0:ℝ)..1, G t = (∫ t in (0:ℝ)..x, G t) + ∫ t in x..(x+(1+1/n)), G t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hI 0 1) (hI 1 (x+(1+1/n))), a1,
      add_zero]
  have a4 : ((n+1:ℕ):ℝ)*(1/n*w) ≤ 2*w := by
    rw [← mul_assoc, hend]; nlinarith
  rw [a3]
  calc _ = |((∑ i ∈ Finset.range (n+1), 1/(n:ℝ) * G (x+i*(1/n))) -
        ∫ t in x..(x+(1+1/n)), G t) - ∫ t in (0:ℝ)..x, G t| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)
end CriticalFK.P85
