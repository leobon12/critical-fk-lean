import CriticalFK.P605Plan
import CriticalFK.P54EndChart

/-! Measurable postprocessing contracts the bounded-test distance. Only the measurability of
`cutTest a` for each fixed `a` is needed: the outer integral is monotone without it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P789
open S49 P605

theorem mem_core {K : ℝ} {z : ℂ} : z ∈ points (coreWin K) ↔ z ≠ 0 ∧ ‖z‖ < Real.exp K := by
  have ho : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} :=
    isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  change z ∈ interior {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} ↔ _
  rw [ho.interior_eq]; rfl

/-- An inward dilation maps the core into itself. -/
theorem conf_zoom (K : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Conf (fun z => (Real.exp (-s) : ℂ) * z) (coreWin K) (coreWin K) := by
  have h0 : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine P54.conf_mul h0 fun z hz => ?_
  obtain ⟨hz0, hz1⟩ := mem_core.1 hz
  refine mem_core.2 ⟨mul_ne_zero h0 hz0, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact (mul_le_of_le_one_left (norm_nonneg z) h1).trans_lt hz1

/-- The zoom is jointly measurable in the field and a time cut off at 0. -/
theorem measurable_zoom (K : ℝ) :
    Measurable fun q : Fld (coreWin K) × ℝ => zoom K (max q.2 0) q.1 :=
  S05M6.measurable_chg_family (Ω := ℝ) (U := coreWin K) (V := coreWin K)
    (F := fun s z => (Real.exp (-(max s 0)) : ℂ) * z) 0
    (fun s => conf_zoom K (le_max_right s 0)) fun z _ => by fun_prop

theorem measurable_paint (K : ℝ) (w : Rad) (h : ℝ) : Measurable (paint K w h) :=
  measurable_const.prodMk (LQGMetric.measurable_distOn_iff.2 fun φ =>
    (LQGMetric.measurable_distOn_apply φ).add_const _)

/-- The cutoff in abstract form: `Z s` needs to be jointly measurable only for `s ≥ 0`. -/
theorem measurable_cut {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : A → Prop} (hp : MeasurableSet {q | p q}) {T : A → ℝ} (hT : Measurable T)
    (h0 : ∀ q, p q → 0 ≤ T q) {g : A → X} (hg : Measurable g) {Z : ℝ → X → X}
    (hZ : Measurable fun q : X × ℝ => Z (max q.2 0) q.1) {P : X → Y} (hP : Measurable P)
    {F : Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q => if p q then F (P (Z (T q) (g q))) else 0 := by
  have h1 : Measurable fun q => F (P (Z (max (T q) 0) (g q))) :=
    hF.comp (hP.comp (hZ.comp (hg.prodMk hT)))
  have he : (fun q => if p q then F (P (Z (T q) (g q))) else 0) =
      fun q => if p q then F (P (Z (max (T q) 0) (g q))) else 0 := by
    funext q
    by_cases h : p q
    · rw [if_pos h, if_pos h, max_eq_left (h0 q h)]
    · rw [if_neg h, if_neg h]
  rw [he]
  exact Measurable.ite hp h1 measurable_const

theorem measurable_time (l R : ℝ) {b : Collar → ℝ} (hb : Measurable b) (a : Rad × ℝ) :
    Measurable fun c : Collar => lastTime a.1 (a.2 - edge b l c) - R := by
  have he : Measurable fun c : Collar => a.2 - edge b l c :=
    measurable_const.sub (measurable_const.sub hb)
  exact (measurable_lastTime.comp (measurable_const.prodMk he)).sub_const R

theorem measurableSet_good_right (l R : ℝ) {b : Collar → ℝ} (hb : Measurable b) (a : Rad × ℝ) :
    MeasurableSet {c : Collar | good b l R a c} :=
  measurable_prodMk_left (measurableSet_good b hb l R)

theorem measurable_cutTest (K l R : ℝ) {b : Collar → ℝ} (hb : Measurable b)
    {F : ℝ × Fld (coreWin K) → ℝ≥0∞} (hF : Measurable F) (a : Rad × ℝ) :
    Measurable (cutTest K l R b F a) :=
  measurable_cut (A := Collar × Fld (coreWin K)) (p := fun q => good b l R a q.1)
    (T := fun q => lastTime a.1 (a.2 - edge b l q.1) - R) (g := Prod.snd) (Z := zoom K)
    (P := paint K a.1 a.2) (F := F)
    (measurable_fst (measurableSet_good_right l R hb a))
    ((measurable_time l R hb a).comp measurable_fst)
    (fun _ h => sub_nonneg.2 h.2.le) measurable_snd (measurable_zoom K)
    (measurable_paint K a.1 a.2) hF

theorem cutTest_le (K l R : ℝ) (b : Collar → ℝ) {F : ℝ × Fld (coreWin K) → ℝ≥0∞}
    (hF : ∀ x, F x ≤ 1) (a : Rad × ℝ) (q : Collar × Fld (coreWin K)) :
    cutTest K l R b F a q ≤ 1 := by
  unfold cutTest
  split_ifs
  · exact hF _
  · exact zero_le

theorem radHeight_univ (m : ℝ) : radHeight m univ = ENNReal.ofReal (2 * m) := by
  rw [radHeight, ← univ_prod_univ, Measure.prod_prod]
  simp only [measure_univ, one_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  congr 1; ring

/-- One side of the contraction. -/
theorem integral_le {A : Type*} [MeasurableSpace A] {m δ : ℝ} (hm : 0 < m)
    {μ ν : Measure A} {f : Rad × ℝ → A → ℝ≥0∞}
    (h : ∀ a, ∫⁻ q, f a q ∂μ ≤ ∫⁻ q, f a q ∂ν + ENNReal.ofReal δ) :
    2 * ∫⁻ a, ∫⁻ q, f a q ∂μ ∂radHeight m ≤
      2 * ∫⁻ a, ∫⁻ q, f a q ∂ν ∂radHeight m + ENNReal.ofReal (4 * m * δ) := by
  have he : 2 * (ENNReal.ofReal δ * radHeight m univ) = ENNReal.ofReal (4 * m * δ) := by
    rw [radHeight_univ, mul_comm (ENNReal.ofReal δ), ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc
    _ ≤ 2 * ∫⁻ a, (∫⁻ q, f a q ∂ν + ENNReal.ofReal δ) ∂radHeight m := by
      gcongr with a; exact h a
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, mul_add, he]

theorem Gap5_of : P605.Gap5 := by
  intro b hb K m l R δ _ hm _ _ _ hT F hF hF1
  have h a := hT _ (measurable_cutTest K l R hb hF a) (cutTest_le K l R b hF1 a)
  exact ⟨integral_le hm fun a => (h a).1, integral_le hm fun a => (h a).2⟩

end CriticalFK.P789
