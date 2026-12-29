import CriticalFK.P539Volume
import CriticalFK.P539Density
import CriticalFK.P539Correct
import CriticalFK.P705Companion

/-! P539: the law of the ordinary maps of another perimeter as a density over the maps of the first perimeter, and the
limit of these densities. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

/-- Quotient of the two perimeter densities, as a function of the blue length in the unit of perimeter. -/
def quot (t u : ℝ) : ℝ := t * Real.exp (-(t * u) - (t * u)⁻¹ + (u + u⁻¹))

def dens (t : ℝ) (v : Reading) : ℝ≥0∞ := ENNReal.ofReal (quot t v.2.2.2)

theorem quot_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < quot t u := mul_pos ht (Real.exp_pos _)

theorem quot_measurable (t : ℝ) : Measurable (quot t) := by
  unfold quot; fun_prop

theorem dens_measurable (t : ℝ) : Measurable (dens t) :=
  ENNReal.measurable_ofReal.comp ((quot_measurable t).comp measurable_snd.snd.snd)

theorem dens_continuous {t : ℝ} (ht : 0 < t) {v : Reading} (hv : 0 < v.2.2.2) : ContinuousAt (dens t) v := by
  have h1 : ContinuousAt (quot t) v.2.2.2 := by
    unfold quot
    have : v.2.2.2 ≠ 0 := hv.ne'
    have h2 : t * v.2.2.2 ≠ 0 := (mul_pos ht hv).ne'
    fun_prop (disch := assumption)
  exact ENNReal.continuous_ofReal.continuousAt.comp (h1.comp (f := fun v : Reading => v.2.2.2)
    continuous_snd.snd.snd.continuousAt)

theorem perimeterDensity_quot {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) {k : ℕ} (hk : 0 < k) :
    perimeterDensity Q k = perimeterDensity P k * quot (P / Q) (k / P) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [perimeterDensity, perimeterDensity, ite_eq_left ⟨hQ, hk⟩, ite_eq_left ⟨hP, hk⟩, quot]
  have e : P / Q * (k / P) = k / Q := by field_simp
  rw [e, inv_div, inv_div, show Real.exp (-((k : ℝ) / P) - P / k) / P * (P / Q * Real.exp (-(k / Q) - Q / k + (k / P + P / k)))
    = (Real.exp (-((k : ℝ) / P) - P / k) * Real.exp (-(k / Q) - Q / k + (k / P + P / k))) / Q by field_simp, ← Real.exp_add]
  congr 2; ring

theorem palmWeight_quot {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (z : PalmSample) :
    palmWeight Q z = palmWeight P z * dens (P / Q) (read P z) := by
  unfold palmWeight
  split_ifs with h
  · rw [dens, ← ENNReal.ofReal_mul' (quot_pos (div_pos hP hQ) _).le, perimeterDensity_quot hP hQ h.2.1]
    congr 1
    change _ = _ * quot (P / Q) ((palmBlue z : ℝ) / P)
    ring
  · simp

theorem ordinaryLaw_quot {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (h : IsProbabilityMeasure (pairLaw P)) :
    ∃ c : ℝ≥0∞, ordinaryLaw Q = c • ((pairLaw P).restrict {z | OppositeEnds z}).withDensity
      (fun z => dens (P / Q) (read P z)) := by
  have hE := P514.oppositeEnds_measurableSet
  have hD : Measurable fun z => dens (P / Q) (read P z) := (dens_measurable _).comp (read_measurable P)
  set m := ∫⁻ z, palmWeight P z ∂palmSource with hm
  have h1 : m⁻¹ * m = 1 := by
    have := h.measure_univ
    rwa [pairLaw, S15.weightedPrototype, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul] at this
  have h2 : ordinaryWeight Q = {z | OppositeEnds z}.indicator (fun z => palmWeight P z * dens (P / Q) (read P z)) := by
    funext z
    simp only [ordinaryWeight, indicator, mem_ofPred_eq, palmWeight_quot hP hQ z]
  refine ⟨(∫⁻ z, ordinaryWeight Q z ∂palmSource)⁻¹ * m, ?_⟩
  have h3 : palmSource.withDensity (ordinaryWeight Q) =
      m • ((pairLaw P).restrict {z | OppositeEnds z}).withDensity (fun z => dens (P / Q) (read P z)) := by
    rw [h2, withDensity_indicator hE, pairLaw, S15.weightedPrototype, Measure.restrict_smul, withDensity_smul_measure,
      smul_smul, mul_comm m, h1, one_smul, restrict_withDensity hE]
    exact withDensity_mul _ (P659.palmWeight_measurable P) hD
  rw [ordinaryLaw, S15.weightedPrototype, h3, smul_smul]

/-- The densities of the ordinary maps of perimeters P' over the free maps of perimeters P, and their limit. -/
theorem weights {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : ℕ → Ω → PalmSample}
    {P P' : ℕ → ℝ} (hP : ∀ n, 0 < P n) (hP' : ∀ n, 0 < P' n) (hx : ∀ n, Measurable (x n) ∧ μ.map (x n) = pairLaw (P n))
    (hy : ∀ n, Measurable (y n) ∧ μ.map (y n) = pairLaw (P' n)) (hO : ∀ n, IsProbabilityMeasure (ordinaryLaw (P' n)))
    {t : ℝ} (ht : 0 < t) (hPt : ∀ᶠ n in atTop, P n / P' n = t)
    {A : Set Ω} (hA : MeasurableSet A) (hA0 : μ A ≠ 0)
    (hxA : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (OppositeEnds (x n ω) ↔ ω ∈ A))
    (hyA : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (OppositeEnds (y n ω) ↔ ω ∈ A))
    {r r' : Ω → Reading} (hrm : Measurable r) (hrm' : Measurable r')
    (hxr : ∀ᵐ ω ∂μ, Tendsto (fun n => read (P n) (x n ω)) atTop (𝓝 (r ω)))
    (hyr : ∀ᵐ ω ∂μ, Tendsto (fun n => read (P n) (y n ω)) atTop (𝓝 (r' ω)))
    (hr0 : ∀ᵐ ω ∂μ, 0 < (r ω).2.2.2) (hr0' : ∀ᵐ ω ∂μ, 0 < (r' ω).2.2.2) :
    ∃ (d : ℕ → Ω → ℝ≥0∞) (w : Reading → ℝ≥0∞), (∀ n, Measurable (d n)) ∧ (∀ n, ∫⁻ ω, d n ω ∂μ = 1) ∧
      (∀ n, ordinaryLaw (P' n) = (μ.withDensity (d n)).map (x n)) ∧ Measurable w ∧ ∫⁻ ω in A, w (r ω) ∂μ = 1 ∧
      Tendsto (fun n => ∫⁻ ω, (A.indicator (fun ω => w (r ω)) ω - d n ω) ∂μ) atTop (𝓝 0) ∧
      ((μ.restrict A).withDensity (fun ω => w (r ω))).map r = (μ A)⁻¹ • (μ.restrict A).map r' := by
  have hE := P514.oppositeEnds_measurableSet
  have hp (n) : IsProbabilityMeasure (pairLaw (P n)) := (hx n).2 ▸ (Measure.isProbabilityMeasure_map_iff (hx n).1.aemeasurable).2 ‹_›
  have hp' (n) : IsProbabilityMeasure (pairLaw (P' n)) := (hy n).2 ▸ (Measure.isProbabilityMeasure_map_iff (hy n).1.aemeasurable).2 ‹_›
  choose c hc using fun n => ordinaryLaw_quot (hP n) (hP' n) (hp n)
  choose c' hc' using fun n => P705.ordinaryLaw_conditioned (P' n) (hp' n)
  let f : ℕ → PalmSample → ℝ≥0∞ := fun n z => c n * dens (P n / P' n) (read (P n) z)
  have hf (n) : Measurable (f n) := ((dens_measurable _).comp (read_measurable (P n))).const_mul _
  let d : ℕ → Ω → ℝ≥0∞ := fun n => (x n ⁻¹' {z | OppositeEnds z}).indicator fun ω => f n (x n ω)
  have hd (n) : Measurable (d n) := ((hf n).comp (hx n).1).indicator ((hx n).1 hE)
  have hl (n) : ordinaryLaw (P' n) = (μ.withDensity (d n)).map (x n) := by
    have e : d n = fun ω => {z | OppositeEnds z}.indicator (f n) (x n ω) := rfl
    rw [e, ← withDensity_map_eq (hx n).1 ((hf n).indicator hE), (hx n).2, withDensity_indicator hE, hc n]
    exact (withDensity_smul (c n) ((dens_measurable _).comp (read_measurable (P n)))).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hPt
  have hs {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n in atTop, p (n + N) := (tendsto_add_atTop_nat N).eventually h
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := density_limit (P := μ) (x := fun n => x (n + N)) (y := fun n => y (n + N))
    (fun n => (hx _).1) (fun n => (hy _).1) (ν := fun n => ordinaryLaw (P' (n + N))) (fun n => hO _) hE
    (read := fun n => read (P (n + N))) (fun n => read_measurable _) (dens_measurable t) (fun v => ENNReal.ofReal_ne_top)
    (c := fun n => c (n + N)) (c' := fun n => c' (n + N))
    (fun n => by rw [(hx _).2, ← hN (n + N) (Nat.le_add_left _ _)]; exact hc _)
    (fun n => by rw [(hy _).2]; exact hc' _) hA hA0 (hxA.mono fun ω h => hs h) (hyA.mono fun ω h => hs h) hrm hrm'
    (hxr.mono fun ω h _ => h.comp (tendsto_add_atTop_nat N)) (hyr.mono fun ω h _ => h.comp (tendsto_add_atTop_nat N))
    (hr0.mono fun ω h _ => ⟨dens_continuous ht h, (ENNReal.ofReal_pos.2 (quot_pos ht _)).ne'⟩)
    (hr0'.mono fun ω h _ => dens_continuous ht h)
  refine ⟨d, fun v => C * dens t v, hd, fun n => ?_, hl, (dens_measurable t).const_mul C, h3, ?_, h5⟩
  · have := (hO n).measure_univ
    rwa [hl n, Measure.map_apply (hx n).1 MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at this
  · refine (tendsto_add_atTop_iff_nat N).1 (h4.congr fun n => ?_)
    refine lintegral_congr fun ω => ?_
    simp only [d, f, hN (n + N) (Nat.le_add_left _ _)]

/-- The unit of area for two perimeters with a fixed quotient. -/
theorem areaUnit_quot {P P' : ℕ → ℝ} (hP : Tendsto P atTop atTop) {t : ℝ} (ht : 0 < t)
    (hPt : ∀ᶠ n in atTop, P n / P' n = t) : Tendsto (fun n => pairAreaUnit (P n) / pairAreaUnit (P' n)) atTop
      (𝓝 (Real.exp (2 * -Real.log t))) := by
  have h1 : Tendsto (fun n => Real.log (P n)) atTop atTop := Real.tendsto_log_atTop.comp hP
  have h2 : Tendsto (fun n => 1 - Real.log t / Real.log (P n)) atTop (𝓝 1) := by
    simpa using (h1.const_div_atTop (Real.log t)).const_sub 1
  have h3 : Tendsto (fun n => ((1 - Real.log t / Real.log (P n))⁻¹) ^ 2 * (t⁻¹) ^ 2) atTop (𝓝 (Real.exp (2 * -Real.log t))) := by
    have := ((h2.inv₀ one_ne_zero).pow 2).mul_const ((t⁻¹) ^ 2)
    have e : (t⁻¹) ^ 2 = Real.exp (2 * -Real.log t) := by
      rw [two_mul, Real.exp_add, Real.exp_neg, Real.exp_log ht, sq]
    rw [inv_one, one_pow, one_mul] at this
    rwa [← e]
  refine h3.congr' ?_
  filter_upwards [hPt, h1.eventually_gt_atTop (max 0 (Real.log t)), hP.eventually_gt_atTop 0] with n h4 h5 h6
  have h7 : P' n = P n / t := by
    have : P' n ≠ 0 := fun h => ht.ne' (by rw [← h4, h, div_zero])
    rw [← h4]; field_simp
  have h8 : Real.log (P' n) = Real.log (P n) - Real.log t := by rw [h7, Real.log_div h6.ne' ht.ne']
  have h9 : Real.log (P n) ≠ 0 := ((le_max_left _ _).trans_lt h5).ne'
  have h10 : Real.log (P n) - Real.log t ≠ 0 := (sub_pos.2 ((le_max_right _ _).trans_lt h5)).ne'
  have h11 : (1 - Real.log t / Real.log (P n))⁻¹ = Real.log (P n) / (Real.log (P n) - Real.log t) := by
    rw [← inv_div]; field_simp
  rw [h11, pairAreaUnit, pairAreaUnit, h8, h7]
  have := Real.pi_pos.ne'
  field_simp

end CriticalFK.P539
