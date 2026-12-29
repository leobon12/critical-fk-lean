import CriticalFK.P94Mean
import CriticalFK.P94DiskTail
import CriticalFK.P59Remainder
import CriticalFK.P42Subcritical

/-! The normalized near-critical mass has a tail of every order below one, uniformly in the
parameter: the ceiling at level `log t / c` costs a power of `t`, and on it the mean is only
logarithmic. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P94
open S31 P58

lemma killedAdd_nonneg {U : Window} {K : Set ℂ} {f : C(ℂ, ℝ)} (hf : NonnegTest K f)
    (b a δ T : ℝ) (h : Fld U) : 0 ≤ killedAdd b a δ T f h := by
  apply integral_nonneg
  intro x
  apply mul_nonneg (hf.2 x)
  dsimp only
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

lemma killedAdd_of_ceiling {U : Window} {K : Set ℂ} {f : C(ℂ, ℝ)} (hf : NonnegTest K f)
    {b a : ℝ} (δ T : ℝ) {h : Fld U} (hh : h ∈ ceiling K a b) :
    killedAdd b a δ T f h = addMass δ T f h := by
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ K
  · have : aliveEvent b a T h x := fun s hs => by
      have := hh x hx s hs.1
      unfold deficit
      linarith
    simp only [this, ite_true]
  · simp only [test_eq_zero hf hx, zero_mul]

/-- At a fixed level of the ceiling. -/
lemma localized_tail {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {f : C(ℂ, ℝ)} (hf : NonnegTest K f) {D : ℝ}
    (hD : ∀ b ≥ 0, ∀ T > a, ∀ δ ∈ Icc (0 : ℝ) 1,
      Integrable (killedAdd (U := S01.diskWindow z r) b a δ T f) (S01.diskLaw z r) ∧
      (∫ h, killedAdd b a δ T f h ∂S01.diskLaw z r) ≤
        D * (1 + b) * (δ + 1 / Real.sqrt (T - a)))
    {b δ t : ℝ} (hb : 0 ≤ b) (hδ : δ ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) :
    S01.diskLaw z r {h | 2 * δ * t < ∫ x, f x ∂MoT.qArea (2 - δ) h} ≤
      S01.diskLaw z r (ceiling (U := S01.diskWindow z r) K a b)ᶜ +
        ENNReal.ofReal (D * (1 + b) / t) := by
  let _ := diskLaw_probability z r
  have hdt : 0 < δ * t := mul_pos hδ.1 ht
  have hlim := (tendstoInMeasure_iff_norm.1
    (P59.addMass_subcritical_limit P42.U2_1_Subcritical_of ha hδ f hf)) (δ * t) hdt
  have hs : Tendsto (fun T : ℝ => 1 / Real.sqrt (T - a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).inv_tendsto_atTop
  have hm : Tendsto (fun T : ℝ => D * (1 + b) * (δ + 1 / Real.sqrt (T - a)) / (δ * t)) atTop
      (𝓝 (D * (1 + b) / t)) := by
    have h := ((hs.const_add δ).const_mul (D * (1 + b))).div_const (δ * t)
    have he : D * (1 + b) * (δ + 0) / (δ * t) = D * (1 + b) / t := by
      have := hδ.1.ne'
      field_simp
      ring
    rwa [he] at h
  have hsum := (tendsto_const_nhds (x := S01.diskLaw z r
    (ceiling (U := S01.diskWindow z r) K a b)ᶜ)).add ((ENNReal.tendsto_ofReal hm).add hlim)
  rw [add_zero] at hsum
  apply ge_of_tendsto hsum
  filter_upwards [eventually_gt_atTop a] with T hT
  obtain ⟨hi, hmean⟩ := hD b hb T hT δ ⟨hδ.1.le, hδ.2⟩
  have hmk : S01.diskLaw z r {h | δ * t ≤ killedAdd b a δ T f h} ≤
      ENNReal.ofReal (D * (1 + b) * (δ + 1 / Real.sqrt (T - a)) / (δ * t)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hdt, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun h =>
      killedAdd_nonneg hf b a δ T h) hi (δ * t)).trans hmean
  refine (measure_mono (t := (ceiling K a b)ᶜ ∪ ({h | δ * t ≤ killedAdd b a δ T f h} ∪
    {h | δ * t ≤ ‖addMass δ T f h - ∫ x, f x ∂MoT.qArea (2 - δ) h‖})) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans
      (add_le_add hmk le_rfl))))
  intro h hh
  by_cases hc : h ∈ ceiling K a b
  · right
    by_cases hk : δ * t ≤ killedAdd b a δ T f h
    · exact Or.inl hk
    · right
      rw [killedAdd_of_ceiling hf δ T hc, not_le] at hk
      change 2 * δ * t < _ at hh
      change δ * t ≤ ‖_ - _‖
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  · exact Or.inl hc

/-- The uniform tail of order 9/10. -/
theorem mass_tail {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {f : C(ℂ, ℝ)} (hf : NonnegTest K f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t : ℝ, 1 ≤ t →
      S01.diskLaw z r {h | 2 * δ * t < ∫ x, f x ∂MoT.qArea (2 - δ) h} ≤
        ENNReal.ofReal (C * t ^ (-(9 / 10 : ℝ))) := by
  obtain ⟨D, hD, hmean⟩ := killedAdd_mean ha hf
  obtain ⟨C, c, hC, hc, htail⟩ := ceiling_tail ha
  refine ⟨C + (D + D / c * 10), by positivity, fun δ hδ t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hl : 0 ≤ Real.log t := Real.log_nonneg ht
  refine (localized_tail ha hf hmean (b := Real.log t / c) (by positivity) hδ ht0).trans ?_
  refine (add_le_add (htail _) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.exp (-(c * (Real.log t / c))) = t⁻¹ := by
    rw [mul_div_cancel₀ _ hc.ne', Real.exp_neg, Real.exp_log ht0]
  have h2 : t⁻¹ ≤ t ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h3 : Real.log t * t⁻¹ ≤ 10 * t ^ (-(9 / 10 : ℝ)) := by
    have h4 := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 10 by norm_num)
    calc
      _ ≤ t ^ (1 / 10 : ℝ) / (1 / 10) * t⁻¹ := by gcongr
      _ = 10 * (t ^ (1 / 10 : ℝ) * t ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add ht0]; norm_num
  rw [h1]
  calc
    _ = C * t⁻¹ + (D * t⁻¹ + D / c * (Real.log t * t⁻¹)) := by field_simp
    _ ≤ C * t ^ (-(9 / 10 : ℝ)) + (D * t ^ (-(9 / 10 : ℝ)) +
        D / c * (10 * t ^ (-(9 / 10 : ℝ)))) := by gcongr
    _ = _ := by ring

end CriticalFK.P94
