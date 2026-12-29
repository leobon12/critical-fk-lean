import CriticalFK.P52Densities

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2

theorem positive_weight_error {x y e w B E η : ℝ}
    (hx : 0 ≤ x) (he : 0 ≤ e) (heE : e ≤ E) (hB : 0 ≤ B)
    (hy : |y| ≤ B) (hw : |e - w| ≤ η / 2)
    (hb : E * B ≤ η / 2 * x) :
    |max 0 (x - y) * e - w * x| ≤ η * x := by
  have hm : |max 0 (x - y) - x| ≤ B := by
    have ht := abs_max_sub_max_le_abs (x - y) x (0 : ℝ)
    rw [max_comm (x - y) 0, max_eq_left hx] at ht
    exact ht.trans (by simpa only [sub_sub_cancel_left, abs_neg] using hy)
  calc |max 0 (x - y) * e - w * x| =
        |(max 0 (x - y) - x) * e + (e - w) * x| := by congr 1; ring
    _ ≤ |max 0 (x - y) - x| * e + |e - w| * x := by
      simpa only [abs_mul, abs_of_nonneg he, abs_of_nonneg hx] using
        abs_add_le ((max 0 (x - y) - x) * e) ((e - w) * x)
    _ ≤ B * E + (η / 2) * x := add_le_add
      (mul_le_mul hm heE he hB) (mul_le_mul_of_nonneg_right hw hx)
    _ ≤ η * x := by nlinarith

theorem additiveDensity_add {U : Window} {h : Fld U}
    (H : CirclePatch h (points U)) {u : ℂ → ℝ} (hu : ContinuousOn u (points U))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      additiveDensity (h + regular U u) ε z =
        Real.exp (2 * Real.circleAverage u z ε) * additiveDensity h ε z := by
  filter_upwards [P42.circle_add H hu hK hKU] with ε he z hz
  dsimp only [additiveDensity]
  rw [he z hz, mul_add, Real.exp_add]
  ring

theorem average_exp_close {U : Window} {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      |Real.exp (2 * Real.circleAverage u z ε) - Real.exp (2 * u z)| ≤ η := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
  obtain ⟨δ, hδ, hd⟩ := exp_near 2 M hη
  filter_upwards [average_small hu hK hKU hδ] with ε he z hz
  exact hd _ _ (hM z hz) (he z hz)

theorem scaled_additive_near {U : Window} {h : Fld U}
    (H : CirclePatch h (points U)) {u : ℂ → ℝ} (hu : ContinuousOn u (points U))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (k : ℕ → ℝ)
    (hk : ∀ n, 0 ≤ k n) : Near (points U) (fun z => Real.exp (2 * u z)) volume
      (fun n => densityMeasure U (fun z => k n * additiveDensity h (a n) z))
      (fun n => densityMeasure U (fun z => k n * additiveDensity (h + regular U u) (a n) z)) := by
  intro K hK hKU η hη
  filter_upwards [ha.eventually (additiveDensity_add H hu hK hKU),
    ha.eventually (average_exp_close hu hK hKU hη)] with n hn he
  let D := fun z => k n * additiveDensity h (a n) z
  let D' := fun z => k n * additiveDensity (h + regular U u) (a n) z
  have hm (g : Fld U) : Measurable (fun z => k n * additiveDensity g (a n) z) := by
    have ht := ((measurable_additiveDensity U (a n)).comp
      (show Measurable (fun z : ℂ => (g, z)) from measurable_const.prodMk measurable_id)).const_mul (k n)
    simpa only [Function.comp_def] using ht
  refine ⟨D, D', hm _, hm _, fun z => mul_nonneg (hk n) (additiveDensity_nonneg _ _ _),
    fun z => mul_nonneg (hk n) (additiveDensity_nonneg _ _ _),
    densityMeasure_restrict hK.measurableSet hKU _,
    densityMeasure_restrict hK.measurableSet hKU _, ae_of_all _ fun z hz => ?_⟩
  dsimp only [D, D']
  rw [hn z hz]
  have eq : k n * (Real.exp (2 * Real.circleAverage u z (a n)) * additiveDensity h (a n) z) -
      Real.exp (2 * u z) * (k n * additiveDensity h (a n) z) =
      (Real.exp (2 * Real.circleAverage u z (a n)) - Real.exp (2 * u z)) *
        (k n * additiveDensity h (a n) z) := by ring
  rw [eq, abs_mul, abs_of_nonneg (mul_nonneg (hk n) (additiveDensity_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_right (he z hz) (mul_nonneg (hk n) (additiveDensity_nonneg _ _ _))

theorem positive_near {U : Window} {h : Fld U}
    (H : CirclePatch h (points U)) (HC : CircleCeiling h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U))
    {a k : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (hk : Tendsto k atTop atTop) :
    Near (points U) (fun z => Real.exp (2 * u z)) volume
      (fun n => densityMeasure U (positiveDensity h (a n) (k n)))
      (fun n => densityMeasure U (positiveDensity (h + regular U u) (a n) (k n))) := by
  intro K hK hKU η hη
  obtain ⟨C, hC⟩ := HC K hK hKU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
  let B := |M| + 1
  let E := Real.exp (2 * B)
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hrat : 0 < 2 * E * B / η := by positivity
  filter_upwards [ha.eventually hC,
    ha.eventually (P42.circle_add H hu hK hKU),
    ha.eventually (additiveDensity_add H hu hK hKU),
    ha.eventually (average_small hu hK hKU (by norm_num : (0 : ℝ) < 1)),
    ha.eventually (average_exp_close hu hK hKU (half_pos hη)),
    hk.eventually (eventually_ge_atTop (C + 2 * E * B / η))] with n hc hq ha' hav he hkn
  have hm (g : Fld U) : Measurable (positiveDensity g (a n) (k n)) := by
    simpa only [Function.comp_def] using (measurable_positiveDensity U (a n) (k n)).comp
      (show Measurable (fun z : ℂ => (g, z)) from measurable_const.prodMk measurable_id)
  refine ⟨positiveDensity h (a n) (k n), positiveDensity (h + regular U u) (a n) (k n),
    hm _, hm _, positiveDensity_nonneg _ _ _, positiveDensity_nonneg _ _ _,
    densityMeasure_restrict hK.measurableSet hKU _,
    densityMeasure_restrict hK.measurableSet hKU _, ae_of_all _ fun z hz => ?_⟩
  let x := k n + 2 * Real.log (1 / a n) - quantumCircle h z (a n)
  let y := Real.circleAverage u z (a n)
  have hx : 2 * E * B / η ≤ x := by dsimp [x]; linarith [hc z hz]
  have hx0 : 0 ≤ x := hrat.le.trans hx
  have hy : |y| ≤ B := by
    have ht := abs_add_le (y - u z) (u z)
    rw [sub_add_cancel] at ht
    have hm' : |u z| ≤ M := by simpa only [Real.norm_eq_abs] using hM z hz
    exact ht.trans (by dsimp [y, B]; linarith [hav z hz, hm', le_abs_self M])
  have hey : Real.exp (2 * y) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self y).trans hy) (by norm_num))
  have hb : E * B ≤ η / 2 * x := by
    have ht := (div_le_iff₀ hη).mp hx
    nlinarith
  have hbound := positive_weight_error hx0 (Real.exp_nonneg _) hey hB.le hy (he z hz) hb
  have ht := mul_le_mul_of_nonneg_right hbound (additiveDensity_nonneg h (a n) z)
  dsimp only [positiveDensity]
  rw [hq z hz, ha' z hz]
  simp only [sub_add_eq_sub_sub]
  change |max 0 (x - y) * (Real.exp (2 * y) * additiveDensity h (a n) z) -
    Real.exp (2 * u z) * (max 0 x * additiveDensity h (a n) z)| ≤
      η * (max 0 x * additiveDensity h (a n) z)
  rw [max_eq_right hx0]
  have heq : max 0 (x - y) * (Real.exp (2 * y) * additiveDensity h (a n) z) -
      Real.exp (2 * u z) * (x * additiveDensity h (a n) z) =
      (max 0 (x - y) * Real.exp (2 * y) - Real.exp (2 * u z) * x) *
        additiveDensity h (a n) z := by ring
  rw [heq, abs_mul, abs_of_nonneg (additiveDensity_nonneg _ _ _)]
  simpa only [mul_assoc] using ht

#print axioms positive_near
end CriticalFK.P52
