import CriticalFK.P1817Window
import CriticalFK.P1817Colour
import CriticalFK.P1160Conv
import CriticalFK.P1192RootLimit

/-! P1817: the law of the mixed pair and of its dual are almost the same: one inequality between tests, with a factor which
tends to one. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1817
open I01 P539 P705

/-- The factor between the two laws, at most one. -/
def ratio (P : ℝ) (z : PalmSample) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (perimeterDensity P (palmRed z) / perimeterDensity P (palmBlue z)))

theorem perimeters_measurable {X : Type*} [MeasurableSpace X] (f : ℕ → ℕ → X) : Measurable fun z : PalmSample => f (palmBlue z) (palmRed z) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let g : ST1.F (ST4.size k) → X := fun M =>
    f (palmBlue ⟨k,(⟨M,ST1.cornerMarks _⟩,fun _ => 0),t⟩) (palmRed ⟨k,(⟨M,ST1.cornerMarks _⟩,fun _ => 0),t⟩)
  exact (measurable_of_countable g).comp ((P659.sample_class_measurable _).comp measurable_fst)

theorem ratio_measurable (P : ℝ) : Measurable (ratio P) :=
  perimeters_measurable fun k l => min 1 (ENNReal.ofReal (perimeterDensity P l / perimeterDensity P k))

/-- Off the skew pairs the weight of the dual map is at least the ratio times the weight. -/
theorem weight_ge {P : ℝ} {z : PalmSample} (hz : ¬ Skew (palmBlue z) (palmRed z)) :
    ratio P z * palmWeight P z ≤ palmWeight P (dual z) := by
  by_cases hw : palmWeight P z = 0
  · rw [hw, mul_zero]; exact zero_le
  obtain ⟨h1, h2, h3⟩ := P659.weight_support hw
  have h4 : S03.centralWindow (palmRed z) (palmBlue z) := by
    by_contra h; exact hz ⟨h3, h⟩
  set d := perimeterDensity P (palmBlue z)
  set e := perimeterDensity P (palmRed z)
  have hd : 0 ≤ d := P659.density_nonneg _ _
  have he : 0 ≤ e := P659.density_nonneg _ _
  have hc : 0 ≤ S03.normalizedZ (z.1 + 1) / (4 * (z.1 + 1) * S03.f (palmBlue z) * S03.f (palmRed z)) := by
    have := P659.normalizedZ_pos (Nat.succ_pos z.1)
    have := P659.f_pos (palmBlue z)
    have := P659.f_pos (palmRed z)
    positivity
  set C := S03.normalizedZ (z.1 + 1) / (4 * (z.1 + 1) * S03.f (palmBlue z) * S03.f (palmRed z)) with hC
  have e1 : palmWeight P z = ENNReal.ofReal (d * C) := by
    rw [palmWeight, ite_eq_left ⟨h1, h2, h3⟩, hC, mul_div_assoc]
  have hd0 : d ≠ 0 := by
    intro h; rw [e1, h] at hw; simp at hw
  by_cases hl : 0 < palmRed z
  · have e2 : palmWeight P (dual z) = ENNReal.ofReal (e * C) := by
      rw [palmWeight, dual_bit, dual_blue, dual_red, ite_eq_left ⟨h1, hl, h4⟩, hC, mul_div_assoc]
      congr 3
      change 4 * ((z.1 : ℝ) + 1) * _ * _ = _
      ring
    rw [e1, e2]
    refine (mul_le_mul' (min_le_right _ _) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change e / d * (d * C) = _
    field_simp
  · have : e = 0 := by
      change perimeterDensity P (palmRed z) = 0
      rw [perimeterDensity, ite_eq_right fun h => hl h.2]
    have h5 : ratio P z = 0 := by
      change min 1 (ENNReal.ofReal (e / d)) = 0
      rw [this]; simp
    rw [h5, zero_mul]; exact zero_le

/-- **The inequality between the two laws.** -/
theorem pair_le {P : ℝ} {G : PalmSample → ℝ≥0∞} (hG : Measurable G) {K : ℝ≥0∞} (hK : ∀ z, G z ≤ K) :
    ∫⁻ z, ratio P z * G (dual z) ∂pairLaw P ≤ ∫⁻ z, G z ∂pairLaw P + K * pairLaw P {z | Skew (palmBlue z) (palmRed z)} := by
  have hW := P659.palmWeight_measurable P
  have hGd := hG.comp dual_measurable
  have hB : MeasurableSet {z : PalmSample | Skew (palmBlue z) (palmRed z)} := measurableSet_setOfPred.2 (perimeters_measurable Skew)
  set B := {z : PalmSample | Skew (palmBlue z) (palmRed z)}
  have h1 : ∫⁻ z, Bᶜ.indicator (fun z => ratio P z * G (dual z)) z ∂pairLaw P ≤ ∫⁻ z, G z ∂pairLaw P := by
    have hm : Measurable (Bᶜ.indicator fun z => ratio P z * G (dual z)) := ((ratio_measurable P).mul hGd).indicator hB.compl
    unfold pairLaw S15.weightedPrototype
    rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hW hm,
      lintegral_withDensity_eq_lintegral_mul _ hW hG, ← source_dual (hW.mul hG)]
    refine smul_le_smul_of_nonneg_left ?_ zero_le
    refine lintegral_mono fun z => ?_
    simp only [Pi.mul_apply]
    by_cases hz : z ∈ B
    · rw [indicator_of_notMem (by simpa using hz), mul_zero]; exact zero_le
    · rw [indicator_of_mem (by simpa using hz), ← mul_assoc, mul_comm (palmWeight P z)]
      exact mul_le_mul' (weight_ge hz) le_rfl
  calc ∫⁻ z, ratio P z * G (dual z) ∂pairLaw P ≤ ∫⁻ z, (Bᶜ.indicator (fun z => ratio P z * G (dual z)) z + B.indicator (fun _ => K) z) ∂pairLaw P := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ B
        · rw [indicator_of_mem hz]
          exact le_add_left ((mul_le_mul' (min_le_left _ _) (hK _)).trans (one_mul _).le)
        · rw [indicator_of_mem (show z ∈ Bᶜ from hz)]; exact le_self_add
    _ = _ := lintegral_add_right _ (measurable_const.indicator hB)
    _ ≤ _ := add_le_add h1 (by rw [lintegral_indicator hB, setLIntegral_const])

/-- The ratio tends to one. -/
theorem ratio_limit {P : ℕ → ℝ} {z : ℕ → PalmSample} (hP : Tendsto P atTop atTop) {r : ℝ} (hr : 0 < r)
    (hb : Tendsto (fun j => (palmBlue (z j) : ℝ) / P j) atTop (𝓝 r)) (hl : Tendsto (fun j => (palmRed (z j) : ℝ) / P j) atTop (𝓝 r)) :
    Tendsto (fun j => ratio (P j) (z j)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => Real.exp ((-((palmRed (z j) : ℝ) / P j) - ((palmRed (z j) : ℝ) / P j)⁻¹) -
      (-((palmBlue (z j) : ℝ) / P j) - ((palmBlue (z j) : ℝ) / P j)⁻¹))) atTop (𝓝 1) := by
    have := (hl.neg.sub (hl.inv₀ hr.ne')).sub (hb.neg.sub (hb.inv₀ hr.ne'))
    rw [sub_self] at this
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp this
  have h2 := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min (ENNReal.tendsto_ofReal h1)
  rw [ENNReal.ofReal_one, min_self] at h2
  refine h2.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0, hb.eventually (lt_mem_nhds hr), hl.eventually (lt_mem_nhds hr)] with j h3 h4 h5
  have h6 : 0 < palmBlue (z j) := by exact_mod_cast (div_pos_iff_of_pos_right h3).1 h4
  have h7 : 0 < palmRed (z j) := by exact_mod_cast (div_pos_iff_of_pos_right h3).1 h5
  unfold ratio perimeterDensity
  rw [ite_eq_left ⟨h3, h7⟩, ite_eq_left ⟨h3, h6⟩, div_div_div_cancel_right₀ h3.ne', ← Real.exp_sub, inv_div, inv_div]

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem ratio_ae (hx : IsSurface .free x) : ∀ᵐ ω ∂x.primary.law,
    Tendsto (fun j => ratio (x.primary.scale j) (x.primary.finite j ω)) atTop (𝓝 1) := by
  filter_upwards [P1192.root_limits hx.1.1] with ω ⟨h1, h2⟩
  have h3 := (h2 [] (Or.inl rfl)).1
  have h4 := (h2 [0] (Or.inr rfl)).1
  exact ratio_limit hx.1.1.1.1 h1 (by simpa [P1192.rootSize] using h3) (by simpa [P1192.rootSize] using h4)

end CriticalFK.P1817
