import CriticalFK.P76CauchyBounds

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76

def deletedKernel (ρ : ℝ → ℝ) (y ε w : ℝ) : ℝ :=
  if ε < |y-w| then ρ w/(y-w) else 0

lemma deletedKernel_measurable {ρ : ℝ → ℝ} (hρ : Measurable ρ) (y ε : ℝ) :
    Measurable (deletedKernel ρ y ε) := by
  unfold deletedKernel
  exact Measurable.ite (by measurability) (hρ.div (by fun_prop)) measurable_const

lemma deletedKernel_bound {ρ : ℝ → ℝ} {M ε : ℝ}
    (hM : ∀ w, ‖ρ w‖ ≤ M) (hε : 0 < ε) (y w : ℝ) :
    ‖deletedKernel ρ y ε w‖ ≤ M/ε := by
  have hM0 : 0 ≤ M := (norm_nonneg (ρ w)).trans (hM w)
  unfold deletedKernel
  split_ifs with h
  · rw [norm_div, Real.norm_eq_abs (y-w)]
    exact div_le_div₀ hM0 (hM w) hε h.le
  · simpa using div_nonneg hM0 hε.le

lemma deletedKernel_intervalIntegrable {ρ : ℝ → ℝ} {M ε : ℝ}
    (hρ : Measurable ρ) (hM : ∀ w, ‖ρ w‖ ≤ M) (hε : 0 < ε) (y u v : ℝ) :
    IntervalIntegrable (deletedKernel ρ y ε) volume u v := by
  apply (intervalIntegrable_const (c := M/ε)).mono_fun'
  · exact (deletedKernel_measurable hρ y ε).aestronglyMeasurable
  · exact Eventually.of_forall (deletedKernel_bound hM hε y)

lemma deletedCauchy_split {ρ : ℝ → ℝ} {a b M y ε : ℝ}
    (hρ : Measurable ρ) (hM : ∀ w, ‖ρ w‖ ≤ M)
    (hε : 0 < ε) (hl : a ≤ y-ε) (hr : y+ε ≤ b) :
    deletedCauchy (volume.restrict (Icc a b)) ρ y ε =
      (∫ w in a..y-ε, ρ w/(y-w)) + ∫ w in y+ε..b, ρ w/(y-w) := by
  let g := deletedKernel ρ y ε
  have hi (u v : ℝ) : IntervalIntegrable g volume u v :=
    deletedKernel_intervalIntegrable hρ hM hε y u v
  change (∫ w in Icc a b, g w) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a (y-ε)) (hi (y-ε) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (y-ε) (y+ε)) (hi (y+ε) b)]
  have hmid : (∫ w in y-ε..y+ε, g w) = 0 := by
    rw [← intervalIntegral.integral_zero (a := y-ε) (b := y+ε)]
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le (by linarith : y-ε ≤ y+ε)] at hw
    have hh : |y-w| ≤ ε := abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
    simp [g, deletedKernel, not_lt.mpr hh]
  rw [hmid, zero_add]
  congr 1
  · apply intervalIntegral.integral_congr_uIoo
    intro w hw
    rw [uIoo_of_le hl] at hw
    have hh : ε < |y-w| := by rw [abs_of_pos (by linarith [hw.2])]; linarith [hw.2]
    simp [g, deletedKernel, hh]
  · apply intervalIntegral.integral_congr_uIoo
    intro w hw
    rw [uIoo_of_le hr] at hw
    have hh : ε < |y-w| := by rw [abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
    simp [g, deletedKernel, hh]

/-- Pairing the two sides of symmetric deletion uses a common interval, with
the density extended by zero beyond its cut. -/
theorem deletedCauchy_pairing {ρ : ℝ → ℝ} {a b M y ε : ℝ}
    (hρ : Continuous ρ) (hM : ∀ w, ‖ρ w‖ ≤ M)
    (hs : Function.support ρ ⊆ Ioo a b) (hab : a < b)
    (hy : y ∈ Icc a b) (hε : 0 < ε) (hεL : ε ≤ b-a) :
    deletedCauchy (volume.restrict (Icc a b)) ρ y ε =
      ∫ u in ε..b-a, pairedCauchy ρ y u := by
  let L := b-a
  let g := deletedKernel ρ y ε
  have hs' : Function.support g ⊆ Ioo a b := by
    intro w hw
    apply hs
    intro he
    apply hw
    simp [g, deletedKernel, he]
  have hi (u v : ℝ) : IntervalIntegrable g volume u v :=
    deletedKernel_intervalIntegrable hρ.measurable hM hε y u v
  have he : deletedCauchy (volume.restrict (Icc a b)) ρ y ε =
      ∫ w in y-L..y+L, g w := by
    change (∫ w in Icc a b, g w) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_eq_integral_of_support_subset (fun w hw =>
        ⟨(hs' hw).1, (hs' hw).2.le⟩),
      intervalIntegral.integral_eq_integral_of_support_subset]
    intro w hw
    have hw' := hs' hw
    constructor <;> dsimp [L] <;> linarith [hy.1, hy.2, hw'.1, hw'.2]
  have hmid : (∫ w in y-ε..y+ε, g w) = 0 := by
    rw [← intervalIntegral.integral_zero (a := y-ε) (b := y+ε)]
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le (by linarith : y-ε ≤ y+ε)] at hw
    have hh : |y-w| ≤ ε := abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
    simp [g, deletedKernel, not_lt.mpr hh]
  have hl : (∫ w in y-L..y-ε, g w) = ∫ u in ε..L, ρ (y-u)/u := by
    calc
      _ = ∫ w in y-L..y-ε, ρ w/(y-w) := by
        apply intervalIntegral.integral_congr_uIoo
        intro w hw
        rw [uIoo_of_le (by dsimp [L]; linarith : y-L ≤ y-ε)] at hw
        have hh : ε < |y-w| := by rw [abs_of_pos (by linarith [hw.2])]; linarith [hw.2]
        simp [g, deletedKernel, hh]
      _ = ∫ u in ε..L, ρ (y-u)/(y-(y-u)) :=
        (intervalIntegral.integral_comp_sub_left (fun w => ρ w/(y-w)) y).symm
      _ = _ := by simp
  have hr : (∫ w in y+ε..y+L, g w) = ∫ u in ε..L, -(ρ (y+u)/u) := by
    calc
      _ = ∫ w in y+ε..y+L, ρ w/(y-w) := by
        apply intervalIntegral.integral_congr_uIoo
        intro w hw
        rw [uIoo_of_le (by dsimp [L]; linarith : y+ε ≤ y+L)] at hw
        have hh : ε < |y-w| := by rw [abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
        simp [g, deletedKernel, hh]
      _ = ∫ u in ε..L, ρ (y+u)/(y-(y+u)) :=
        (intervalIntegral.integral_comp_add_left (fun w => ρ w/(y-w)) y).symm
      _ = _ := by simp [div_neg, intervalIntegral.integral_neg]
  have hleft : IntervalIntegrable (fun u => ρ (y-u)/u) volume ε L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hεL]
    exact (hρ.comp (by fun_prop)).continuousOn.div continuousOn_id
      (fun u hu => ne_of_gt (hε.trans_le hu.1))
  have hright : IntervalIntegrable (fun u => ρ (y+u)/u) volume ε L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hεL]
    exact (hρ.comp (by fun_prop)).continuousOn.div continuousOn_id
      (fun u hu => ne_of_gt (hε.trans_le hu.1))
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals (hi (y-L) (y-ε))
      (hi (y-ε) (y+L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (y-ε) (y+ε))
      (hi (y+ε) (y+L)), hmid, zero_add, hl, hr,
    intervalIntegral.integral_neg, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hleft hright]
  apply intervalIntegral.integral_congr
  intro u hu
  simp [pairedCauchy, sub_div]

end CriticalFK.P76
