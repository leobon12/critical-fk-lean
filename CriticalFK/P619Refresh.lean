import CriticalFK.P619Core
import CriticalFK.P619Area

/-! P619: comparison through a fresh inside. A power of the length on small areas is at most the relative area near the loop. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08

/-- The law of the area of the free disk. -/
theorem disc_area {l : ℝ} (hl : 0 < l) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ h, g (mass 2 h) ∂discLaw 2 l = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (l ^ 2 / v * Real.exp (-(l ^ 2) / v)) * g (ENNReal.ofReal v) := by
  have H := P601.E1_marks_of l hl
  have mf : Measurable fun v : ℝ => g (ENNReal.ofReal v) := hg.comp ENNReal.measurable_ofReal
  have md : Measurable fun v : ℝ => ENNReal.ofReal v * S04.areaDensity 1 l v := by
    unfold S04.areaDensity
    exact ENNReal.measurable_ofReal.mul (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
  calc _ = ∫⁻ h, g (ENNReal.ofReal (mass 2 h).toReal) ∂discLaw 2 l := by
        refine lintegral_congr_ae ?_
        filter_upwards [H.2.1] with h hh
        rw [ENNReal.ofReal_toReal hh.2.2.ne]
    _ = ∫⁻ v, g (ENNReal.ofReal v) ∂(discLaw 2 l).map fun h => (mass 2 h).toReal := (lintegral_map' mf.aemeasurable H.2.2.1).symm
    _ = ∫⁻ v, (ENNReal.ofReal v * S04.areaDensity 1 l v) * g (ENNReal.ofReal v) := by
        rw [H.2.2.2.1, lintegral_withDensity_eq_lintegral_mul _ md mf]; rfl
    _ = _ := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun v => ?_
        by_cases hv : 0 < v
        · rw [indicator_of_mem (show v ∈ Ioi 0 from hv), S04.areaDensity, ite_eq_left hv, ← ENNReal.ofReal_mul hv.le]
          congr 2
          have hp : v ^ (-1 - (1 : ℝ)) = (v ^ 2)⁻¹ := by
            rw [show -1 - (1 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_two]
          rw [hp, Real.Gamma_one, mul_one, Real.rpow_two, div_one]
          field_simp
        · rw [indicator_of_notMem (show v ∉ Ioi 0 from hv), S04.areaDensity, ite_eq_right hv]; simp

/-- `1` when the area is at most `e`. -/
def low {U : Window} (h : Fld U) : ℝ≥0∞ := if mass 2 h ≤ ENNReal.ofReal (Real.exp 1) then 1 else 0
theorem low_le {U : Window} (h : Fld U) : low h ≤ 1 := by unfold low; split_ifs <;> simp

theorem rpow_le_exp {η x : ℝ} (hη : 0 < η) (hx : 0 < x) : Real.exp (-x) ≤ η ^ η * x ^ (-η) := by
  have h1 : x / η ≤ Real.exp (x / η) := by linarith [Real.add_one_le_exp (x / η)]
  have h2 := Real.rpow_le_rpow (by positivity) h1 hη.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hη.ne', Real.div_rpow hx.le hη.le, div_le_iff₀ (by positivity)] at h2
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x)]
  linarith

/-- Small areas are rare: nearly the square of the length. -/
theorem area_low {η : ℝ} (hη : 0 < η) : ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ l : ℝ, 0 < l →
    ∫⁻ h, low h ∂discLaw 2 l ≤ K * ENNReal.ofReal (l ^ (2 - 2 * η)) := by
  have hI : ∫⁻ v in Ioc (0 : ℝ) (Real.exp 1), ENNReal.ofReal (η ^ η * v ^ (η - 1)) < ⊤ := by
    have h1 : IntervalIntegrable (fun v : ℝ => v ^ (η - 1)) volume 0 (Real.exp 1) := intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((h1.1.const_mul (η ^ η)).lintegral_lt_top)
  refine ⟨_, hI, fun l hl => ?_⟩
  have mg : Measurable fun x : ℝ≥0∞ => if x ≤ ENNReal.ofReal (Real.exp 1) then (1 : ℝ≥0∞) else 0 := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have h0 := disc_area hl mg
  refine (le_of_eq h0).trans ?_
  rw [← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ Ioi (0 : ℝ)
  swap
  · rw [indicator_of_notMem hv]; exact bot_le
  have hv0 : 0 < v := hv
  rw [indicator_of_mem hv]
  by_cases hv1 : v ≤ Real.exp 1
  · rw [indicator_of_mem (show v ∈ Ioc 0 (Real.exp 1) from ⟨hv0, hv1⟩), ite_eq_left (ENNReal.ofReal_le_ofReal hv1), mul_one, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := rpow_le_exp hη (x := l ^ 2 / v) (by positivity)
    have h3 : (l ^ 2 / v) ^ (-η) = l ^ (-(2 * η)) * v ^ η := by
      rw [Real.div_rpow (by positivity) hv0.le, ← Real.rpow_natCast l 2, ← Real.rpow_mul hl.le, Real.rpow_neg hv0.le, div_inv_eq_mul]
      congr 2; push_cast; ring
    rw [h3] at h2
    calc l ^ 2 / v * Real.exp (-(l ^ 2) / v) ≤ l ^ 2 / v * (η ^ η * (l ^ (-(2 * η)) * v ^ η)) := by
          rw [neg_div]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
          rw [Real.rpow_sub hv0, Real.rpow_one, show (2 : ℝ) - 2 * η = 2 + -(2 * η) by ring, Real.rpow_add hl, Real.rpow_two]; ring
  · rw [ite_eq_right]
    · rw [mul_zero]; exact bot_le
    · rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos 1).le]; exact hv1

/-- With a power of the length: decay at small and at large lengths. -/
theorem area_low' {s : ℝ} (hs : 0 < s) : ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ l : ℝ, 0 < l →
    ENNReal.ofReal (l ^ (4 * s)) * ∫⁻ h, low h ∂discLaw 2 l ≤ K * ENNReal.ofReal (Real.exp (-(3 * s) * |Real.log l|)) * ENNReal.ofReal (l ^ 2) := by
  obtain ⟨K₁, h1, H1⟩ := area_low (η := s / 2) (by positivity)
  obtain ⟨K₂, h2, H2⟩ := area_low (η := 7 * s / 2) (by positivity)
  have key : ∀ (K : ℝ≥0∞) (η l : ℝ), 0 < l → ∫⁻ h, low h ∂discLaw 2 l ≤ K * ENNReal.ofReal (l ^ (2 - 2 * η)) →
      l ^ (4 * s - 2 * η) = Real.exp (-(3 * s) * |Real.log l|) →
      ENNReal.ofReal (l ^ (4 * s)) * ∫⁻ h, low h ∂discLaw 2 l ≤ K * ENNReal.ofReal (Real.exp (-(3 * s) * |Real.log l|)) * ENNReal.ofReal (l ^ 2) := by
    intro K η l hl h he
    refine (mul_le_mul_right h _).trans (le_of_eq ?_)
    rw [← he, mul_left_comm, mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl,
      ← Real.rpow_two, ← Real.rpow_add hl]
    congr 3; ring
  refine ⟨K₁ + K₂, ENNReal.add_lt_top.2 ⟨h1, h2⟩, fun l hl => ?_⟩
  rcases le_total l 1 with h | h
  · refine (key K₁ (s / 2) l hl (H1 l hl) ?_).trans (by gcongr; exact le_self_add)
    rw [abs_of_nonpos (Real.log_nonpos hl.le h), Real.rpow_def_of_pos hl]; congr 1; ring
  · refine (key K₂ (7 * s / 2) l hl (H2 l hl) ?_).trans (by gcongr; exact le_add_self)
    rw [abs_of_nonneg (Real.log_nonneg h), Real.rpow_def_of_pos hl]; congr 1; ring

/-- The relative area near the loop, on areas at most the square of the length. -/
def near (ρ s l : ℝ) (k : PField) : ℝ≥0∞ :=
  (annulus ρ k / ENNReal.ofReal (l ^ 2)) ^ s * if mass 2 k ≤ ENNReal.ofReal (l ^ 2) then 1 else 0

theorem measurable_near (ρ s l : ℝ) : Measurable (near ρ s l) :=
  (((measurable_area (meas_annulus ρ)).div_const _).pow_const s).mul
    (Measurable.ite (measurableSet_le P601.measurable_mass measurable_const) measurable_const measurable_const)

/-- Scaling of the free disk. -/
theorem near_scale (ρ s : ℝ) {l : ℝ} (hl : 0 < l) : ∫⁻ k, near ρ s l k ∂discLaw 2 l = ENNReal.ofReal (l ^ 2) * ∫⁻ k, near ρ s 1 k ∂discLaw 2 1 := by
  have h1 := (P601.E1_marks_of 1 one_pos).2.2.2.2.1 l hl
  rw [mul_one] at h1
  rw [h1, lintegral_smul_measure, smul_eq_mul, lintegral_map (measurable_near ρ s l) (measurable_shift1 _)]
  congr 1
  refine lintegral_congr fun k => ?_
  have e : Real.exp (2 * Real.log l) = l ^ 2 := by rw [two_mul, Real.exp_add, Real.exp_log hl, sq]
  have h0 : ENNReal.ofReal (l ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hm : (mass 2 (shift k (Real.log l)) ≤ ENNReal.ofReal (l ^ 2)) ↔ mass 2 k ≤ ENNReal.ofReal (1 ^ 2) := by
    rw [S49.mass, area_shift, e, one_pow, ENNReal.ofReal_one]
    conv_lhs => rhs; rw [← mul_one (ENNReal.ofReal (l ^ 2))]
    exact ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top
  rw [near, near, annulus, area_shift, e, annulus]
  simp only [hm]
  congr 2
  rw [one_pow, ENNReal.ofReal_one, div_one, mul_comm, ENNReal.mul_div_cancel_right h0 ENNReal.ofReal_ne_top]

theorem near_fin (ρ : ℝ) {s : ℝ} (hs : 0 < s) : ∫⁻ k, near ρ s 1 k ∂discLaw 2 1 < ⊤ := by
  obtain ⟨K, hK, H⟩ := area_low one_pos
  refine lt_of_le_of_lt (lintegral_mono fun k => ?_) ((H 1 one_pos).trans_lt (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top))
  rw [near, low, one_pow, ENNReal.ofReal_one, div_one]
  by_cases h : mass 2 k ≤ 1
  · rw [ite_eq_left h, ite_eq_left (h.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one))), mul_one]
    exact ENNReal.rpow_le_one ((measure_mono (subset_univ _)).trans h) hs.le
  · rw [ite_eq_right h, mul_zero]; exact bot_le

theorem near_pos {s : ℝ} (hs : 0 < s) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < ∫⁻ k, near ρ s 1 k ∂discLaw 2 1 := by
  by_contra hc
  push Not at hc
  have hn : ∀ n : ℕ, ∀ᵐ k ∂discLaw 2 1, near (1 / ((n : ℝ) + 2)) s 1 k = 0 := fun n => by
    have h1 := hc (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    exact (lintegral_eq_zero_iff (measurable_near _ _ _)).1 (le_antisymm h1 bot_le)
  have h2 : ∀ᵐ k ∂discLaw 2 1, ¬mass 2 k ≤ 1 := by
    filter_upwards [ae_all_iff.2 hn, (P601.E1_marks_of 1 one_pos).2.1] with k hk hm hle
    refine hm.2.1.ne' ?_
    have h3 : (univ : Set ℂ) ⊆ (⋃ n : ℕ, {u : ℂ | 1 / ((n : ℝ) + 2) < ‖u‖}) ∪ (points pWin)ᶜ := fun u _ => by
      by_cases hu : u ∈ points pWin
      · rw [P625.points_ring] at hu
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ‖u‖ from hu.1)
        refine Or.inl (mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hn⟩)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · exact Or.inr hu
    refine measure_mono_null h3 (measure_union_null (measure_iUnion_null fun n => ?_) (P617.area_supported k))
    have h4 := hk n
    rw [near, one_pow, ENNReal.ofReal_one, div_one, ite_eq_left hle, mul_one, ENNReal.rpow_eq_zero_iff_of_pos hs] at h4
    exact h4
  have mg : Measurable fun x : ℝ≥0∞ => if x ≤ 1 then (1 : ℝ≥0∞) else 0 := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have h5 := disc_area one_pos mg
  have h6 : ∫⁻ k, (if mass 2 k ≤ 1 then (1 : ℝ≥0∞) else 0) ∂discLaw 2 1 = 0 := by
    have h61 := lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) (h2.mono fun k hk => (ite_eq_right hk : (if mass 2 k ≤ 1 then (1 : ℝ≥0∞) else 0) = 0))
    exact h61.trans lintegral_zero
  rw [h6] at h5
  have h7 := (lintegral_eq_zero_iff (by exact (by fun_prop : Measurable fun v : ℝ => ENNReal.ofReal ((1 : ℝ) ^ 2 / v * Real.exp (-(1 ^ 2) / v))).mul (mg.comp ENNReal.measurable_ofReal))).1 h5.symm
  have h8 : ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h7, ae_restrict_mem measurableSet_Ioo] with v hv hv1
    have hv0 : 0 < v := hv1.1
    have h9 : ENNReal.ofReal ((1 : ℝ) ^ 2 / v * Real.exp (-(1 ^ 2) / v)) * (if ENNReal.ofReal v ≤ 1 then (1 : ℝ≥0∞) else 0) = 0 := hv
    rw [ite_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hv1.2.le), mul_one, ENNReal.ofReal_eq_zero] at h9
    exact absurd h9 (not_le.2 (by positivity))
  rw [ae_iff] at h8
  simp at h8

theorem measurable_low : Measurable (low : PField → ℝ≥0∞) := Measurable.ite (measurableSet_le P601.measurable_mass measurable_const) measurable_const measurable_const

/-- The two functions of the inside which are compared. -/
def g₁ (s : ℝ) (k : PField) : ℝ≥0∞ := ENNReal.ofReal ((perim 2 k).toReal ^ (4 * s)) * low k
def g₂ (ρ s : ℝ) (k : PField) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(3 * s) * |Real.log (perim 2 k).toReal|)) * near ρ s (perim 2 k).toReal k

theorem measurable_g₁ (s : ℝ) : Measurable (g₁ s) := (measurable_perim.ennreal_toReal.pow_const _).ennreal_ofReal.mul measurable_low

theorem measurable_g₂ (ρ s : ℝ) : Measurable (g₂ ρ s) := by
  have mP : Measurable fun k : PField => (perim 2 k).toReal := measurable_perim.ennreal_toReal
  have ma : Measurable fun l : ℝ => Real.exp (-(3 * s) * |Real.log l|) := by fun_prop
  have mq : Measurable fun k : PField => ENNReal.ofReal ((perim 2 k).toReal ^ 2) := (mP.pow_const 2).ennreal_ofReal
  have h1 : Measurable fun k : PField => (annulus ρ k / ENNReal.ofReal ((perim 2 k).toReal ^ 2)) ^ s := ((measurable_area (meas_annulus ρ)).div mq).pow_const s
  have h2 : Measurable fun k : PField => if mass 2 k ≤ ENNReal.ofReal ((perim 2 k).toReal ^ 2) then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_le P601.measurable_mass mq) measurable_const measurable_const
  exact (ma.comp mP).ennreal_ofReal.mul (h1.mul h2)

theorem core_int {l : ℝ} (hl : 0 < l) {F : PField → ℝ≥0∞} (hF : Measurable F) : ∫⁻ I : Core, F I.1 ∂coreLaw l = ∫⁻ k, F k ∂discLaw 2 l := by
  have := (P601.E1_marks_of l hl).1
  have h := lintegral_prod (μ := discLaw 2 l) (ν := nest) (fun I : Core => F I.1) (hF.comp measurable_fst).aemeasurable
  refine h.trans ?_
  simp only [lintegral_const, measure_univ, mul_one]

theorem perim_law {l : ℝ} (hl : 0 < l) : ∀ᵐ k ∂discLaw 2 l, (perim 2 k).toReal = l :=
  (P601.E1_marks_of l hl).2.1.mono fun k hk => by
    have h := hk.1.2.1
    show (circleLen 2 k univ).toReal = l
    rw [h, ENNReal.toReal_ofReal hl.le]

theorem int_g₁ (s : ℝ) {l : ℝ} (hl : 0 < l) : ∫⁻ I : Core, g₁ s I.1 ∂coreLaw l = ENNReal.ofReal (l ^ (4 * s)) * ∫⁻ k, low k ∂discLaw 2 l := by
  rw [core_int hl (measurable_g₁ s), ← lintegral_const_mul _ measurable_low]
  exact lintegral_congr_ae ((perim_law hl).mono fun k hk => by simp only [g₁, hk])

theorem int_g₂ (ρ s : ℝ) {l : ℝ} (hl : 0 < l) : ∫⁻ I : Core, g₂ ρ s I.1 ∂coreLaw l =
    ENNReal.ofReal (Real.exp (-(3 * s) * |Real.log l|)) * (ENNReal.ofReal (l ^ 2) * ∫⁻ k, near ρ s 1 k ∂discLaw 2 1) := by
  rw [core_int hl (measurable_g₂ ρ s), ← near_scale ρ s hl, ← lintegral_const_mul _ (measurable_near _ _ _)]
  exact lintegral_congr_ae ((perim_law hl).mono fun k hk => by simp only [g₂, hk])

/-- **Comparison.** -/
theorem compare {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hF : InsideFree J) {s : ℝ} (hs : 0 < s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∫⁻ r, low r.rim.core.1 * g₁ s r.core.1 ∂J ≤ K * ∫⁻ r, low r.rim.core.1 * g₂ ρ s r.core.1 ∂J := by
  obtain ⟨ρ, h0, h1, hc⟩ := near_pos hs
  obtain ⟨K, hK, H⟩ := area_low' hs
  have hct : ∫⁻ k, near ρ s 1 k ∂discLaw 2 1 ≠ ⊤ := (near_fin ρ hs).ne
  have hI2 := fun (l : ℝ) (hl : 0 < l) => int_g₂ ρ s hl
  generalize ∫⁻ k, near ρ s 1 k ∂discLaw 2 1 = c at hc hct hI2
  have hKc : K / c ≠ ⊤ := (ENNReal.div_lt_top hK.ne hc.ne').ne
  refine ⟨ρ, h0, h1, K / c, hKc.lt_top, ?_⟩
  have mr : Measurable fun O : Rim => low O.core.1 := by
    have : Measurable fun O : Rim => O.core.1 := (measurable_pi_apply 0).comp measurable_snd.fst
    exact measurable_low.comp this
  have e1 := hF _ (fun I : Core => g₁ s I.1) mr ((measurable_g₁ s).comp measurable_fst)
  have e2 := hF _ (fun I : Core => g₂ ρ s I.1) mr ((measurable_g₂ ρ s).comp measurable_fst)
  rw [e1, e2, ← lintegral_const_mul' _ _ hKc]
  refine lintegral_mono_ae ?_
  filter_upwards [hJ.valid] with r hr
  have hl : 0 < (perim 2 r.core.1).toReal := ENNReal.toReal_pos hr.finite.1.1.ne' hr.finite.1.2.1.ne
  have H := H _ hl
  have i1 := int_g₁ s hl
  have i2 := hI2 _ hl
  simp only [refresh]
  rw [i1, i2]
  generalize (perim 2 r.core.1).toReal = l at H ⊢
  generalize gauge r.core.1 / gaugeMass l = g
  generalize ENNReal.ofReal (l ^ (4 * s)) * ∫⁻ k, low k ∂discLaw 2 l = x at H ⊢
  generalize ENNReal.ofReal (Real.exp (-(3 * s) * |Real.log l|)) = y at H ⊢
  generalize ENNReal.ofReal (l ^ 2) = z at H ⊢
  generalize low r.rim.core.1 = u
  calc u * (g * x) ≤ u * (g * (K * y * z)) := by gcongr
    _ = u * (g * ((K / c * c) * y * z)) := by rw [ENNReal.div_mul_cancel hc.ne' hct]
    _ = _ := by ring

end CriticalFK.P619
