import CriticalFK.P435ExtB

/-! P435, second cut, part 29: finite masses of the chains; the constant of the limit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens beadBy quadrant chainBy chainUpTo chainLen chainLens chainDensity rate)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- The mass of the chains with a prescribed length. -/
theorem massC (s : Side) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ T : ℝ, 0 < T → chainBy 2 1 s T univ = ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * K := by
  have h := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  obtain ⟨-, -, k3, -⟩ := h
  have hr : rate 2 (2 ^ 2 - 1) = 1 / 2 := by rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]; exact rate3
  have e : ∀ T : ℝ, chainBy 2 1 s T univ = ENNReal.ofReal (1 / 2 * T ^ (-(1 / 2) : ℝ)) * _ := fun T => by
    have h := P281.lintegral_chainBy 2 1 s T (G := fun _ => 1) measurable_const
    rw [lintegral_const, one_mul] at h
    rw [h, hr, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  set Q := ∫⁻ r, P281.upLen 2 s r ^ (-(1 / 2 : ℝ)) * 1 ∂S41.chainLaw 2 1 with hQ
  have hf : Q ≠ ⊤ := fun hQt => by
    have := (k3 s 1 one_pos).1.measure_univ_lt_top
    rw [e 1, hQt, Real.one_rpow, mul_one, ENNReal.mul_top (by simp)] at this
    exact lt_irrefl _ this
  refine ⟨ENNReal.ofReal (1 / 2) * Q, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, fun T hT => ?_⟩
  rw [e T, ENNReal.ofReal_mul (by norm_num)]; ring

theorem half_int (b : ℝ) : ∫⁻ T in Ioo 0 b, ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) ≠ ⊤ := by
  rcases le_or_gt b 0 with h | h
  · rw [Ioo_eq_empty (not_lt.2 h)]; simp
  · have hi : IntegrableOn (fun T : ℝ => T ^ (-(1 / 2) : ℝ)) (Ioo 0 b) := (intervalIntegral.integrableOn_Ioo_rpow_iff h).2 (by norm_num)
    exact hi.lintegral_lt_top.ne

variable (w' : Win) (Rs : List (ℕ × Tst))

/-- **The readings on the right are integrable** over the length of the trunk. -/
theorem Hf_fin : nn (Hf w' Rs) ≠ ⊤ := by
  have h := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  obtain ⟨-, -, -, k4, -⟩ := h
  have e : nn (Hf w' Rs) = ∫⁻ T in Ioi 0, ∫⁻ r, rt w' Rs (plainBeads 2 r) ∂chainBy 2 1 .right T :=
    (k4 .left _ (measurable_rt w' Rs)).symm.trans (k4 .right _ (measurable_rt w' Rs))
  obtain ⟨K, hK, hm⟩ := massC .right
  rw [e]
  have h1 : ∀ T ∈ Ioi (0 : ℝ), ∫⁻ r, rt w' Rs (plainBeads 2 r) ∂chainBy 2 1 .right T ≤
      (Icc w'.lo w'.hi).indicator (fun _ => pb w' Rs.length * (ENNReal.ofReal (w'.lo ^ (-(1 / 2) : ℝ)) * K)) T := fun T hT => by
    have hT : 0 < T := hT
    by_cases h2 : T ∈ Icc w'.lo w'.hi
    · rw [indicator_of_mem h2]
      calc _ ≤ ∫⁻ _, pb w' Rs.length ∂chainBy 2 1 .right T := lintegral_mono fun r => rt_le _ _ _
        _ ≤ _ := by
          rw [lintegral_const, hm T hT]
          exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos w'.lo_pos h2.1 (by norm_num))) _) _
    · rw [indicator_of_notMem h2]
      refine le_of_eq ((lintegral_congr_ae ((ae_gc .right hT).mono fun r hr => ?_)).trans lintegral_zero)
      show pk w' (bb .right (0, one) (plainBeads 2 r)) _ = 0
      unfold pk
      rw [hr.1.total .right, hr.2, w'.big h2 hT, zero_mul]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono (measurable_const.indicator measurableSet_Icc) h1)
  refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (pb_ne _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)) ENNReal.ofReal_ne_top

/-- **Chains with a short left side have finite mass.** -/
theorem short_fin : ∫⁻ p in quadrant, chainDensity 2 1 p * (Iio (2 : ℝ)).indicator 1 p.1 ≠ ⊤ := by
  have h := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  obtain ⟨-, -, -, k4, k5, -⟩ := h
  have mn : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  have mI : Measurable ((Iio (2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iio
  have mJ : Measurable fun p : ℝ × ℝ => (Iio (2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) p.1 := mI.comp measurable_fst
  have ml : Measurable (chainLens 2) := (P438.measurable_chainLen .left).ennreal_toReal.prodMk (P438.measurable_chainLen .right).ennreal_toReal
  have e1 : ∫⁻ p in quadrant, chainDensity 2 1 p * (Iio (2 : ℝ)).indicator 1 p.1 = ∫⁻ r, (Iio (2 : ℝ)).indicator 1 (chainLens 2 r).1 ∂chainUpTo 2 1 := by
    rw [← lintegral_map (g := chainLens 2) mJ ml, k5, lintegral_withDensity_eq_lintegral_mul _ mn mJ]; rfl
  have mb : Measurable fun x : Chain (Bead 2) => (Iio (2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (bb .left (0, one) x).toReal := mI.comp (measurable_bb .left _).ennreal_toReal
  have e2 : ∫⁻ r, (Iio (2 : ℝ)).indicator 1 (chainLens 2 r).1 ∂chainUpTo 2 1 = ∫⁻ r, (Iio (2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (bb .left (0, one) (plainBeads 2 r)).toReal ∂chainUpTo 2 1 :=
    lintegral_congr_ae (ae_gc_up.mono fun r hr => by
      show _ = (Iio (2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (bb .left (0, one) (plainBeads 2 r)).toReal
      rw [hr.total .left]; rfl)
  obtain ⟨K, hK, hm⟩ := massC .left
  rw [e1, e2, k4 .left _ mb]
  have h1 : ∀ T ∈ Ioi (0 : ℝ), ∫⁻ r, (Iio (2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (bb .left (0, one) (plainBeads 2 r)).toReal ∂chainBy 2 1 .left T =
      (Iio (2 : ℝ)).indicator (fun T => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * K) T := fun T hT => by
    have hT : 0 < T := hT
    rw [lintegral_congr_ae ((ae_gc .left hT).mono fun r hr => congrArg (fun x : ℝ≥0∞ => (Iio (2 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) x.toReal) ((hr.1.total .left).trans hr.2)),
      ENNReal.toReal_ofReal hT.le, lintegral_const, hm T hT]
    by_cases h2 : T ∈ Iio (2 : ℝ)
    · rw [indicator_of_mem h2, indicator_of_mem h2, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h2, indicator_of_notMem h2, zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio, lintegral_mul_const' _ _ hK]
  exact ENNReal.mul_ne_top (half_int 2) hK

/-! ## The total weight at a given length -/

theorem kk_le {y : ℝ} (hy : 0 < y) : nn (kk y) ≤ (∫⁻ x in Ioo 0 (2 : ℝ), ENNReal.ofReal (x ^ (-(1 / 2) : ℝ))) * (Iio (2 : ℝ)).indicator 1 y := by
  have hz : ∀ x : ℝ, 2 ≤ x + y → kk y x = 0 := fun x hx => by
    unfold kk; rw [om_out fun h => absurd h.2 (not_lt.2 hx), mul_zero, ENNReal.ofReal_zero]
  unfold nn
  by_cases h : y < 2
  · rw [indicator_of_mem (show y ∈ Iio (2 : ℝ) from h), Pi.one_apply, mul_one, ← Ioi_inter_Iio, inter_comm, ← setLIntegral_indicator measurableSet_Iio]
    refine setLIntegral_mono ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Iio) fun x hx => ?_
    have hx : 0 < x := hx
    by_cases h2 : x < 2
    · rw [indicator_of_mem (show x ∈ Iio (2 : ℝ) from h2)]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (om_le _))
    · rw [hz x (by linarith [not_lt.1 h2])]; exact zero_le
  · refine le_trans (le_of_eq ?_) zero_le
    refine (setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_).trans lintegral_zero
    have hx : 0 < x := hx
    exact hz x (by linarith [not_lt.1 h])

theorem kk_pos {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : 0 < nn (kk y) := by
  unfold nn
  rw [lintegral_pos_iff_support (measurable_kk y), Measure.restrict_apply (measurableSet_support (measurable_kk y))]
  refine (isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 (show 5 / 4 - y < 7 / 4 - y by linarith))).trans_le (measure_mono fun x hx => ?_)
  have hx0 : 0 < x := by linarith [hx.1]
  refine ⟨?_, hx0⟩
  have : 0 < om (x + y) := lt_max_of_lt_right (by
    have : |x + y - 3 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith)
  exact (ENNReal.ofReal_pos.2 (mul_pos (by positivity) this)).ne'

theorem measurable_nnkk : Measurable fun y => nn (kk y) := measurable_kk₂.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))

/-- The constant of the chain which is left out. -/
def Kc : ℝ≥0∞ := ∫⁻ p in quadrant, chainDensity 2 1 p * nn (kk p.1)

theorem Kc_ne : Kc ≠ ⊤ := by
  have mn : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (half_int 2) short_fin) ?_
  rw [← lintegral_const_mul' _ _ (half_int 2)]
  refine setLIntegral_mono' quad_meas fun p hp => ?_
  calc _ ≤ chainDensity 2 1 p * _ := mul_le_mul_right (kk_le hp.1) _
    _ = _ := by ring

theorem Kc_pos : Kc ≠ 0 := by
  have mn : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  have h := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  obtain ⟨-, -, -, -, -, k6, -⟩ := h
  intro h0
  have h1 := (lintegral_eq_zero_iff (mn.mul (measurable_nnkk.comp measurable_fst))).1 h0
  have h2 : ∀ᵐ p ∂volume.restrict quadrant, ¬ p.1 < 1 := by
    filter_upwards [h1, k6, ae_restrict_mem quad_meas] with p p1 p2 p3 p4
    exact (ENNReal.mul_pos p2.1.ne' (kk_pos p3.1 p4).ne').ne' p1
  have h3 := (ae_restrict_iff' quad_meas).1 h2
  have h4 : volume (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null (t := {p : ℝ × ℝ | ¬ (p ∈ quadrant → ¬ p.1 < 1)}) (fun p hp h => h ⟨hp.1.1, hp.2.1⟩ hp.1.2) (ae_iff.1 h3)
  exact ((isOpen_Ioo.prod isOpen_Ioo).measure_pos volume ⟨(1 / 2, 1 / 2), by constructor <;> constructor <;> norm_num⟩).ne' h4

end CriticalFK.P435
