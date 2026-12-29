import CriticalFK.P156Uniform
import CriticalFK.P149CornerLaw

/-! P608: the strict square-moment contraction for negative Cauchy jumps.
The occupation estimate of P156 includes the endpoint exponent two. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P608
open F04 S07 P156

variable {P : Measure CadlagPath} {Q : Measure LifetimePath} {z : ℝ × ℝ} {p : ℝ}

/-- The bound for the downward jumps and the time integral. -/
theorem negative_bound_le_two (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (hr : ∀ᵐ v ∂Q, CornerRegular v) (h1 : 1 < p) (h2 : p ≤ 2)
    (hc : 0 ≤ cd (p - 2)) :
    (∫⁻ v, offspringPower false p v ∂Q) + ENNReal.ofReal (cd (p - 2)) * ∫⁻ v, integratedPower p v ∂Q ≤
      ENNReal.ofReal ((z.1 + z.2) ^ p) := by
  have hS : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have hp0 : 0 < p := by linarith
  rw [offspring_mean hP hz hQ hr hp0 false, integrated_mean hP hz hQ p _ ENNReal.ofReal_ne_top, ← mul_add]
  have hm : ∀ a : Side, Measurable fun q : CadlagPath × ℝ => Kf a (sg false) p (z + q.1.val q.2.toNNReal) :=
    fun a => (measurable_Kf hp0 (abs_sg false) a).comp (measurable_eval z)
  have hmA : Measurable fun q : CadlagPath × ℝ => if (q.1, q.2.toNNReal) ∈ Al z then
      Kf .left (sg false) p (z + q.1.val q.2.toNNReal) +
        Kf .right (sg false) p (z + q.1.val q.2.toNNReal) else 0 :=
    Measurable.ite (measurableSet_Al' z) ((hm .left).add (hm .right)) measurable_const
  rw [← lintegral_add_left hmA.lintegral_prod_right']
  have hg := green hP (q := p - 2) (by linarith) (by linarith) hc hz
  have e : ENNReal.ofReal ((z.1 + z.2) ^ p) =
      ENNReal.ofReal ((z.1 + z.2) ^ 2) * ENNReal.ofReal ((z.1 + z.2) ^ (p - 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hS, Real.rpow_two]
    congr 1; field_simp
  rw [e]
  gcongr
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hg
  filter_upwards [alive_iff' hP hz] with w hw
  refine (lintegral_add_left (hmA.comp measurable_prodMk_left) _).symm.trans ?_
  refine lintegral_congr fun s => ?_
  by_cases h : (w, s.toNNReal) ∈ Al z
  · have hx := Al_quad h
    simp only [Function.comp_apply, h, (hw _).2 h, ite_true]
    set x := z + w.val s.toNNReal
    have hSx : 0 < x.1 + x.2 := add_pos hx.1 hx.2
    have h5 : sg false = -1 := by simp [sg]
    rw [h5, rate_neg h1 hx, ← mul_add, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add
      (negRate_nonneg _ hx) (mul_nonneg hc (Real.rpow_nonneg hSx.le _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h6 := Lam_value (q := p - 2) (by linarith) (by linarith) hx
    rw [show p - 2 + 1 = p - 1 by ring] at h6
    rw [add_comm (negRate _ _), ← h6]; field_simp
  · simp only [Function.comp_apply, h, mt (hw _).1 h, ite_false, add_zero]


/-- The missing mass in the square moment is at least the expected integrated perimeter. -/
theorem negative_square_cost (hz : z ∈ positiveQuadrant) :
    (∫⁻ v, offspringPower false 2 v ∂cornerLaw z) +
      (∫⁻ v, integratedPower 2 v ∂cornerLaw z) ≤ ENNReal.ofReal ((z.1 + z.2) ^ 2) := by
  have h := P149.L5_1_of
  have hQ := h.2 z hz
  have hb := negative_bound_le_two h.1 hz hQ.1 hQ.2.1
    (p := 2) (by norm_num) le_rfl (by rw [sub_self, cd_zero]; norm_num)
  simpa only [sub_self, cd_zero, ENNReal.ofReal_one, one_mul, Real.rpow_two] using hb

/-- A uniformly split disk loses a strictly positive fraction of its squared perimeter. -/
theorem negative_square_mean : negativeMean 2 < 1 := by
  have h := P149.L5_1_of
  have hK := (P165.measurable_cornerLaw h).comp (measurable_split 1)
  have mI : Measurable fun u : ℝ => ∫⁻ v, integratedPower 2 v ∂cornerLaw (1 * u, 1 * (1 - u)) :=
    (Measure.measurable_lintegral (measurable_integrated 2)).comp hK
  have mN : Measurable fun u : ℝ => ∫⁻ v, offspringPower false 2 v ∂cornerLaw (1 * u, 1 * (1 - u)) :=
    (Measure.measurable_lintegral (measurable_offspring false 2)).comp hK
  set I := ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v, integratedPower 2 v ∂cornerLaw (1 * u, 1 * (1 - u))
  have havg : negativeMean 2 + I ≤ 1 := by
    unfold negativeMean
    rw [uniform_lint h 1 (measurable_offspring false 2), ← lintegral_add_left mN]
    calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, 1 := by
          refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
          have hb := negative_square_cost (split_mem one_pos hu)
          have e : (1 : ℝ) * u + 1 * (1 - u) = 1 := by ring
          simpa only [e, one_pow, ENNReal.ofReal_one] using hb
      _ = 1 := by simp
  have hIpos : 0 < I := by
    refine (setLIntegral_pos_iff mI).2 (lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) 1)
      fun u hu => ⟨?_, hu⟩))
    · simp
    · have hQ := h.2 _ (split_mem one_pos hu)
      have := hQ.1.1
      simp only [Function.mem_support]
      rw [← pos_iff_ne_zero, lintegral_pos_iff_support (measurable_integrated 2), pos_iff_ne_zero]
      intro h0
      have : ∀ᵐ v ∂cornerLaw (1 * u, 1 * (1 - u)), False := by
        filter_upwards [hQ.2.1, measure_eq_zero_iff_ae_notMem.1 h0] with v hv hn
        exact hn (integrated_pos hv 2).ne'
      exact this.exists.elim fun _ h => h
  have hnt : negativeMean 2 ≠ ⊤ := ((le_self_add.trans havg).trans_lt ENNReal.one_lt_top).ne
  exact (ENNReal.lt_add_right hnt hIpos.ne').trans_le havg

/-- The same strict factor works at every positive parent perimeter. -/
theorem negative_square_scale {s : ℝ} (hs : 0 < s) :
    ∫⁻ v, offspringPower false 2 v ∂uniformSplitLaw s =
      negativeMean 2 * ENNReal.ofReal (s ^ 2) := by
  simpa only [negativeMean, Real.rpow_two] using
    uniform_scale P149.L5_1_of (by norm_num : (0 : ℝ) < 2) false hs

end CriticalFK.P608

#print axioms CriticalFK.P608.negative_square_cost
#print axioms CriticalFK.P608.negative_square_mean
#print axioms CriticalFK.P608.negative_square_scale
