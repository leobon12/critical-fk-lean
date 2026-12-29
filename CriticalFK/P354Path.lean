import MoT.S03F3J

/-! P354: the centered bridge on `[-T,T]`, continued by zero, is a Gaussian path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P354
open MoT.S03F3

/-- The time of the bridge, stopped at the two ends of the window. -/
def clk (T : ℝ≥0) (t : ℝ) : ℝ≥0 := min (t + T).toNNReal (2 * T)

theorem clk_le (T : ℝ≥0) (t : ℝ) : clk T t ≤ 2 * T := min_le_right _ _
theorem continuous_clk (T : ℝ≥0) : Continuous (clk T) := by unfold clk; fun_prop

/-- The centered bridge of the path `w`. -/
def noisePath (T : ℝ≥0) (w : MoT.HalfPath) : C(ℝ, ℝ) :=
  ⟨fun t => w (clk T t) - (clk T t : ℝ) / ((2 * T : ℝ≥0) : ℝ) * w (2 * T), by have := continuous_clk T; fun_prop⟩

theorem noisePath_apply (T : ℝ≥0) (w : MoT.HalfPath) (t : ℝ) :
    noisePath T w t = w (clk T t) - (clk T t : ℝ) / ((2 * T : ℝ≥0) : ℝ) * w (2 * T) := rfl

theorem measurable_noisePath (T : ℝ≥0) : Measurable (noisePath T) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval (clk T t)).sub ((ContinuousMap.measurable_eval (2 * T)).const_mul _)

/-- Its covariance. -/
def covBr (T : ℝ≥0) (s t : ℝ) : ℝ := min (clk T s : ℝ) (clk T t) - (clk T s : ℝ) * clk T t / ((2 * T : ℝ≥0) : ℝ)

theorem gpath_noise {T : ℝ≥0} (hT : 0 < T) : GPath (MoT.wiener.map (noisePath T)) (covBr T) := by
  have hB : IsPreBrownianReal (fun t (b : MoT.HalfPath) => b t) MoT.wiener := MoT.isWiener_wiener.toIsPreBrownianReal
  have hL : (0 : ℝ) < ((2 * T : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (by positivity)
  have m2 : ∀ s : ℝ≥0, MemLp (fun b : MoT.HalfPath => b s) 2 MoT.wiener := fun s =>
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have m3 : ∀ (c : ℝ) (s : ℝ≥0), MemLp (fun b : MoT.HalfPath => c * b s) 2 MoT.wiener := fun c s => (m2 s).const_mul c
  refine gpath_map (measurable_noisePath T) ?_ (fun t => ?_) (fun s t => ?_) ?_ ⟨((2 * T : ℝ≥0) : ℝ) + 1, by positivity, fun t => ?_⟩
  · refine hB.isGaussianProcess.of_isGaussianProcess fun t => ⟨{clk T t, 2 * T},
      { toFun := fun x => x ⟨clk T t, by simp⟩ - (clk T t : ℝ) / ((2 * T : ℝ≥0) : ℝ) * x ⟨2 * T, by simp⟩
        map_add' := fun x y => by simp only [Pi.add_apply]; ring
        map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        cont := by fun_prop }, fun ω => rfl⟩
  · simp only [noisePath_apply]
    rw [integral_sub ((m2 _).integrable one_le_two) ((m3 _ _).integrable one_le_two), integral_const_mul,
      hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]
  · have m4 : MemLp (fun b : MoT.HalfPath => b (clk T t) - (clk T t : ℝ) / ((2 * T : ℝ≥0) : ℝ) * b (2 * T)) 2 MoT.wiener :=
      (m2 _).sub (m3 _ _)
    simp only [noisePath_apply]
    rw [covariance_fun_sub_left (m2 _) (m3 _ _) m4, covariance_fun_sub_right (m2 _) (m2 _) (m3 _ _),
      covariance_fun_sub_right (m3 _ _) (m2 _) (m3 _ _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval]
    rw [min_eq_left (clk_le T s), min_eq_right (clk_le T t), min_self]
    unfold covBr
    rw [NNReal.coe_min]
    field_simp
    ring
  · have := continuous_clk T
    unfold covBr
    fun_prop
  · have h1 : (clk T t : ℝ) ≤ ((2 * T : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 (clk_le T t)
    have h0 : 0 ≤ (clk T t : ℝ) := NNReal.coe_nonneg _
    have h2 : 0 ≤ (clk T t : ℝ) * clk T t / ((2 * T : ℝ≥0) : ℝ) := by positivity
    unfold covBr
    rw [min_self]
    have h3 : ((2 * T : ℝ≥0) : ℝ) + 1 ≤ (((2 * T : ℝ≥0) : ℝ) + 1) * (1 + |t|) :=
      le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])
    nlinarith

/-- Seen from one time, the maximum plus the covariance is affine in the other time of the window. -/
theorem covBr_affine {T : ℝ≥0} (hT : 0 < T) (s : ℝ) :
    ∃ a b : ℝ, ∀ t : ℝ, |t| ≤ T → max s t + covBr T s t = a + b * t := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have ht : ∀ t : ℝ, |t| ≤ T → (clk T t : ℝ) = t + T := fun t h => by
    have h1 := abs_le.1 h
    unfold clk
    rw [NNReal.coe_min, Real.coe_toNNReal _ (by linarith)]
    exact min_eq_left (by push_cast; linarith)
  rcases le_total s (-T) with h | h
  · refine ⟨0, 1, fun t h' => ?_⟩
    have h1 := abs_le.1 h'
    have e : (clk T s : ℝ) = 0 := by unfold clk; rw [Real.toNNReal_of_nonpos (by linarith)]; simp
    unfold covBr
    rw [e, max_eq_right (by linarith), min_eq_left (NNReal.coe_nonneg _)]
    ring
  rcases le_total s T with h2 | h2
  · refine ⟨(s + T) / 2, 1 - (s + T) / (2 * T), fun t h' => ?_⟩
    have e := ht s (abs_le.2 ⟨h, h2⟩)
    unfold covBr
    rw [e, ht t h']
    push_cast
    have e2 : max s t + min (s + T) (t + T) = s + t + T := by
      rcases le_total s t with h3 | h3
      · rw [max_eq_right h3, min_eq_left (by linarith)]; ring
      · rw [max_eq_left h3, min_eq_right (by linarith)]; ring
    have e3 : max s t = s + t + T - min (s + T) (t + T) := by linarith
    rw [e3]
    field_simp
    ring
  · refine ⟨s, 0, fun t h' => ?_⟩
    have h1 := abs_le.1 h'
    have e : (clk T s : ℝ) = 2 * T := by
      unfold clk
      rw [NNReal.coe_min, Real.coe_toNNReal _ (by linarith)]
      exact (min_eq_right (by push_cast; linarith)).trans (by push_cast; ring)
    unfold covBr
    rw [e, ht t h', max_eq_left (by linarith), min_eq_right (by linarith)]
    push_cast
    field_simp
    ring

end CriticalFK.P354
