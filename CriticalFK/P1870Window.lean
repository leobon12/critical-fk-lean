import CriticalFK.P1870Base

/-! P1870: the window description of the path with Lebesgue height and position of its maximum, as an identity of integrals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open MoT MoT.S04L1 MoT.S24N8A MoT.Pf.S24_N7 CriticalFK.P35

/-- Average over the two tails below `B`. -/
def mix (B : ℝ) (T : ℝ≥0) (G : C(ℝ, ℝ) → ℝ≥0∞) (x : MoT.HalfPath) : ℝ≥0∞ := ∫⁻ z, G (glued B T (x, z)) ∂V3.prod V3

/-- The middle pieces which stay below `B`. -/
def low (B : ℝ) (T : ℝ≥0) : Set MoT.HalfPath := {x | ∀ t ≤ 2 * T, x t ≤ B}

theorem measurable_mix (B : ℝ) (T : ℝ≥0) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) : Measurable (mix B T G) :=
  (hG.comp (measurable_glued B T)).lintegral_prod_right'

theorem measurableSet_low (B : ℝ) (T : ℝ≥0) : MeasurableSet (low B T) := by
  have h : IsClosed (low B T) := by
    have e : low B T = ⋂ t ∈ Iic (2 * T), {x : MoT.HalfPath | x t ≤ B} := by ext x; simp [low]
    rw [e]
    exact isClosed_biInter fun t _ => isClosed_le (continuous_eval_const t) continuous_const
  exact h.measurableSet

theorem stop_zero (T : ℝ≥0) (x : MoT.HalfPath) : stopPath T x 0 = x 0 := by
  change x (min 0 T) = _; rw [min_eq_left zero_le]
theorem stop_end (T : ℝ≥0) (x : MoT.HalfPath) : stopPath T x T = x T := by
  change x (min T T) = _; rw [min_self]

theorem mix_stop (B : ℝ) (T : ℝ≥0) (G : C(ℝ, ℝ) → ℝ≥0∞) (x : MoT.HalfPath) : mix B T G (stopPath (2 * T) x) = mix B T G x := by
  unfold mix
  refine lintegral_congr fun z => ?_
  unfold glued
  simp only [stop_zero, stop_end, glue_stop]

theorem low_stop (B : ℝ) (T : ℝ≥0) (x : MoT.HalfPath) : stopPath (2 * T) x ∈ low B T ↔ x ∈ low B T := by
  refine forall₂_congr fun t ht => ?_
  change x (min t (2 * T)) ≤ B ↔ _
  rw [min_eq_left ht]

/-- The integrand of the window: the weight of the right end, the barrier, the tails. -/
def win (B : ℝ) (T : ℝ≥0) (G : C(ℝ, ℝ) → ℝ≥0∞) (x : MoT.HalfPath) : ℝ≥0∞ :=
  (low B T).indicator (fun x => ENNReal.ofReal (B - x (2 * T)) * mix B T G x) x

theorem measurable_win (B : ℝ) (T : ℝ≥0) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) : Measurable (win B T G) :=
  ((((measurable_eval (2 * T)).const_sub B).ennreal_ofReal).mul (measurable_mix B T hG)).indicator (measurableSet_low B T)

theorem win_stop (B : ℝ) (T : ℝ≥0) (G : C(ℝ, ℝ) → ℝ≥0∞) (x : MoT.HalfPath) : win B T G (stopPath (2 * T) x) = win B T G x := by
  unfold win
  by_cases h : x ∈ low B T
  · rw [indicator_of_mem h, indicator_of_mem ((low_stop B T x).2 h), stop_end, mix_stop]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt (low_stop B T x).1 h)]

theorem refl_up (x : ℝ) {F : MoT.HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (refl x w) ∂MoT.wiener = ∫⁻ w, F (up x w) ∂MoT.wiener := by
  have m : Measurable fun w => F (up x w) := hF.comp (measurable_up2.comp measurable_prodMk_left)
  rw [← mp_neg1.lintegral_comp m]
  refine lintegral_congr fun w => congrArg F ?_
  ext t
  change x - w t = x + -w t
  ring

/-- The Markov step for one height. -/
theorem window_one (B : ℝ) (T : ℝ≥0) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * ∫⁻ z, G (shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2))) ∂V3.prod V3 =
      ∫⁻ w, win B T G (up (B - r) w) ∂MoT.wiener := by
  have hv := axis_ne hr
  have hn := nrm_axis hr.le
  let J : MoT.HalfPath × MoT.HalfPath × MoT.HalfPath → ℝ≥0∞ := fun p => G (glue T (refl B p.1, refl B p.2.1, refl B p.2.2))
  have mJ : Measurable J := (hG.comp (measurable_glue T)).comp
    (((measurable_refl B).comp measurable_fst).prodMk (((measurable_refl B).comp measurable_snd.fst).prodMk
      ((measurable_refl B).comp measurable_snd.snd)))
  let Ψ : MoT.HalfPath × MoT.HalfPath → ℝ≥0∞ := fun p => ∫⁻ w', J (fullPath (axis r) w', p.1, p.2) ∂V3
  have mF := measurable_fullPath (axis r)
  have mJ2 : Measurable fun q : (MoT.HalfPath × MoT.HalfPath) × (Fin 3 → MoT.HalfPath) => J (fullPath (axis r) q.2, q.1.1, q.1.2) := by
    have g1 : Measurable fun q : (MoT.HalfPath × MoT.HalfPath) × (Fin 3 → MoT.HalfPath) => q.2 := measurable_snd
    have g2 : Measurable fun q : (MoT.HalfPath × MoT.HalfPath) × (Fin 3 → MoT.HalfPath) => q.1 := measurable_fst
    have g3 := mJ.comp ((mF.comp g1).prodMk (g2.fst.prodMk g2.snd))
    exact g3
  have mΨ : Measurable Ψ := by
    have g := mJ2.lintegral_prod_right' (ν := V3)
    exact g
  have f1 : Measurable fun q : (Fin 3 → MoT.HalfPath) × (Fin 3 → MoT.HalfPath) => q.1 := measurable_fst
  have f2 : Measurable fun q : (Fin 3 → MoT.HalfPath) × (Fin 3 → MoT.HalfPath) => q.2 := measurable_snd
  have hM := fullPath_markov hv (2 * T) mΨ
  rw [hn] at hM
  have Jstop (a b c : MoT.HalfPath) : J (a, stopPath (2 * T) b, c) = J (a, b, c) := by
    have e : refl B (stopPath (2 * T) b) = stopPath (2 * T) (refl B b) := rfl
    change G (glue T (_, refl B (stopPath (2 * T) b), _)) = _
    rw [e, glue_stop]
  have mL : Measurable fun q : (Fin 3 → MoT.HalfPath) × (Fin 3 → MoT.HalfPath) =>
      J (fullPath (axis r) q.2, fullPath (axis r) q.1, S04L1.shiftPath (2 * T) (fullPath (axis r) q.1)) := by
    have g := mJ.comp ((mF.comp f2).prodMk ((mF.comp f1).prodMk ((measurable_shiftPath (2 * T)).comp (mF.comp f1))))
    exact g
  have s1 : ∫⁻ z, G (shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2))) ∂V3.prod V3 =
      ∫⁻ w, Ψ (stopPath (2 * T) (fullPath (axis r) w), S04L1.shiftPath (2 * T) (fullPath (axis r) w)) ∂V3 := by
    have e : ∫⁻ w, Ψ (stopPath (2 * T) (fullPath (axis r) w), S04L1.shiftPath (2 * T) (fullPath (axis r) w)) ∂V3 =
        ∫⁻ q, J (fullPath (axis r) q.2, fullPath (axis r) q.1, S04L1.shiftPath (2 * T) (fullPath (axis r) q.1)) ∂V3.prod V3 := by
      rw [lintegral_prod _ mL.aemeasurable]
      simp only [Ψ, Jstop]
    rw [e]
    refine lintegral_congr fun z => ?_
    rw [shift_depth]
  rw [s1, hM, ← refl_up (B - r) (measurable_win B T hG), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [zero_ae] with b hb
  have er (t : ℝ≥0) : refl (B - r) b t = B - (r + b t) := by change B - r - b t = _; ring
  have mJ4 : Measurable fun q : (Fin 3 → MoT.HalfPath) × (Fin 3 → MoT.HalfPath) =>
      J (fullPath (axis r) q.1, lin 1 0 r b, fullPath (axis (r + b (2 * T))) q.2) := by
    have g0 : Measurable fun _ : (Fin 3 → MoT.HalfPath) × (Fin 3 → MoT.HalfPath) => lin 1 0 r b := measurable_const
    have g := mJ.comp ((mF.comp f1).prodMk (g0.prodMk ((measurable_fullPath (axis (r + b (2 * T)))).comp f2)))
    exact g
  have eG : ∫⁻ w, Ψ (stopPath (2 * T) (lin 1 0 r b), fullPath (axis (r + b (2 * T))) w) ∂V3 = mix B T G (refl (B - r) b) := by
    have e : ∫⁻ w, Ψ (stopPath (2 * T) (lin 1 0 r b), fullPath (axis (r + b (2 * T))) w) ∂V3 =
        ∫⁻ q, J (fullPath (axis r) q.1, lin 1 0 r b, fullPath (axis (r + b (2 * T))) q.2) ∂V3.prod V3 := by
      rw [lintegral_prod_symm _ mJ4.aemeasurable]
      simp only [Ψ, Jstop]
    rw [e]
    refine lintegral_congr fun z => congrArg G ?_
    unfold glued tail
    have a1 : B - refl (B - r) b 0 = r := by rw [er, hb]; ring
    have a2 : B - refl (B - r) b (2 * T) = r + b (2 * T) := by rw [er]; ring
    have a3 : refl (B - r) b = refl B (lin 1 0 r b) := by
      ext t
      rw [er]
      change _ = B - (r + √1 * b t + 0 * _)
      rw [Real.sqrt_one]; ring
    simp only [a1, a2]
    rw [← a3]
  rw [eG]
  unfold win MoT.Pf.S17_N17W.dens
  by_cases h : ∀ s ≤ 2 * T, 0 ≤ r + b s
  · have h' : refl (B - r) b ∈ low B T := fun t ht => by rw [er]; linarith [h t ht]
    rw [ite_eq_left h, indicator_of_mem h', er, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
    congr 2
    field_simp; ring
  · have h' : refl (B - r) b ∉ low B T := fun h1 => h fun t ht => by
      have := h1 t ht; rw [er] at this; linarith
    rw [ite_eq_right h, indicator_of_notMem h', zero_mul, mul_zero]

/-- **The window description** of the path below `B`. -/
theorem window_eq (B : ℝ) (T : ℝ≥0) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, G X ∂pathOn (Iio B) = 2 * ∫⁻ x : ℝ, ENNReal.ofReal (B - x) * ∫⁻ w, win B T G (up x w) ∂MoT.wiener := by
  have mw : Measurable fun x : ℝ => ∫⁻ w, win B T G (up x w) ∂MoT.wiener :=
    ((measurable_win B T hG).comp measurable_up2).lintegral_prod_right'
  have mF : Measurable fun x : ℝ => ENNReal.ofReal (B - x) * ∫⁻ w, win B T G (up x w) ∂MoT.wiener :=
    ((measurable_id.const_sub B).ennreal_ofReal).mul mw
  rw [base_eq B T hG, ← lintegral_affine (neg_ne_zero.2 one_ne_zero) B mF, abs_neg, abs_one, ENNReal.ofReal_one, one_mul,
    ← lintegral_indicator measurableSet_Ioi]
  congr 1
  refine lintegral_congr fun r => ?_
  have e : B + r * -1 = B - r := by ring
  rw [e, sub_sub_cancel]
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.2 hr), mul_assoc, window_one B T hG hr]
  · rw [indicator_of_notMem (by simpa using hr), ENNReal.ofReal_of_nonpos (not_lt.1 hr), zero_mul]

end CriticalFK.P1870
