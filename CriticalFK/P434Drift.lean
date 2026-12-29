import IGBlueprint.Lib.N8_2FarSetup
import IGBlueprint.Lib.N8_2FinLip

/-! P434, part 2 (`S41.Q9_curve`): the drift of a far left mark, truncated at a deterministic level and at a deterministic time. It is bounded and
Lipschitz in the reciprocal of the mark, for EVERY sample (`quadInt_far_sub_le`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P434
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_1 InteractingSLE InteractingSLE.Girsanov InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow

/-- Truncation of a reciprocal gap: `min (1/G) (1/d) = 1 / max G d`; Lipschitz in `(G, d)`. -/
theorem abs_inv_max_sub_le {G G' d d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    |(max G d)⁻¹ - (max G' d')⁻¹| ≤ (|G - G'| + |d - d'|) / (d * d') := by
  have h1 : 0 < max G d := lt_max_of_lt_right hd
  have h2 : 0 < max G' d' := lt_max_of_lt_right hd'
  rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2)]
  have h3 : |max G' d' - max G d| ≤ |G - G'| + |d - d'| := by
    rw [abs_sub_comm]
    refine (abs_max_sub_max_le_max G d G' d').trans (max_le ?_ ?_)
    · linarith [abs_nonneg (d - d')]
    · linarith [abs_nonneg (G - G')]
  exact div_le_div₀ (by positivity) h3 (mul_pos hd hd') (mul_le_mul (le_max_right _ _) (le_max_right _ _) hd'.le h1.le)

theorem clampR_neg_div {a G d : ℝ} (ha : 0 ≤ a) (hG : 0 < G) (hd : 0 < d) :
    clampR (a / d) (a * G⁻¹) = a * (max G d)⁻¹ := by
  have h0 : 0 ≤ a * G⁻¹ := by positivity
  have hm : -(a / d) ≤ min (a / d) (a * G⁻¹) := (neg_nonpos.2 (by positivity)).trans (le_min (by positivity) h0)
  rw [clampR, max_eq_right hm]
  rcases le_total G d with h | h
  · rw [max_eq_right h, min_eq_left, div_eq_mul_inv]
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hG h) ha
  · rw [max_eq_left h, min_eq_right]
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hd h) ha

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : Ω → Drive} {q : ℝ} {w : Word}

/-- The drift of the mark `x` of weight `-1`, cut at the level `1/(d√q)` and at the time `T`. -/
def farDrift (q : ℝ) (w : Word) (X : Ω → Drive) (T : ℝ≥0) (d x : ℝ) : ℝ≥0 → Ω → ℝ :=
  cutAt (fun s ω => clampR ((√q)⁻¹ / d) (gridLim (thInt q w (N8_2Up.farLeft w x (-1)) X) s ω)) T

theorem far_props (hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t))
    (hXc : ∀ ω, Continuous (X ω).W) (T : ℝ≥0) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    IsStronglyProgressive 𝓗 (farDrift q w X T d x) ∧ IsRiemannRegular P (farDrift q w X T d x) ∧
      (∀ t ω, |farDrift q w X T d x t ω| ≤ (√q)⁻¹ / d) := by
  have hm : 0 ≤ (√q)⁻¹ / d := by positivity
  have hprog : IsStronglyProgressive 𝓗 (gridLim (thInt q w (N8_2Up.farLeft w x (-1)) X)) :=
    isStronglyProgressive_gridLim (measurable_thInt hXa hXc)
  have hb : ∀ t ω, |clampR ((√q)⁻¹ / d) (gridLim (thInt q w (N8_2Up.farLeft w x (-1)) X) t ω)| ≤ (√q)⁻¹ / d :=
    fun t ω => abs_clampR_le hm _
  refine ⟨isStronglyProgressive_cutAt (fun i => (continuous_clampR _).comp_stronglyMeasurable (hprog i)) T,
    isRiemannRegular_cutAt (Eventually.of_forall fun ω => ?_) T, fun t ω => ?_⟩
  · filter_upwards [ae_goodTimes (q := q) (w := w) (v := N8_2Up.farLeft w x (-1)) hXc ω] with u hu
    rcases le_or_gt u 0 with h0 | h0
    · rw [Real.toNNReal_of_nonpos h0]
      have e : Iic (0 : ℝ≥0) = {0} := by ext s; simp
      rw [e]; exact continuousWithinAt_singleton
    · exact ((continuous_clampR _).continuousAt.comp (continuousAt_gridLim_thInt hXc (hu h0))).continuousWithinAt
  · refine (abs_cutAt_le hb T t ω).trans (le_of_eq (abs_of_nonneg hm))

/-- The value of the drift at almost every time. -/
theorem far_value (hq : 0 < q) (hXc : ∀ ω, Continuous (X ω).W) (T : ℝ≥0) {d : ℝ} (hd : 0 < d) (x : ℝ) (ω : Ω) :
    ∀ᵐ u : ℝ, 0 < u → farDrift q w X T d x u.toNNReal ω =
      if u.toNNReal < T ∧ (u.toNNReal : ℝ≥0∞) < (X ω).life then
        (√q)⁻¹ * (max ((X ω).realDriver u - limg (X ω).realDriver x u) d)⁻¹ else 0 := by
  have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
  filter_upwards [ae_goodTimes (q := q) (w := w) (v := N8_2Up.farLeft w x (-1)) hXc ω] with u hu h0
  have hs := hu h0
  have hsu : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ h0.le
  unfold farDrift
  by_cases hT : u.toNNReal < T
  swap
  · rw [cutAt_of_le (not_lt.1 hT), ite_eq_right fun h => hT h.1]
  rw [cutAt_of_lt hT, gridLim_eq (continuousAt_thInt hXc hs)]
  by_cases hl : (u.toNNReal : ℝ≥0∞) < (X ω).life
  swap
  · rw [ite_eq_right fun h => hl h.2]
    simp only [thInt, hl, ↓reduceIte]
    unfold clampR
    rw [min_eq_right (by positivity), max_eq_right (neg_nonpos.2 (by positivity))]
  rw [ite_eq_left ⟨hT, hl⟩]
  have hG0 : limg (X ω).realDriver x u ≤ (X ω).realDriver u := by
    have := le_rightImg (w := fun s => -(X ω).realDriver s) hg.neg (-x) h0.le
    unfold limg; linarith
  have hne : (X ω).realDriver u ≠ limg (X ω).realDriver x u := by
    rcases hs with ⟨-, h3⟩ | h4
    · have hlast : w.left.length < (N8_2Up.farLeft w x (-1)).left.length := by
        show w.left.length < (w.left ++ [(x, (-1 : ℝ))]).length
        simp
      have h := mem_iInter.1 h3.1 ⟨w.left.length, hlast⟩
      have ex : (N8_2Up.farLeft w x (-1)).xL ⟨w.left.length, hlast⟩ = x := by
        show ((w.left ++ [(x, (-1 : ℝ))]).get ⟨w.left.length, hlast⟩).1 = x
        simp
      rw [ex] at h
      have h' : (X ω).realDriver ((u.toNNReal : ℝ≥0) : ℝ) ≠ limg (X ω).realDriver x ((u.toNNReal : ℝ≥0) : ℝ) := h
      rwa [hsu] at h'
    · exact absurd hl (not_lt.2 (le_of_lt h4))
  have hG : 0 < (X ω).realDriver u - limg (X ω).realDriver x u := sub_pos.2 (lt_of_le_of_ne hG0 hne.symm)
  have e : thInt q w (N8_2Up.farLeft w x (-1)) X u.toNNReal ω =
      (√q)⁻¹ * ((X ω).realDriver u - limg (X ω).realDriver x u)⁻¹ := by
    simp only [thInt, hl, ↓reduceIte, thetaRaw, N8_2FarDrift.wdrift_sub_farLeft, hsu]
    rw [div_eq_mul_inv]; ring
  rw [e, clampR_neg_div (by positivity) hG hd]

/-- **The drifts of two marks**: `x, y < 0`, levels `d = |x|/2`; the energy of the difference is at most `T (3/√q)² (6 |1/x - 1/y|)²`, written with a
simple constant. -/
theorem quadInt_far_sub_le (hq : 0 < q) (hXc : ∀ ω, Continuous (X ω).W) (T : ℝ≥0) {x y : ℝ} (hx : x < 0) (hy : y < 0)
    (t : ℝ≥0) (ω : Ω) :
    quadInt (fun s ω => farDrift q w X T (-x / 2) x s ω - farDrift q w X T (-y / 2) y s ω) t ω ≤
      T * ((√q)⁻¹ * (6 * |(-x)⁻¹ - (-y)⁻¹|)) ^ 2 := by
  have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
  set c := ((√q)⁻¹ * (6 * |(-x)⁻¹ - (-y)⁻¹|)) ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hd : 0 < -x / 2 := by linarith
  have hd' : 0 < -y / 2 := by linarith
  have hx0 : x ≠ 0 := hx.ne
  have hy0 : y ≠ 0 := hy.ne
  -- the pointwise bound
  have hpt : ∀ᵐ u : ℝ, u ∈ Ioc (0 : ℝ) t → (farDrift q w X T (-x / 2) x u.toNNReal ω - farDrift q w X T (-y / 2) y u.toNNReal ω) ^ 2 ≤
      (Iio (T : ℝ)).indicator (fun _ => c) u := by
    filter_upwards [far_value (w := w) hq hXc T hd x ω, far_value (w := w) hq hXc T hd' y ω] with u h1 h2 hu
    rw [h1 hu.1, h2 hu.1]
    split_ifs with h
    · have huT : u ∈ Iio (T : ℝ) := by
        have := h.1; rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1.le] at this; exact this
      rw [indicator_of_mem huT, hc, ← mul_sub, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_inv_max_sub_le hd hd').trans ?_) 2
      have hL : |((X ω).realDriver u - limg (X ω).realDriver x u) - ((X ω).realDriver u - limg (X ω).realDriver y u)| ≤ |x - y| := by
        have := N8_2Fin.rightImg_near (W := fun s => -(X ω).realDriver s) (W' := fun s => -(X ω).realDriver s) hg.neg hg.neg
          (t := u) (ε := 0) hu.1.le le_rfl (fun s _ => by simp) (-x) (-y)
        unfold limg
        rw [show (X ω).realDriver u - -rightImg (fun s => -(X ω).realDriver s) (-x) u -
          ((X ω).realDriver u - -rightImg (fun s => -(X ω).realDriver s) (-y) u) =
          rightImg (fun s => -(X ω).realDriver s) (-x) u - rightImg (fun s => -(X ω).realDriver s) (-y) u by ring]
        refine this.trans (le_of_eq ?_)
        rw [zero_add, show -x - -y = -(x - y) by ring, abs_neg]
      have e1 : |-x / 2 - -y / 2| = |x - y| / 2 := by
        rw [show -x / 2 - -y / 2 = -((x - y) / 2) by ring, abs_neg, abs_div, abs_two]
      have e2 : |(-x)⁻¹ - (-y)⁻¹| = |x - y| / (x * y) := by
        rw [show (-x)⁻¹ - (-y)⁻¹ = (x - y) / (x * y) by field_simp; ring, abs_div, abs_of_pos (mul_pos_of_neg_of_neg hx hy)]
      rw [e1, e2, div_le_iff₀ (mul_pos hd hd')]
      have hxy := mul_pos_of_neg_of_neg hx hy
      have : 6 * (|x - y| / (x * y)) * (-x / 2 * (-y / 2)) = 3 / 2 * |x - y| := by field_simp; ring
      rw [this]; linarith
    · rw [sub_zero, zero_pow two_ne_zero]; exact indicator_nonneg (fun _ _ => hc0) _
  unfold quadInt
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hi : IntegrableOn ((Iio (T : ℝ)).indicator fun _ => c) (Ioc (0 : ℝ) t) :=
    (integrableOn_const (by simp)).indicator measurableSet_Iio
  calc _ ≤ ∫ u in Ioc (0 : ℝ) t, (Iio (T : ℝ)).indicator (fun _ => c) u :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi ((ae_restrict_iff' measurableSet_Ioc).2 hpt)
    _ = ∫ u in Ioc (0 : ℝ) t ∩ Iio (T : ℝ), c := setIntegral_indicator measurableSet_Iio
    _ ≤ ∫ u in Ioc (0 : ℝ) T, c := setIntegral_mono_set (integrableOn_const (by simp)) (ae_of_all _ fun _ => hc0)
        (Eventually.of_forall fun u hu => ⟨hu.1.1, (mem_Iio.1 hu.2).le⟩)
    _ = T * c := by simp

/-- The energy of one drift. -/
theorem quadInt_far_le (hq : 0 < q) (hXc : ∀ ω, Continuous (X ω).W) (T : ℝ≥0) {x : ℝ} (hx : x < 0) (t : ℝ≥0) (ω : Ω) :
    quadInt (farDrift q w X T (-x / 2) x) t ω ≤ T * ((√q)⁻¹ * (6 * (-x)⁻¹)) ^ 2 := by
  have hd : 0 < -x / 2 := by linarith
  set c := ((√q)⁻¹ * (6 * (-x)⁻¹)) ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hx' : 0 < (-x)⁻¹ := inv_pos.2 (by linarith)
  have hpt : ∀ᵐ u : ℝ, u ∈ Ioc (0 : ℝ) t → farDrift q w X T (-x / 2) x u.toNNReal ω ^ 2 ≤
      (Iio (T : ℝ)).indicator (fun _ => c) u := by
    filter_upwards [far_value (w := w) hq hXc T hd x ω] with u h1 hu
    rw [h1 hu.1]
    split_ifs with h
    · have huT : u ∈ Iio (T : ℝ) := by
        have := h.1; rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1.le] at this; exact this
      rw [indicator_of_mem huT, hc]
      refine pow_le_pow_left₀ (mul_nonneg (by positivity) (inv_nonneg.2 (le_max_of_le_right hd.le))) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
      calc _ ≤ (-x / 2)⁻¹ := inv_anti₀ hd (le_max_right _ _)
        _ = 2 * (-x)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := by linarith
    · rw [zero_pow two_ne_zero]; exact indicator_nonneg (fun _ _ => hc0) _
  unfold quadInt
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hi : IntegrableOn ((Iio (T : ℝ)).indicator fun _ => c) (Ioc (0 : ℝ) t) :=
    (integrableOn_const (by simp)).indicator measurableSet_Iio
  calc _ ≤ ∫ u in Ioc (0 : ℝ) t, (Iio (T : ℝ)).indicator (fun _ => c) u :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi ((ae_restrict_iff' measurableSet_Ioc).2 hpt)
    _ = ∫ u in Ioc (0 : ℝ) t ∩ Iio (T : ℝ), c := setIntegral_indicator measurableSet_Iio
    _ ≤ ∫ u in Ioc (0 : ℝ) T, c := setIntegral_mono_set (integrableOn_const (by simp)) (ae_of_all _ fun _ => hc0)
        (Eventually.of_forall fun u hu => ⟨hu.1.1, (mem_Iio.1 hu.2).le⟩)
    _ = T * c := by simp

/-- **The cut drift is the raw drift** while the image of the mark has distance at least `d` from the driver. -/
theorem drift_far_eq (hq : 0 < q) (hXc : ∀ ω, Continuous (X ω).W) {T : ℝ≥0} {d : ℝ} (hd : 0 < d) {x : ℝ} {ω : Ω} {t : ℝ≥0}
    (htT : t ≤ T) (ht : (t : ℝ≥0∞) < (X ω).life)
    (hgap : ∀ u ∈ Ioc (0 : ℝ) t, d ≤ (X ω).realDriver u - limg (X ω).realDriver x u) :
    drift (farDrift q w X T d x) t ω = ∫ s in (0 : ℝ)..t, thetaRaw q w (N8_2Up.farLeft w x (-1)) (X ω).realDriver s := by
  unfold drift
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le t.coe_nonneg]
  filter_upwards [far_value (w := w) hq hXc T hd x ω, ae_ne_real (T : ℝ)] with u hu hne hut
  have hsu : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hut.1.le
  have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hut.2
  have hlt : u.toNNReal < T := lt_of_le_of_ne (hle.trans htT) fun h => hne (by rw [← h, hsu])
  have hl : (u.toNNReal : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (by exact_mod_cast hle) ht
  rw [hu hut.1, ite_eq_left ⟨hlt, hl⟩, max_eq_left (hgap u hut), thetaRaw, N8_2FarDrift.wdrift_sub_farLeft, div_eq_mul_inv]
  ring

end CriticalFK.P434
