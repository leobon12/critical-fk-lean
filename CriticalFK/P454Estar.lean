import CriticalFK.P454Overshoot

/-! P454, step 8: `∫_0^∞ (1/√x - x/((x+a) F x b)) dx = π F a b`, the rate of the exponential times tends to infinity. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P454

lemma Fm (b : ℝ) : Measurable fun x => F x b := F_measurable.comp (by fun_prop : Measurable fun x : ℝ => (x, b))

lemma rate_zero {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (R l x / (x + a) * (F x l / √x)) = ENNReal.ofReal (1 - √a / F a l) := by
  let b : ℕ → ℝ := fun k => l / ((k : ℝ) + 2)
  have hb (k : ℕ) : 0 < b k := by simp only [b]; positivity
  have hbl (k : ℕ) : b k < l := by
    simp only [b]; rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hbm : Antitone b := fun i j h => by
    simp only [b]
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have hb0 : Tendsto b atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hz (k : ℕ) : 0 ≤ 1 - b k / l := by have := (div_lt_one hl).2 (hbl k); linarith
  have h1 := lintegral_tendsto_of_tendsto_of_monotone (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun k x => ENNReal.ofReal ((1 - b k / l) * (R l x / (x + a)) * (F x l / F x (b k))))
    (F := fun x => ENNReal.ofReal (R l x / (x + a) * (F x l / √x)))
    (fun k => (((measurable_const.mul ((R_meas l).div (by fun_prop))).mul
      ((Fm l).div (Fm (b k)))).ennreal_ofReal).aemeasurable) ?_ ?_
  · refine tendsto_nhds_unique h1 ?_
    simp only [rate_identity hl (hb _) (hbl _) ha]
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.sub (Tendsto.div_const ?_ _))
    rcases ha.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero]
      simp only [F_zero_left (hb _)]
      have := (Real.continuous_sqrt.tendsto 0).comp hb0
      simpa [Function.comp_def] using this
    · rw [← F_zero_right h]
      exact F_tendsto (.of_forall fun _ => ha) (.of_forall fun k => (hb k).le) (by linarith) ha le_rfl
        tendsto_const_nhds hb0
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx i j hij
    have hx : 0 < x := hx
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 ≤ R l x / (x + a) := div_nonneg (R_nonneg hl hx.le) (by linarith)
    have h3 : b j / l ≤ b i / l := by have := hbm hij; gcongr
    have h4 : F x (b j) ≤ F x (b i) := F_mono hx.le (hb j).le (by linarith [hb j]) le_rfl (hbm hij)
    have h5 := F_pos x (b j)
    have h6 := F_pos x l
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) h2) (by gcongr) (by have := F_pos x (b i); positivity)
      (mul_nonneg (hz j) h2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 0 < x := hx
    refine ENNReal.tendsto_ofReal ?_
    have h2 : Tendsto (fun k => F x (b k)) atTop (𝓝 √x) := by
      rw [← F_zero_right hx]
      exact F_tendsto (.of_forall fun _ => hx.le) (.of_forall fun k => (hb k).le) (by linarith) hx.le le_rfl
        tendsto_const_nhds hb0
    have h3 : Tendsto (fun k => 1 - b k / l) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hb0.div_const l)
    have := (h3.mul_const (R l x / (x + a))).mul (tendsto_const_nhds.div h2 (Real.sqrt_pos.2 hx).ne' :
      Tendsto (fun k => F x l / F x (b k)) atTop (𝓝 (F x l / √x)))
    simpa using this

lemma rate_all {l a b : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbl : b < l) (h : 0 < a + b) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - b / l) * (R l x / (x + a)) * (F x l / F x b)) =
      ENNReal.ofReal (1 - F a b / F a l) := by
  rcases hb.eq_or_lt with h' | h'
  · subst h'
    have h : 0 < a := by linarith
    rw [F_zero_right h, ← rate_zero hl ha]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [F_zero_right hx]; simp
  · exact rate_identity hl h' hbl ha

lemma real_of_l {f : ℝ → ℝ} {c : ℝ} (hf : Measurable f) (h0 : ∀ x > 0, 0 ≤ f x) (hc : 0 ≤ c)
    (h : ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) = ENNReal.ofReal c) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi 0, f x = c := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := (ae_restrict_mem measurableSet_Ioi).mono fun x hx => h0 x hx
  constructor
  · refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn, h]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable, h, ENNReal.toReal_ofReal hc]

/-- The integrand. -/
def B (a b x : ℝ) : ℝ := 1 / √x - x / ((x + a) * F x b)

lemma B_meas (a b : ℝ) : Measurable (B a b) := by
  unfold B
  exact (measurable_const.div Real.continuous_sqrt.measurable).sub
    (measurable_id.div ((measurable_id.add_const a).mul (Fm b)))

lemma part_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    0 ≤ x / ((x + a) * F x b) ∧ x / ((x + a) * F x b) ≤ 1 / √x := by
  have h1 := F_pos x b
  have h2 := sqrt_le_F_left hx hb
  have h3 := Real.sqrt_pos.2 hx
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) h3, one_mul]
  exact mul_le_mul (by linarith) h2 h3.le (by linarith)

lemma B_nonneg {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) : 0 ≤ B a b x :=
  sub_nonneg.2 (part_le ha hb hx).2

/-- The weight. -/
def J (l x : ℝ) : ℝ := R l x / x * F x l

lemma J_int {l a b : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbl : b < l) (h : 0 < a + b) :
    IntegrableOn (fun x => J l x * B a b x) (Ioi 0) ∧
      ∫ x in Ioi 0, J l x * B a b x = (F a b / F a l - b / l) / (1 - b / l) := by
  have hz : 0 < 1 - b / l := by have := (div_lt_one hl).2 hbl; linarith
  have mJ : Measurable (J l) := by unfold J; exact ((R_meas l).div measurable_id).mul (Fm l)
  have J0 (x : ℝ) (hx : 0 < x) : 0 ≤ J l x :=
    mul_nonneg (div_nonneg (R_nonneg hl hx.le) hx.le) (F_pos _ _).le
  have m1 : Measurable fun x => J l x * (1 / √x) := mJ.mul (measurable_const.div Real.continuous_sqrt.measurable)
  have m2 : Measurable fun x => J l x * (x / ((x + a) * F x b)) :=
    mJ.mul (measurable_id.div ((measurable_id.add_const a).mul (Fm b)))
  obtain ⟨i1, e1⟩ := real_of_l m1 (fun x hx => mul_nonneg (J0 x hx) (by positivity)) zero_le_one (by
    have := rate_zero hl le_rfl
    simp only [Real.sqrt_zero, zero_div, sub_zero, add_zero] at this
    rw [← this]
    refine lintegral_congr fun x => ?_
    congr 1; unfold J; ring)
  have hF1 : F a b / F a l ≤ 1 := (div_le_one (F_pos _ _)).2 (F_mono ha hb h le_rfl hbl.le)
  obtain ⟨i2, e2⟩ := real_of_l (f := fun x => (1 - b / l) * (J l x * (x / ((x + a) * F x b)))) (m2.const_mul _)
    (fun x hx => mul_nonneg hz.le (mul_nonneg (J0 x hx) (part_le ha hb hx).1)) (sub_nonneg.2 hF1) (by
      rw [← rate_all hl ha hb hbl h]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      have := F_pos x b
      congr 1; unfold J; field_simp)
  have i2' : IntegrableOn (fun x => J l x * (x / ((x + a) * F x b))) (Ioi 0) := by
    have := i2.const_mul (1 - b / l)⁻¹
    refine this.congr (ae_of_all _ fun x => ?_)
    exact inv_mul_cancel_left₀ hz.ne' _
  rw [integral_const_mul] at e2
  have e : (fun x => J l x * B a b x) = fun x => J l x * (1 / √x) - J l x * (x / ((x + a) * F x b)) := by
    funext x; unfold B; ring
  rw [e]
  refine ⟨i1.sub i2', ?_⟩
  rw [integral_sub i1 i2', e1]
  have : ∫ x in Ioi 0, J l x * (x / ((x + a) * F x b)) = (1 - F a b / F a l) / (1 - b / l) := by
    rw [eq_div_iff hz.ne', mul_comm]; exact e2
  rw [this, eq_div_iff hz.ne', sub_mul, div_mul_cancel₀ _ hz.ne']; ring

lemma J_form {l x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    Real.pi * √l * J l x = F (x / l) 1 / (1 + (x / l) ^ 2) := by
  have h1 : F x l = √l * F (x / l) 1 := by
    rw [← F_smul hl (by positivity) zero_le_one (by positivity)]; congr 1 <;> field_simp
  have h2 : √l * √l = l := Real.mul_self_sqrt hl.le
  unfold J R
  rw [h1]
  have e : Real.pi * √l * (l * x / (Real.pi * (l ^ 2 + x ^ 2)) / x * (√l * F (x / l) 1)) =
      (√l * √l) * (l / (l ^ 2 + x ^ 2)) * F (x / l) 1 := by field_simp
  rw [e, h2]; field_simp

lemma F_growth {r : ℝ} (hr : 0 ≤ r) : F r 1 / (1 + r ^ 2) ≤ 2 * F 1 1 := by
  have h0 := F_pos 1 1
  have h1 : F r 1 ≤ √(1 + r) * F 1 1 := by
    rw [← F_smul (by linarith) zero_le_one zero_le_one (by norm_num)]
    exact F_mono hr zero_le_one (by linarith) (by linarith) (by linarith)
  have h2 : √(1 + r) ≤ 1 + r := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h3 : √(1 + r) ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  nlinarith

/-- **The identity (E*) in integrated form.** -/
theorem B_lint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (B a b x) = ENNReal.ofReal (Real.pi * F a b) := by
  let l : ℕ → ℝ := fun n => (n : ℝ) + (b + 1)
  have hl (n : ℕ) : 0 < l n := by simp only [l]; positivity
  have hbl (n : ℕ) : b < l n := by simp only [l]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ll : Tendsto l atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have mJ (n : ℕ) : Measurable (J (l n)) := by unfold J; exact ((R_meas _).div measurable_id).mul (Fm _)
  let g : ℕ → ℝ → ℝ := fun n x => Real.pi * √(l n) * (J (l n) x * B a b x)
  have hg (n : ℕ) (x : ℝ) (hx : 0 < x) : g n x = F (x / l n) 1 / (1 + (x / l n) ^ 2) * B a b x := by
    simp only [g]; rw [← mul_assoc, J_form (hl n) hx]
  have mg (n : ℕ) : Measurable (g n) := ((mJ n).mul (B_meas a b)).const_mul _
  have g0 (n : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ g n x := by
    rw [hg n x hx]; have := F_pos (x / l n) 1; have := B_nonneg ha hb hx; positivity
  have ig (n : ℕ) : IntegrableOn (g n) (Ioi 0) := (J_int (hl n) ha hb (hbl n) h).1.const_mul _
  have lb : Tendsto (fun n => b / l n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ll
  have lsq : Tendsto (fun n => √(l n) * (b / l n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => b / √(l n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ll)
    refine h1.congr fun n => ?_
    have h2 := Real.sqrt_pos.2 (hl n)
    have h3 : √(l n) * √(l n) = l n := Real.mul_self_sqrt (hl n).le
    rw [div_eq_iff h2.ne', mul_div_assoc', div_mul_eq_mul_div, eq_div_iff (hl n).ne']
    linear_combination (-b) * h3
  have lF : Tendsto (fun n => √(l n) / F a (l n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => F (a / l n) 1) atTop (𝓝 (F 0 1)) :=
      F_tendsto (l := atTop) (a := fun n => a / l n) (b := fun _ => 1) (.of_forall fun n => div_nonneg ha (hl n).le) (.of_forall fun _ => zero_le_one) (by norm_num) le_rfl
        zero_le_one (tendsto_const_nhds.div_atTop ll) tendsto_const_nhds
    rw [F_zero_left one_pos, Real.sqrt_one] at h1
    have h2 := h1.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine h2.congr fun n => ?_
    have h3 : F a (l n) = √(l n) * F (a / l n) 1 := by
      rw [← F_smul (hl n) (div_nonneg ha (hl n).le) zero_le_one (by have := div_nonneg ha (hl n).le; linarith)]
      have := (hl n).ne'
      congr 1 <;> field_simp
    rw [h3]
    have := Real.sqrt_pos.2 (hl n)
    have := F_pos (a / l n) 1
    field_simp
  have vg : Tendsto (fun n => ∫ x in Ioi 0, g n x) atTop (𝓝 (Real.pi * F a b)) := by
    have h1 : Tendsto (fun n => Real.pi * ((F a b * (√(l n) / F a (l n)) - √(l n) * (b / l n)) / (1 - b / l n))) atTop
        (𝓝 (Real.pi * ((F a b * 1 - 0) / (1 - 0)))) :=
      (((lF.const_mul _).sub lsq).div (tendsto_const_nhds.sub lb) (by norm_num)).const_mul _
    simp only [mul_one, sub_zero, div_one] at h1
    refine h1.congr fun n => ?_
    simp only [g]
    rw [integral_const_mul, (J_int (hl n) ha hb (hbl n) h).2]; ring
  have pt (x : ℝ) (hx : 0 < x) : Tendsto (fun n => g n x) atTop (𝓝 (B a b x)) := by
    have h0 : Tendsto (fun n => x / l n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ll
    have h1 : Tendsto (fun n => F (x / l n) 1) atTop (𝓝 (F 0 1)) :=
      F_tendsto (l := atTop) (a := fun n => x / l n) (b := fun _ => 1) (.of_forall fun n => div_nonneg hx.le (hl n).le) (.of_forall fun _ => zero_le_one) (by norm_num) le_rfl
        zero_le_one h0 tendsto_const_nhds
    rw [F_zero_left one_pos, Real.sqrt_one] at h1
    have h2 := (h1.div (tendsto_const_nhds.add (h0.pow 2)) (by norm_num) :
      Tendsto (fun n => F (x / l n) 1 / (1 + (x / l n) ^ 2)) atTop (𝓝 (1 / (1 + 0 ^ 2 : ℝ))))
    have h3 := h2.mul_const (B a b x)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one, one_mul] at h3
    exact h3.congr fun n => (hg n x hx).symm
  have aex : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < x := ae_restrict_mem measurableSet_Ioi
  have hfin : ∫⁻ x in Ioi 0, ENNReal.ofReal (B a b x) ≤ ENNReal.ofReal (Real.pi * F a b) := by
    have h1 := lintegral_liminf_le (u := (atTop : Filter ℕ)) (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun n x => ENNReal.ofReal (g n x)) (fun n => (mg n).ennreal_ofReal)
    have h2 : ∫⁻ x in Ioi 0, liminf (fun n => ENNReal.ofReal (g n x)) atTop =
        ∫⁻ x in Ioi 0, ENNReal.ofReal (B a b x) :=
      lintegral_congr_ae (aex.mono fun x hx => (ENNReal.tendsto_ofReal (pt x hx)).liminf_eq)
    rw [h2] at h1
    refine h1.trans_eq ?_
    refine Tendsto.liminf_eq ((ENNReal.tendsto_ofReal vg).congr fun n => ?_)
    exact ofReal_integral_eq_lintegral_ofReal (ig n) (aex.mono fun x hx => g0 n x hx)
  have B0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] B a b := aex.mono fun x hx => B_nonneg ha hb hx
  have iB : IntegrableOn (B a b) (Ioi 0) := by
    refine ⟨(B_meas a b).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal B0]; exact hfin.trans_lt ENNReal.ofReal_lt_top
  have h3 : Tendsto (fun n => ∫ x in Ioi 0, g n x) atTop (𝓝 (∫ x in Ioi 0, B a b x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * F 1 1 * B a b x)
      (fun n => (mg n).aestronglyMeasurable) (iB.const_mul _) (fun n => aex.mono fun x hx => ?_)
      (aex.mono fun x hx => pt x hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 n x hx), hg n x hx]
    exact mul_le_mul_of_nonneg_right (F_growth (div_nonneg hx.le (hl n).le)) (B_nonneg ha hb hx)
  rw [← tendsto_nhds_unique h3 vg, ofReal_integral_eq_lintegral_ofReal iB B0]

end CriticalFK.P454
