import CriticalFK.P433Tag

/-! P433, part P2: the exact formula, the length on the left being the variable `l x`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η a : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- The bead shapes are good. -/
theorem ae_Fi_hl (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) : ∀ᵐ ω ∂twoSided.prod latL, Fi η (hl a η ω) := by
  have hN := bead_Fi hη ha
  set N := toMeasurable (beadMeasure η a) {h | ¬ Fi η h} with hNd
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : beadMeasure η a N = 0 := by rw [measure_toMeasurable]; exact hN
  have mI : Measurable (N.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator mN
  have h1 := bead_noise (a := a) hη mI (Eventually.of_forall fun _ => rfl)
  rw [lintegral_indicator_one mN, h0] at h1
  have m2 : Measurable fun q : (TwoSided × HField) × ℝ => ENNReal.ofReal (a * Real.exp (-(a * q.2))) * N.indicator (1 : HField → ℝ≥0∞) (shift (hl a η q.1) q.2) :=
    (by fun_prop : Measurable fun q : (TwoSided × HField) × ℝ => ENNReal.ofReal (a * Real.exp (-(a * q.2)))).mul
      (mI.comp (S04C3.meas_shift ((P283.measurable_hl a η).comp measurable_fst) measurable_snd))
  filter_upwards [(lintegral_eq_zero_iff m2.lintegral_prod_right').1 h1.symm] with ω hω
  obtain ⟨m, hm⟩ := ((lintegral_eq_zero_iff (m2.comp measurable_prodMk_left)).1 hω).exists
  have hn : shift (hl a η ω) m ∉ N := fun h => by
    have h3 : ENNReal.ofReal (a * Real.exp (-(a * m))) * N.indicator (1 : HField → ℝ≥0∞) (shift (hl a η ω) m) = 0 := hm
    rw [indicator_of_mem h, Pi.one_apply, mul_one] at h3
    exact (ENNReal.ofReal_pos.2 (mul_pos ha (Real.exp_pos _))).ne' h3
  have h4 : Fi η (shift (hl a η ω) m) := by by_contra h; exact hn (subset_toMeasurable _ _ h)
  have h5 := h4.shift hη (-m)
  rwa [shift_shift, add_neg_cancel, S11T.shift_zero] at h5

theorem lf_pos {k : HField} (hη : η ∈ Ioo (0 : ℝ) 2) (H : Fi η k) : lf η k ≠ 0 ∧ lf η k ≠ ⊤ := by
  refine ⟨((H.dif hη).supp _ isOpen_Iio ⟨-1, by norm_num⟩).ne', ((measure_mono (subset_univ _)).trans_lt (H.lt hη)).ne⟩

theorem lf_shift {k : HField} (hη : η ∈ Ioo (0 : ℝ) 2) (H : Fi η k) (u : ℝ) : lf η (shift k u) = ENNReal.ofReal (Real.exp (η / 2 * u)) * lf η k := by
  unfold lf; rw [ln_shift hη H.edge, Measure.smul_apply, smul_eq_mul]

/-- The function of the length on the left. -/
def psi (φ : ℝ → ℝ) (r l : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (φ (y.toReal / l) * y.toReal ^ r / l)

theorem exp_log {A c : ℝ} (hA : 0 < A) (k : ℝ) (h : c = k) : Real.exp (c * Real.log A) = A ^ k := by
  rw [h, Real.rpow_def_of_pos hA, mul_comm]

theorem psi_at (hη : 0 < η) {φ : ℝ → ℝ} {r l x : ℝ} (hl : 0 < l) (hx : 0 < x) {L : ℝ≥0∞} (h0 : L ≠ 0) (ht : L ≠ ⊤) :
    psi φ r l (ENNReal.ofReal (Real.exp (η / 2 * (2 / η * Real.log (l * x / L.toReal)))) * L) = ENNReal.ofReal (φ x * (l * x) ^ r / l) := by
  have hL : 0 < L.toReal := ENNReal.toReal_pos h0 ht
  have e : (ENNReal.ofReal (Real.exp (η / 2 * (2 / η * Real.log (l * x / L.toReal)))) * L).toReal = l * x := by
    rw [show η / 2 * (2 / η * Real.log (l * x / L.toReal)) = Real.log (l * x / L.toReal) by field_simp, Real.exp_log (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  unfold psi
  rw [e, mul_div_cancel_left₀ _ hl.ne']

/-- The bead side. -/
theorem side_bead (hη : 0 < η) (ha : 0 < a) {φ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ φ x) {l : ℝ} (hl : 0 < l) {L : ℝ≥0∞} (hL0 : L ≠ 0) (hLt : L ≠ ⊤) (F : ℝ → ℝ≥0∞) :
    ∫⁻ m : ℝ, ENNReal.ofReal (a * Real.exp (-(a * m))) * (psi φ (2 * a / η) l (ENNReal.ofReal (Real.exp (η / 2 * m)) * L) * F m) =
      ENNReal.ofReal (2 * a / η) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x / (l * x)) * (L ^ (2 * a / η) * F (2 / η * Real.log (l * x / L.toReal))) := by
  have hL : 0 < L.toReal := ENNReal.toReal_pos hL0 hLt
  rw [height_sub (k := 2 / η) (c := l / L.toReal) (by positivity) (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have e1 : l / L.toReal * x = l * x / L.toReal := by ring
  simp only [e1, psi_at hη hl hx hL0 hLt]
  set A := l * x / L.toReal with hA
  have hAp : 0 < A := by positivity
  have e2 : Real.exp (-(a * (2 / η * Real.log A))) = A ^ (-(2 * a / η)) := by
    rw [Real.rpow_def_of_pos hAp]; congr 1; ring
  have e3 : L ^ (2 * a / η) = ENNReal.ofReal (L.toReal ^ (2 * a / η)) := by
    rw [← ENNReal.ofReal_rpow_of_pos hL, ENNReal.ofReal_toReal hLt]
  rw [e2, e3, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (div_nonneg (h0 x) (by positivity)))]
  congr 2
  rw [hA, Real.div_rpow (by positivity) hL.le, Real.rpow_neg (by positivity), Real.rpow_neg hL.le]
  have h1 : 0 < (l * x) ^ (2 * a / η) := by positivity
  have h2 : 0 < L.toReal ^ (2 * a / η) := by positivity
  field_simp

/-- The side of the tagged field. -/
theorem side_tag (hη : 0 < η) {φ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ φ x) {l : ℝ} (hl : 0 < l) {L : ℝ≥0∞} (hL0 : L ≠ 0) (hLt : L ≠ ⊤) (F : ℝ → ℝ≥0∞) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((η / 2 - a) * u)) * (psi φ (2 * a / η) l (ENNReal.ofReal (Real.exp (η / 2 * u)) * L) * F u) =
      ENNReal.ofReal (2 / η) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x) * (L ^ (2 * a / η - 1) * F (2 / η * Real.log (l * x / L.toReal))) := by
  have hL : 0 < L.toReal := ENNReal.toReal_pos hL0 hLt
  rw [height_sub (k := 2 / η) (c := l / L.toReal) (by positivity) (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have e1 : l / L.toReal * x = l * x / L.toReal := by ring
  simp only [e1, psi_at hη hl hx hL0 hLt]
  set A := l * x / L.toReal with hA
  have hAp : 0 < A := by positivity
  have e2 : Real.exp ((η / 2 - a) * (2 / η * Real.log A)) = A * (A ^ (2 * a / η))⁻¹ := by
    rw [← div_eq_mul_inv, show A / A ^ (2 * a / η) = A ^ (1 - 2 * a / η) by rw [Real.rpow_sub hAp, Real.rpow_one], Real.rpow_def_of_pos hAp]
    congr 1; field_simp
  have e3 : L ^ (2 * a / η - 1) = ENNReal.ofReal (L.toReal ^ (2 * a / η) / L.toReal) := by
    rw [← Real.rpow_sub_one hL.ne', ← ENNReal.ofReal_rpow_of_pos hL, ENNReal.ofReal_toReal hLt]
  rw [e2, e3, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (h0 x))]
  congr 2
  rw [hA, Real.div_rpow (by positivity) hL.le]
  have h1 : 0 < (l * x) ^ (2 * a / η) := by positivity
  have h2 : 0 < L.toReal ^ (2 * a / η) := by positivity
  field_simp

/-- The quantity of the theorem below 2: the length on the left is `l x`. -/
def TT (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η a l : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x / (l * x)) *
    ∫⁻ ω, lf η (hl a η ω) ^ (2 * a / η) * JJ χ G η (shift (hl a η ω) (2 / η * Real.log (l * x / (lf η (hl a η ω)).toReal))) ∂twoSided.prod latL

/-- The length on the left of the tag, at height 0. -/
def x₀ (η a : ℝ) (g : HField) : ℝ≥0∞ := lf η (tagFld η a 1 g 0)

theorem measurable_x₀ : Measurable (x₀ η a) :=
  measurable_lf.comp ((S24N12.measurable_tagFld η a 1).comp measurable_prodMk_right)

theorem psi_ne (φ : ℝ → ℝ) (r l : ℝ) (y : ℝ≥0∞) : psi φ r l y ≠ ⊤ := ENNReal.ofReal_ne_top

theorem measurable_psi {φ : ℝ → ℝ} (mφ : Measurable φ) (r l : ℝ) : Measurable (psi φ r l) :=
  (((mφ.comp (ENNReal.measurable_toReal.div_const l)).mul (ENNReal.measurable_toReal.pow_const r)).div_const l).ennreal_ofReal

/-- **The exact formula.** -/
theorem tt_form (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) : ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (l : ℝ),
    Measurable φ → (∀ x, 0 ≤ φ x) → Measurable χ → Measurable G → 0 < l →
    TT φ χ G η a l = K * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x) *
      ∫⁻ g, x₀ η a g ^ (2 * a / η - 1) * thE χ G η (tagFld η a 1 g (2 / η * Real.log (l * x / (x₀ η a g).toReal))) ∂freeH := by
  obtain ⟨C, hC, hCt, h⟩ := bead_form hη ha
  have k1 : 0 < ENNReal.ofReal (2 * a / η) := ENNReal.ofReal_pos.2 (div_pos (by linarith) hη.1)
  have k2 : 0 < ENNReal.ofReal (2 / η) := ENNReal.ofReal_pos.2 (div_pos two_pos hη.1)
  refine ⟨(ENNReal.ofReal (2 * a / η))⁻¹ * (C * ENNReal.ofReal (2 / η)), ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.mul_pos hC.ne' k2.ne').ne', ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 k1) (ENNReal.mul_lt_top hCt ENNReal.ofReal_lt_top),
    fun φ χ G l mφ h0 mχ mG hl0 => ?_⟩
  have mψ := measurable_psi mφ (2 * a / η) l
  have h1 := h χ G _ mχ mG mψ (psi_ne φ _ l)
  have mJ := measurable_JB (η := η) mχ mG
  have mh := P283.measurable_hl a η
  have hF := bead_noise (a := a) (F' := fun h => psi φ (2 * a / η) l (lf η h) * JJ χ G η h) (F := fun h => psi φ (2 * a / η) l (lf η h) * JB χ G η h) hη
    ((mψ.comp measurable_lf).mul mJ) ((bead_Fi hη ha).mono fun k H => by rw [JJ_eq hη H])
  rw [hF] at h1
  have hP : SFinite freeH := by unfold freeH; infer_instance
  -- the beads
  have mq : Measurable fun q : (TwoSided × HField) × ℝ => ENNReal.ofReal (φ q.2 / (l * q.2)) * (lf η (hl a η q.1) ^ (2 * a / η) *
      JB χ G η (shift (hl a η q.1) (2 / η * Real.log (l * q.2 / (lf η (hl a η q.1)).toReal)))) := by
    have m1 : Measurable fun q : (TwoSided × HField) × ℝ => lf η (hl a η q.1) := measurable_lf.comp (mh.comp measurable_fst)
    refine ((mφ.comp measurable_snd).div (measurable_snd.const_mul l)).ennreal_ofReal.mul ((m1.pow_const _).mul (mJ.comp
      (S04C3.meas_shift (mh.comp measurable_fst) ((Real.measurable_log.comp ((measurable_snd.const_mul l).div m1.ennreal_toReal)).const_mul _))))
  have hL : ∫⁻ ω, (∫⁻ m : ℝ, ENNReal.ofReal (a * Real.exp (-(a * m))) * (psi φ (2 * a / η) l (lf η (shift (hl a η ω) m)) * JB χ G η (shift (hl a η ω) m)))
      ∂twoSided.prod latL = ENNReal.ofReal (2 * a / η) * TT φ χ G η a l := by
    unfold TT
    calc _ = ∫⁻ ω, (ENNReal.ofReal (2 * a / η) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x / (l * x)) * (lf η (hl a η ω) ^ (2 * a / η) *
          JB χ G η (shift (hl a η ω) (2 / η * Real.log (l * x / (lf η (hl a η ω)).toReal))))) ∂twoSided.prod latL := by
          refine lintegral_congr_ae ((ae_Fi_hl hη ha).mono fun ω H => ?_)
          have h5 := side_bead hη.1 ha h0 hl0 (lf_pos hη H).1 (lf_pos hη H).2 fun m => JB χ G η (shift (hl a η ω) m)
          simp only [lf_shift hη H]
          exact h5
      _ = ENNReal.ofReal (2 * a / η) * ∫⁻ x in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (φ x / (l * x)) * (lf η (hl a η ω) ^ (2 * a / η) *
          JB χ G η (shift (hl a η ω) (2 / η * Real.log (l * x / (lf η (hl a η ω)).toReal)))) ∂twoSided.prod latL := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap mq.aemeasurable]
      _ = _ := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          beta_reduce
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr_ae ((ae_Fi_hl hη ha).mono fun ω H => ?_)
          simp only [JJ_eq hη (H.shift hη _)]
  -- the tagged field
  have mt : Measurable fun q : HField × ℝ => tagFld η a 1 q.1 q.2 := S24N12.measurable_tagFld η a 1
  have mr : Measurable fun q : HField × ℝ => ENNReal.ofReal (φ q.2) * (x₀ η a q.1 ^ (2 * a / η - 1) *
      thE χ G η (tagFld η a 1 q.1 (2 / η * Real.log (l * q.2 / (x₀ η a q.1).toReal)))) := by
    have m1 : Measurable fun q : HField × ℝ => x₀ η a q.1 := measurable_x₀.comp measurable_fst
    have m2 : Measurable fun q : HField × ℝ => tagFld η a 1 q.1 (2 / η * Real.log (l * q.2 / (x₀ η a q.1).toReal)) :=
      Measurable.comp (g := fun q : HField × ℝ => tagFld η a 1 q.1 q.2) mt
        (measurable_fst.prodMk ((Real.measurable_log.comp ((measurable_snd.const_mul l).div m1.ennreal_toReal)).const_mul _))
    exact (mφ.comp measurable_snd).ennreal_ofReal.mul ((m1.pow_const _).mul ((measurable_thE mχ mG).comp m2))
  have hR : ∫⁻ g, (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((η / 2 - a) * u)) * (psi φ (2 * a / η) l (lf η (tagFld η a 1 g u)) * thE χ G η (tagFld η a 1 g u))) ∂freeH =
      ENNReal.ofReal (2 / η) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x) *
        ∫⁻ g, x₀ η a g ^ (2 * a / η - 1) * thE χ G η (tagFld η a 1 g (2 / η * Real.log (l * x / (x₀ η a g).toReal))) ∂freeH := by
    calc _ = ∫⁻ g, (ENNReal.ofReal (2 / η) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x) * (x₀ η a g ^ (2 * a / η - 1) *
          thE χ G η (tagFld η a 1 g (2 / η * Real.log (l * x / (x₀ η a g).toReal))))) ∂freeH := by
          refine lintegral_congr_ae ((ae_Tg hη ha).mono fun g H => ?_)
          have H0 := (H 0).fi
          have h5 := side_tag (a := a) hη.1 h0 hl0 (lf_pos hη H0).1 (lf_pos hη H0).2 fun u => thE χ G η (tagFld η a 1 g u)
          have e : ∀ u, lf η (tagFld η a 1 g u) = ENNReal.ofReal (Real.exp (η / 2 * u)) * x₀ η a g := fun u => by
            rw [tag_fld_shift, lf_shift hη H0]; rfl
          simp only [e]
          exact h5
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap mr.aemeasurable]
          congr 1
          exact setLIntegral_congr_fun measurableSet_Ioi fun x _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hR] at h1
  have h2 := hL.symm.trans h1
  calc TT φ χ G η a l = (ENNReal.ofReal (2 * a / η))⁻¹ * (ENNReal.ofReal (2 * a / η) * TT φ χ G η a l) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel k1.ne' ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h2]; ring

end CriticalFK.P433
