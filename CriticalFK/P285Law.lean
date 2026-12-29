import CriticalFK.P285State
import CriticalFK.P285Model

/-! P285, 5: the law of a bead in the coordinates (test, left length, right length): scaling, density of the lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285
open CriticalFK.S41

theorem pr_sideLens (γ : ℝ) (s : Side) (h : HField) : pr s (sideLens γ h) = (len γ s h).toReal := by cases s <;> rfl

theorem measurable_sideLens (γ : ℝ) : Measurable (sideLens γ) :=
  (measurable_len γ .left).ennreal_toReal.prodMk (measurable_len γ .right).ennreal_toReal

/-- The coordinates of a bead. -/
def co (γ : ℝ) (g : BeadTest) (h : HField) : Pt := (tst g (st γ h), sideLens γ h)

theorem measurable_co (γ : ℝ) (g : BeadTest) : Measurable (co γ g) :=
  ((measurable_tst g).comp (measurable_st γ)).prodMk (measurable_sideLens γ)

theorem scl_scl {l : ℝ} (hl : 0 < l) (s R c : ℝ) (d : S04.DiskState) : scl s R (scl c l d) = scl (s + c) (l * R) d := by
  unfold scl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show shift (shift d.1 c) s = shift d.1 (s + c)
    rw [P130.shift_shift, add_comm]
  · show (R ^ 2).toNNReal • (l ^ 2).toNNReal • d.2.1 = ((l * R) ^ 2).toNNReal • d.2.1
    rw [smul_smul, mul_pow, mul_comm (l ^ 2), Real.toNNReal_mul (sq_nonneg _)]
  · show R.toNNReal • l.toNNReal • d.2.2 = (l * R).toNNReal • d.2.2
    rw [smul_smul, Real.toNNReal_mul hl.le, mul_comm]

/-- The constant which multiplies lengths by `l`. -/
theorem exp_const {γ : ℝ} (hγ : 0 < γ) {l : ℝ} (hl : 0 < l) : Real.exp (γ / 2 * (2 / γ * Real.log l)) = l := by
  rw [← mul_assoc, show γ / 2 * (2 / γ) = 1 by field_simp, one_mul, Real.exp_log hl]

theorem co_shift {γ : ℝ} (hγ : 0 < γ) (g : BeadTest) {l : ℝ} (hl : 0 < l) (h : HField) :
    co γ g (shift h (2 / γ * Real.log l)) = act (2 / γ) l (co γ g h) := by
  have e := exp_const hγ hl
  refine Prod.ext (ContinuousMap.ext fun p => ?_) ?_
  · obtain ⟨p, s, R⟩ := p
    show tst g (st γ (shift h (2 / γ * Real.log l))) (p, (s, R)) = _
    rw [act_apply]
    show _ = tst g (st γ h) (p, (s + 2 / γ * Real.log l, l * R))
    rw [tst_apply, tst_apply, st_shift, e, scl_scl hl]
  · show sideLens γ _ = (l * (sideLens γ h).1, l * (sideLens γ h).2)
    unfold sideLens
    simp only [len_shift, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le]

/-! ## The bead with a prescribed length -/

variable {γ : ℝ}

theorem near_pos (hγ : Near γ) : 0 < γ := (Real.sqrt_nonneg 3).trans_lt hγ.1

theorem beadW : BeadW beadWeight := Or.inr rfl

/-- The index of the lengths. -/
def ix (γ : ℝ) : ℝ := 2 / γ ^ 2

theorem rate_ix (hγ : Near γ) : rate γ (beadWeight γ) = ix γ := rate_bead (near_pos hγ).ne'

theorem ix_mem (hγ : Near γ) : 0 < ix γ ∧ ix γ < 1 := by
  have h0 := near_pos hγ
  have h1 : 3 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 3]
  unfold ix
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

theorem setLen_eq {s : Side} {l : ℝ} (hl : 0 < l) {h : HField} (H : 0 < len γ s h ∧ len γ s h < ⊤) :
    setLen γ s l h = shift (setLen γ s 1 h) (2 / γ * Real.log l) := by
  have h0 := ENNReal.toReal_pos H.1.ne' H.2.ne
  unfold setLen
  rw [P130.shift_shift, ← mul_add, ← Real.log_mul (by positivity) hl.ne']
  congr 3; field_simp

theorem lintegral_beadBy (hL : Q3_lengths) (hγ : Near γ) (s : Side) {l : ℝ} (hl : 0 < l) {F : HField → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ h, F h ∂beadBy γ (beadWeight γ) s l =
      ENNReal.ofReal (2 / γ * l ^ (-1 - ix γ)) * ∫⁻ ω, F (setLen γ s l (beadShape γ (beadWeight γ) ω))
        ∂noise.withDensity fun ω => len γ s (beadShape γ (beadWeight γ) ω) ^ ix γ := by
  obtain ⟨-, -, -, -, h5, -⟩ := hL _ beadW γ hγ s
  unfold beadBy
  rw [lintegral_smul_measure, rate_ix hγ, lintegral_map' hF.aemeasurable
    ((h5 l hl).1.mono_ac (withDensity_absolutelyContinuous _ _)), smul_eq_mul]

theorem beadBy_scale (hL : Q3_lengths) (hγ : Near γ) (s : Side) {l : ℝ} (hl : 0 < l) {F : HField → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ h, F h ∂beadBy γ (beadWeight γ) s l =
      ENNReal.ofReal (l ^ (-1 - ix γ)) * ∫⁻ h, F (shift h (2 / γ * Real.log l)) ∂beadBy γ (beadWeight γ) s 1 := by
  have h0 := near_pos hγ
  have hs : Measurable fun h : HField => shift h (2 / γ * Real.log l) :=
    P02.measurable_shift.comp (measurable_id.prodMk measurable_const)
  have h2 := lintegral_beadBy hL hγ s one_pos (hF.comp hs)
  simp only [Function.comp_apply] at h2
  rw [lintegral_beadBy hL hγ s hl hF, h2, Real.one_rpow, mul_one, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (l ^ _)]
  congr 1
  refine lintegral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [(hL _ beadW γ hγ s).1] with ω hω
  rw [setLen_eq hl hω]

/-- **The law of a bead in polar form.** -/
theorem lintegral_beadLaw (hL : Q3_lengths) (hγ : Near γ) (s : Side) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂beadLaw γ (beadWeight γ) = ∫⁻ l in Ioi 0, ENNReal.ofReal (l ^ (-1 - ix γ)) *
      ∫⁻ h, F (shift h (2 / γ * Real.log l)) ∂beadBy γ (beadWeight γ) s 1 := by
  rw [(hL _ beadW γ hγ s).2.2.2.2.2 F hF]
  exact setLIntegral_congr_fun measurableSet_Ioi fun l hl => beadBy_scale hL hγ s hl hF

theorem ae_good (hL : Q3_lengths) (hγ : Near γ) : ∀ᵐ h ∂beadLaw γ (beadWeight γ), Good γ h := by
  have hm : ∀ s, MeasurableSet {h : HField | 0 < len γ s h ∧ len γ s h < ⊤} := fun s =>
    (measurableSet_lt measurable_const (measurable_len γ s)).inter (measurableSet_lt (measurable_len γ s) measurable_const)
  refine ae_all_iff.2 fun s => ?_
  rw [ae_iff]
  have h1 := (hL _ beadW γ hγ s).2.2.2.2.2 _ (measurable_one.indicator (hm s).compl)
  rw [lintegral_indicator_one (hm s).compl] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  refine setLIntegral_eq_zero measurableSet_Ioi fun l (hl : 0 < l) => ?_
  rw [lintegral_indicator_one (hm s).compl, ← compl_compl {h : HField | 0 < len γ s h ∧ len γ s h < ⊤}]
  have h2 := ((hL _ beadW γ hγ s).2.2.2.2.1 l hl).2.2.2
  rw [compl_compl]
  refine measure_mono_null (fun h hh => ?_) (ae_iff.1 h2)
  intro hc
  exact hh ⟨by rw [hc.1]; exact ENNReal.ofReal_pos.2 hl, by rw [hc.1]; exact ENNReal.ofReal_lt_top⟩

theorem ae_good_one (hL : Q3_lengths) (hγ : Near γ) (s : Side) :
    ∀ᵐ h ∂beadBy γ (beadWeight γ) s 1, Good γ h ∧ len γ s h = 1 := by
  filter_upwards [((hL _ beadW γ hγ s).2.2.2.2.1 1 one_pos).2.2.2] with h hh
  rw [ENNReal.ofReal_one] at hh
  refine ⟨fun t => ?_, hh.1⟩
  have : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]
  rcases this with rfl | rfl
  · rw [hh.1]; exact ⟨one_pos, ENNReal.one_lt_top⟩
  · exact hh.2

/-- Total mass at length 1. -/
def mass (γ : ℝ) (s : Side) : ℝ≥0∞ := beadBy γ (beadWeight γ) s 1 univ

/-- **The density of the length of one bank.** -/
theorem lintegral_len (hL : Q3_lengths) (hγ : Near γ) (s : Side) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (len γ s h).toReal ∂beadLaw γ (beadWeight γ) =
      mass γ s * ∫⁻ l in Ioi 0, ENNReal.ofReal (l ^ (-1 - ix γ)) * F l := by
  have h2 := lintegral_beadLaw hL hγ s (hF.comp (measurable_len γ s).ennreal_toReal)
  simp only [Function.comp_apply] at h2
  rw [h2,
    ← lintegral_const_mul' _ _ (show mass γ s ≠ ⊤ from ((hL _ beadW γ hγ s).2.2.2.2.1 1 one_pos).2.1.measure_univ_lt_top.ne)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun l (hl : 0 < l) => ?_
  have : ∫⁻ h, F (len γ s (shift h (2 / γ * Real.log l))).toReal ∂beadBy γ (beadWeight γ) s 1 =
      ∫⁻ _, F l ∂beadBy γ (beadWeight γ) s 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good_one hL hγ s] with h hh
    rw [len_shift, exp_const (near_pos hγ) hl, hh.2, mul_one, ENNReal.toReal_ofReal hl.le]
  refine (congrArg (ENNReal.ofReal (l ^ (-1 - ix γ)) * ·) this).trans ?_
  show ENNReal.ofReal _ * (∫⁻ _, F l ∂beadBy γ (beadWeight γ) s 1) = mass γ s * (ENNReal.ofReal _ * F l)
  rw [lintegral_const]
  unfold mass; ring

end CriticalFK.P285
