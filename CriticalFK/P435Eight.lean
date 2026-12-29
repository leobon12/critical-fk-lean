import CriticalFK.P435Bound
import CriticalFK.P435Prod
import CriticalFK.P281Disk

/-! P435, second cut, part 25: `Q8_Z` as a limit of integrals of nonnegative functions. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens beadBy quadrant state Window1)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable (w₁ : Win) (B : HField → ℝ≥0∞)

/-- The limit of the functional, for one weight `ψ` of the length on the right. -/
def WW (ψ : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ h, w₁.fn (ENNReal.ofReal (len 2 .left h).toReal) * B h * ψ (len 2 .right h).toReal ∂D2

theorem q3_disk : CriticalFK.S41.Q3_disk := P281.Q3_disk_of P149.local_chaos

variable {w₁ B} {b : ℝ≥0∞}

theorem WW_le (hb : ∀ g, B g ≤ b) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → WW w₁ B ψ ≤ C * b * ∫⁻ m in Ioi 0, ψ m := by
  have d := (P280.Q3_density_of (fun _ => 2) (Or.inl rfl) 2 P291.near_two).1
  refine ⟨w₁.sup * (ENNReal.ofReal (w₁.lo ^ (-2 : ℝ)) * volume (Icc w₁.lo w₁.hi)), ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)), fun ψ hψ => ?_⟩
  have m1 : Measurable fun p : ℝ × ℝ => w₁.fn (ENNReal.ofReal p.1) * b * ψ p.2 :=
    ((w₁.cont.measurable.comp measurable_fst.ennreal_ofReal).mul_const _).mul (hψ.comp measurable_snd)
  have md : Measurable (S41.beadDensity 2 2) := Measure.measurable_rnDeriv _ _
  let N : ℝ × ℝ → ℝ≥0∞ := fun p => ((Icc w₁.lo w₁.hi).indicator (fun _ => w₁.sup * ENNReal.ofReal (w₁.lo ^ (-2 : ℝ)) * b) p.1) * (Ioi (0 : ℝ)).indicator ψ p.2
  calc WW w₁ B ψ ≤ ∫⁻ h, w₁.fn (ENNReal.ofReal (sideLens 2 h).1) * b * ψ (sideLens 2 h).2 ∂D2 := lintegral_mono fun h => mul_le_mul' (mul_le_mul' le_rfl (hb h)) le_rfl
    _ = ∫⁻ p in quadrant, S41.beadDensity 2 2 p * (w₁.fn (ENNReal.ofReal p.1) * b * ψ p.2) := by
        rw [← lintegral_map (f := fun p : ℝ × ℝ => w₁.fn (ENNReal.ofReal p.1) * b * ψ p.2) m1 measurable_lens]
        have d : D2.map (sideLens 2) = _ := d
        rw [d]
        exact lintegral_withDensity_eq_lintegral_mul _ md m1
    _ ≤ ∫⁻ p in quadrant, N p := by
        refine lintegral_mono_ae ?_
        filter_upwards [q3_disk.1, ae_restrict_mem quad_meas] with p h1 h2
        have p1 : 0 < p.1 := h2.1
        have p2 : 0 < p.2 := h2.2
        show _ ≤ (Icc w₁.lo w₁.hi).indicator (fun _ => w₁.sup * ENNReal.ofReal (w₁.lo ^ (-2 : ℝ)) * b) p.1 * (Ioi (0 : ℝ)).indicator ψ p.2
        rw [h1, indicator_of_mem (show p.2 ∈ Ioi (0 : ℝ) from p2)]
        by_cases h3 : p.1 ∈ Icc w₁.lo w₁.hi
        · rw [indicator_of_mem h3]
          have h4 : ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) ≤ ENNReal.ofReal (w₁.lo ^ (-2 : ℝ)) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos w₁.lo_pos (h3.1.trans (by linarith)) (by norm_num))
          calc _ ≤ ENNReal.ofReal (w₁.lo ^ (-2 : ℝ)) * (w₁.sup * b * ψ p.2) := mul_le_mul' h4 (mul_le_mul' (mul_le_mul' (w₁.le _) le_rfl) le_rfl)
            _ = _ := by ring
        · rw [w₁.big h3 p1]; simp
    _ ≤ ∫⁻ p, N p := setLIntegral_le_lintegral _ _
    _ = _ := by
        have h1 := lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (f := (Icc w₁.lo w₁.hi).indicator fun _ => w₁.sup * ENNReal.ofReal (w₁.lo ^ (-2 : ℝ)) * b) (g := (Ioi (0 : ℝ)).indicator ψ)
          (measurable_const.indicator measurableSet_Icc).aemeasurable (hψ.indicator measurableSet_Ioi).aemeasurable
        refine h1.trans ?_
        rw [lintegral_indicator_const measurableSet_Icc, lintegral_indicator measurableSet_Ioi]; ring

/-! ## The integrals of `Q8_Z` -/

/-- A continuous function with compact support in the positive reals. -/
theorem win_real (w : Win) : Continuous fun t : ℝ => (w.fn (ENNReal.ofReal t)).toReal := by
  have h : ContinuousOn ENNReal.toReal {x | x ≠ ⊤} := ENNReal.continuousOn_toReal
  exact h.comp_continuous (w.cont.comp ENNReal.continuous_ofReal) fun t => ne_top_of_le_ne_top ENNReal.coe_ne_top (w.le _)

theorem win_ofReal (w : Win) (x : ℝ≥0∞) : ENNReal.ofReal (w.fn x).toReal = w.fn x :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (w.le _))

/-- The product weight. -/
def chi (w₁ : Win) (ψ : Window1) (p : ℝ × ℝ) : ℝ := (w₁.fn (ENNReal.ofReal p.1)).toReal * ψ.fn p.2

theorem chi_cont (ψ : Window1) : Continuous (chi w₁ ψ) := ((win_real w₁).comp continuous_fst).mul (ψ.cont.comp continuous_snd)
theorem chi_nonneg (ψ : Window1) (p : ℝ × ℝ) : 0 ≤ chi w₁ ψ p := mul_nonneg ENNReal.toReal_nonneg (ψ.nonneg _)

theorem chi_supp (ψ : Window1) : HasCompactSupport (chi w₁ ψ) ∧ tsupport (chi w₁ ψ) ⊆ quadrant := by
  have hc : IsCompact (Icc w₁.lo w₁.hi ×ˢ tsupport ψ.fn) := isCompact_Icc.prod ψ.compact
  have hq : Icc w₁.lo w₁.hi ×ˢ tsupport ψ.fn ⊆ quadrant := prod_mono (fun x hx => w₁.lo_pos.trans_le hx.1) ψ.inside
  have hs : Function.support (chi w₁ ψ) ⊆ Icc w₁.lo w₁.hi ×ˢ tsupport ψ.fn ∪ {p | p.1 ≤ 0} := fun p hp => by
    have h2 : ψ.fn p.2 ≠ 0 := right_ne_zero_of_mul hp
    have h1 : (w₁.fn (ENNReal.ofReal p.1)).toReal ≠ 0 := left_ne_zero_of_mul hp
    by_cases h3 : 0 < p.1
    · refine Or.inl ⟨?_, subset_tsupport _ h2⟩
      by_contra h4; rw [w₁.big h4 h3] at h1; exact h1 rfl
    · exact Or.inr (not_lt.1 h3)
  have h0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → chi w₁ ψ p = 0 := fun p hp => by
    unfold chi
    rw [ENNReal.ofReal_of_nonpos hp, w₁.out 0 fun h => absurd h.1 (not_le.2 (ENNReal.ofReal_pos.2 w₁.lo_pos))]; simp
  have hs' : Function.support (chi w₁ ψ) ⊆ Icc w₁.lo w₁.hi ×ˢ tsupport ψ.fn := fun p hp => (hs hp).resolve_right fun h => hp (h0 p h)
  have ht : tsupport (chi w₁ ψ) ⊆ Icc w₁.lo w₁.hi ×ˢ tsupport ψ.fn := closure_minimal hs' hc.isClosed
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hq⟩

theorem ae_by {p : HField → Prop} (h : ∀ᵐ h ∂D3, p h) : ∀ᵐ f ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ h ∂beadBy 2 3 .left f, p h := by
  have m := measurableSet_toMeasurable D3 {h | ¬p h}
  have h0 : D3 (toMeasurable D3 {h | ¬p h}) = 0 := by rw [measure_toMeasurable]; exact h
  have h1 := split3 .left (measurable_one.indicator m)
  rw [lintegral_indicator_one m, h0] at h1
  have m2 := measurable_beadBy 3 .left (measurable_one.indicator m)
  have h2 := (lintegral_eq_zero_iff m2).1 h1.symm
  filter_upwards [h2] with f hf
  have hf : ∫⁻ h, (toMeasurable D3 {h | ¬p h}).indicator (1 : HField → ℝ≥0∞) h ∂beadBy 2 3 .left f = 0 := hf
  rw [lintegral_indicator_one m] at hf
  exact measure_mono_null (subset_toMeasurable _ _) hf

theorem win_lint (φ : Window1) : ∫⁻ x in Ioi 0, ENNReal.ofReal (φ.fn x) = ENNReal.ofReal (∫ x, φ.fn x) ∧ ∫⁻ x in Ioi 0, ENNReal.ofReal (φ.fn x) ≠ ⊤ := by
  have hi : Integrable φ.fn := φ.cont.integrable_of_hasCompactSupport φ.compact
  have e : ∫⁻ x in Ioi 0, ENNReal.ofReal (φ.fn x) = ∫⁻ x, ENNReal.ofReal (φ.fn x) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (φ.inside h), ENNReal.ofReal_zero]
  have h := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ φ.nonneg)
  rw [e, ← h]; exact ⟨rfl, ENNReal.ofReal_ne_top⟩

/-- A test of the state as a test of the bead. -/
def tg (G : S04.DiskState → ℝ) (g : HField) : ℝ≥0∞ := ENNReal.ofReal (G (st0 (cn g)))

theorem Cls.cn_meas {G : S04.DiskState → ℝ} (H : Cls G) : Measurable fun g : HField => G (st0 (cn g)) :=
  Measurable.comp (g := fun g : HField => G (st0 g)) (f := cn) H.meas measurable_cn

theorem Cls.tg_meas {G : S04.DiskState → ℝ} (H : Cls G) : Measurable (tg G) := H.cn_meas.ennreal_ofReal

theorem meas_move1 (h : HField) : Measurable fun t : ℝ => moveStart 2 .right t h :=
  Measurable.comp (g := fun p : HField × ℝ => moveStart 2 .right p.2 p.1) (f := fun t : ℝ => (h, t)) (P430.measurable_moveStart .right) measurable_prodMk_left

/-- **The integral of `Q8_Z`.** -/
theorem q8_left (h8 : CriticalFK.S41.Q8_bound) {G : S04.DiskState → ℝ} (H : Cls G) (φ ψ : Window1) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (∫ f in Ioi (0 : ℝ), φ.fn (f / l) * f ^ (1 / 2 : ℝ) * l⁻¹ *
      ∫ h, (∫ t in Ioo 0 (sideLens 2 h).2, chi w₁ ψ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h))) ∂beadBy 2 3 .left f) =
    UU w₁ (tg G) l (fun x => ENNReal.ofReal (φ.fn x)) fun m => ENNReal.ofReal (ψ.fn m) := by
  obtain ⟨M, K, -, hK, -⟩ := H.bdd
  set ψ' : ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal (ψ.fn m)
  set φ' : ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal (φ.fn m)
  have mψ : Measurable ψ' := ψ.cont.measurable.ennreal_ofReal
  have mφ : Measurable φ' := φ.cont.measurable.ennreal_ofReal
  have mP := measurable_Wt w₁ H.tg_meas mψ
  have hb : ∀ g, tg G g ≤ ENNReal.ofReal K := fun g => ENNReal.ofReal_le_ofReal (hK _)
  set P := Wt w₁ (tg G) ψ' with hP
  obtain ⟨C, hC, hU⟩ := UU_le w₁ h8 H.tg_meas hb ENNReal.ofReal_ne_top
  have hfin : UU w₁ (tg G) l φ' ψ' < ⊤ := (hU l hl φ' ψ' mφ mψ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top (win_lint φ).2.lt_top) (win_lint ψ).2.lt_top)
  have hPb : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ h, P h ≤ c := by
    refine ⟨w₁.sup * ENNReal.ofReal K * ∫⁻ m in Ioi 0, ψ' m, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (win_lint ψ).2, fun h => ?_⟩
    refine (Wt_le w₁ hb ENNReal.ofReal_ne_top ψ' h).trans (mul_le_of_le_one_right' ?_)
    exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) h
  obtain ⟨c, hc, hPc⟩ := hPb
  -- the integral over the mark
  have e1 : ∀ h, Mv h → ∫ t in Ioo 0 (sideLens 2 h).2, chi w₁ ψ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h)) = (P h).toReal := by
    intro h Mh
    have e : ∫ t in Ioo 0 (sideLens 2 h).2, chi w₁ ψ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h)) =
        ∫ t in Ioo 0 (sideLens 2 h).2, chi w₁ ψ (t, (sideLens 2 h).2 - t) * G (st0 (cn (moveStart 2 .right t h))) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        congrArg (fun d => chi w₁ ψ (t, (sideLens 2 h).2 - t) * G d) (Mh.move ht.1 ht.2).1.state
    have m1 : Measurable fun t : ℝ => G (st0 (cn (moveStart 2 .right t h))) :=
      Measurable.comp (g := fun g : HField => G (st0 (cn g))) (f := fun t : ℝ => moveStart 2 .right t h) H.cn_meas (meas_move1 h)
    have m2 : Measurable fun t : ℝ => chi w₁ ψ (t, (sideLens 2 h).2 - t) := (chi_cont ψ).measurable.comp (measurable_id.prodMk (measurable_const.sub measurable_id))
    rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => mul_nonneg (chi_nonneg ψ _) (H.nn _)) (m2.mul m1).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul (chi_nonneg ψ _)]
    unfold chi
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, win_ofReal, mul_right_comm]; rfl
  -- the integral over the beads
  have key : ∀ᵐ f ∂volume.restrict (Ioi (0 : ℝ)), φ.fn (f / l) * f ^ (1 / 2 : ℝ) * l⁻¹ *
      ∫ h, (∫ t in Ioo 0 (sideLens 2 h).2, chi w₁ ψ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h))) ∂beadBy 2 3 .left f =
      ((ENNReal.ofReal l⁻¹ * (ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * φ' (f / l))) * ∫⁻ h, P h ∂beadBy 2 3 .left f).toReal := by
    filter_upwards [ae_by ae_mv, ae_restrict_mem measurableSet_Ioi] with f hf h0
    have h0 : 0 < f := h0
    rw [integral_congr_ae (hf.mono e1), integral_toReal mP.aemeasurable (ae_of_all _ fun h => (hPc h).trans_lt hc.lt_top)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 hl).le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (φ.nonneg _)]
    ring
  let c' : ℝ → ℝ≥0∞ := fun f => ENNReal.ofReal l⁻¹ * (ENNReal.ofReal (f ^ (1 / 2 : ℝ)) * φ' (f / l))
  have mc : Measurable c' := measurable_const.mul ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul (mφ.comp (measurable_id.div_const _)))
  have m3 : Measurable fun f => c' f * ∫⁻ h, P h ∂beadBy 2 3 .left f := mc.mul (measurable_beadBy 3 .left mP)
  have e2 : UU w₁ (tg G) l φ' ψ' = ∫⁻ f in Ioi 0, c' f * ∫⁻ h, P h ∂beadBy 2 3 .left f := by
    have m1 : Measurable fun h => c' (len 2 .left h).toReal * P h := (mc.comp (meas_rl .left)).mul mP
    refine (split3 .left m1).trans (setLIntegral_congr_fun measurableSet_Ioi fun f hf => ?_)
    have hf : 0 < f := hf
    rw [← lintegral_const_mul _ mP]
    exact lintegral_congr_ae ((lens_eq3 .left hf).mono fun h hh => by simp only [hh, ENNReal.toReal_ofReal hf.le])
  rw [integral_congr_ae key]
  rw [e2] at hfin
  have h9 := integral_toReal m3.aemeasurable (ae_lt_top m3 hfin.ne)
  rw [e2]
  exact (congrArg ENNReal.ofReal h9).trans (ENNReal.ofReal_toReal hfin.ne)

end CriticalFK.P435
