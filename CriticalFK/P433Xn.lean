import CriticalFK.P433Dom2

/-! P433, part X: moments of the data off the disk, and the tail of the height. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l x M' : ℝ}

/-- The far area. -/
def Cpl.NA (c : Cpl) (η a : ℝ) (q : Om) : ℝ≥0∞ := ar η (tagFld η a 1 (c.Gs q) 0) outC

theorem Cpl.mN (c : Cpl) : Measurable (c.N η a) :=
  (measurable_ln meas_outR).comp (((S24N12.measurable_tagFld η a 1).comp (measurable_prodMk_right (y := (0 : ℝ)))).comp c.mGs)
theorem Cpl.mNA (c : Cpl) : Measurable (c.NA η a) :=
  (measurable_ar meas_outC).comp (((S24N12.measurable_tagFld η a 1).comp (measurable_prodMk_right (y := (0 : ℝ)))).comp c.mGs)

theorem Cpl.ae_X (c : Cpl) (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) : ∀ᵐ q ∂P1, c.X η a q ≠ 0 ∧ c.X η a q ≠ ⊤ := by
  have m4 : MeasurePreserving c.Gs P1 freeH := ⟨c.mGs, c.lawGs⟩
  filter_upwards [m4.quasiMeasurePreserving.ae (ae_Tg hη ha)] with q h1
  exact lf_pos hη (h1 0).fi

/-- **The moments.** -/
theorem Cpl.xn_mom (c : Cpl) : ∃ (q g : ℝ) (C : ℝ≥0∞), 0 < q ∧ g ∈ Ico (3 / 2 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2,
    ∫⁻ y, (c.X η (1 / η) y)⁻¹ ^ (2 : ℝ) ∂P1 ≤ C ∧
    ∫⁻ y, ((c.X η (1 / η) y)⁻¹ * c.N η (1 / η) y) ^ q ∂P1 ≤ C ∧
    ∫⁻ y, ((c.X η (1 / η) y)⁻¹ ^ (2 : ℝ) * c.NA η (1 / η) y) ^ q ∂P1 ≤ C ∧
    ∀ K : ℝ, ∫⁻ y, {y | K < |c.xi η (1 / η) y|}.indicator (fun y => c.X η (1 / η) y ^ (2 * (1 / η) / η - 1)) y ∂P1 ≤ C * ENNReal.ofReal (Real.exp (-(q / 2 * K))) := by
  obtain ⟨q₀, g₀, C₀, hq, hq1, hg₀, hC₀, h0⟩ := c.vmom
  obtain ⟨q₁, g₁, C₁, hq₁, hq₁', hg₁, hC₁, h1⟩ := bead_mom
  have hE : ENNReal.ofReal (Real.exp 12) * (4 * C₁) < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hC₁)
  let q := min q₀ q₁ / 6
  have hq' : 0 < q := div_pos (lt_min hq hq₁) (by norm_num)
  have hqa : 6 * q ≤ q₀ := by have := min_le_left q₀ q₁; show 6 * (min q₀ q₁ / 6) ≤ q₀; linarith
  have hqb : 6 * q ≤ q₁ := by have := min_le_right q₀ q₁; show 6 * (min q₀ q₁ / 6) ≤ q₁; linarith
  let E3 := ENNReal.ofReal (3 * Real.exp 3)
  have hE3 : 1 ≤ E3 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 by norm_num)])
  have hCt : C₀ + 2 < ⊤ := ENNReal.add_lt_top.2 ⟨hC₀, by norm_num⟩
  refine ⟨q, max g₀ g₁, 2 * E3 * (C₀ + 2) + ENNReal.ofReal (Real.exp 12) * (4 * C₁), hq', ⟨hg₀.1.trans (le_max_left _ _), max_lt hg₀.2 hg₁.2⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) hCt, hE⟩, fun η hη => ?_⟩
  have hη' : η ∈ Ioo g₀ 2 := ⟨(le_max_left _ _).trans_lt hη.1, hη.2⟩
  have hη₁ : η ∈ Ioo g₁ 2 := ⟨(le_max_right _ _).trans_lt hη.1, hη.2⟩
  have hη3 : η ∈ Ioo (3 / 2 : ℝ) 2 := ⟨hg₀.1.trans_lt hη'.1, hη.2⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hη3.1], hη.2⟩
  have hη1 : η ∈ Icc (0 : ℝ) 2 := ⟨hη0.1.le, hη.2.le⟩
  have ha := a_mem hη3
  have ha0 : 0 < 1 / η := by linarith [ha.1]
  let V : Om → ℝ≥0∞ := fun y => VV q₀ (c.X η (1 / η) y) 1 (c.N η (1 / η) y) 1 (ED (c.D (c.O y)))
  have mD : Measurable fun y => ED (c.D (c.O y)) := by
    have m : Measurable fun y => c.D (c.O y) := c.mD.comp c.mO
    exact m.exp.ennreal_ofReal.add m.neg.exp.ennreal_ofReal
  have hV : ∫⁻ y, V y ∂P1 ≤ C₀ + 2 := by
    obtain ⟨H⟩ := exists_hlf (dDr_pos hη0)
    have mV : Measurable V := by
      have m1 := c.mX (η := η) (a := 1 / η)
      have m2 := c.mN (η := η) (a := 1 / η)
      exact ((((((measurable_const.add (m1.pow_const _)).add (m1.pow_const _)).add mD).add (m2.pow_const _)).add measurable_const).add measurable_const)
    have m2 : MeasurePreserving (Prod.snd : TwoSided × Om → Om) QQ P1 := measurePreserving_snd
    have hQ : IsProbabilityMeasure QQ := by unfold QQ; infer_instance
    calc ∫⁻ y, V y ∂P1 = ∫⁻ r, V r.2 ∂QQ := (m2.lintegral_comp mV).symm
      _ ≤ ∫⁻ r, (c.V H q₀ (1 / η) 1 1 1 c.Y r + 2) ∂QQ := lintegral_mono fun r => by
          show VV _ _ _ _ _ _ ≤ VV _ _ _ _ _ _ + 2
          unfold VV
          rw [ENNReal.one_rpow, ENNReal.one_rpow]
          generalize 1 + c.X η (1 / η) r.2 ^ (-2 : ℝ) + c.X η (1 / η) r.2 ^ q₀ + ED (c.D (c.O r.2)) + c.N η (1 / η) r.2 ^ q₀ = A
          rw [add_assoc A, one_add_one_eq_two, add_assoc A, add_assoc A]
          gcongr
          exact le_add_self
      _ = ∫⁻ r, c.V H q₀ (1 / η) 1 1 1 c.Y r ∂QQ + 2 := by rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ _ := by gcongr; exact h0 η hη' H 1 1 1 c.Y c.mY c.lawY
  have big : ∫⁻ y, E3 * V y ∂P1 ≤ E3 * (C₀ + 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
  have b1 : E3 * (C₀ + 2) ≤ 2 * E3 * (C₀ + 2) + ENNReal.ofReal (Real.exp 12) * (4 * C₁) := by
    rw [mul_assoc, two_mul]; exact le_self_add.trans le_self_add
  have aX := c.ae_X hη0 ha0
  refine ⟨?_, ?_, ?_, fun K => ?_⟩
  · refine (lintegral_mono fun y => ?_).trans (big.trans b1)
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    exact ((le_add_self.trans le_self_add).trans VV_mem.2.1).trans (le_mul_of_one_le_left' hE3)
  · refine (lintegral_mono_ae (aX.mono fun y hy => ?_)).trans (big.trans b1)
    have h := pw_far (q₀ := q₀) (q := q) (s := 0) (W := 1) (J := 1) (N := c.N η (1 / η) y) (D := c.D (c.O y)) hy.1 hy.2 ⟨le_rfl, by norm_num⟩ hq' (by linarith) (by linarith)
    rwa [neg_zero, ENNReal.rpow_zero, one_mul] at h
  · have m4 : MeasurePreserving c.Gs P1 freeH := ⟨c.mGs, c.lawGs⟩
    have ma : Measurable fun G : HField => ar η (tagFld η (1 / η) 1 G 0) outC ^ (q * 3) :=
      ((measurable_ar meas_outC).comp ((S24N12.measurable_tagFld η (1 / η) 1).comp (measurable_prodMk_right (y := (0 : ℝ))))).pow_const _
    have o1 := (out_mom hη0 ha0 (q := q * 3) (by linarith) (by linarith) (by nlinarith [ha.1, hη.2])).2
    have o2 : ∫⁻ y, c.NA η (1 / η) y ^ (q * 3) ∂P1 ≤ ENNReal.ofReal (Real.exp 12) * (4 * C₁) := by
      refine (m4.lintegral_comp ma).le.trans (o1.trans ?_)
      gcongr; exact (h1 η hη₁ _ ⟨ha0.le, ha.2⟩ (q * 3) ⟨by linarith, by linarith⟩).2
    calc _ ≤ ∫⁻ y, (2 * (E3 * V y) + c.NA η (1 / η) y ^ (q * 3)) ∂P1 := lintegral_mono fun y => by
          have e : ((c.X η (1 / η) y)⁻¹ ^ (2 : ℝ) * c.NA η (1 / η) y) ^ q = c.X η (1 / η) y ^ (-(2 * q)) * 1 * c.NA η (1 / η) y ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_one]
          rw [e]
          refine (mul3 _ _ _).trans (add_le_add ?_ (ENNReal.rpow_mul _ _ _).symm.le)
          rw [two_mul (E3 * V y), ENNReal.one_rpow]
          refine add_le_add ?_ (VV_mem.1.trans (le_mul_of_one_le_left' hE3))
          rw [← ENNReal.rpow_mul, show -(2 * q) * 3 = -(6 * q) by ring]
          exact ((rpow_neg_small (by linarith) (by linarith)).trans (le_self_add.trans VV_mem.2.1)).trans (le_mul_of_one_le_left' hE3)
      _ = ∫⁻ y, 2 * (E3 * V y) ∂P1 + ∫⁻ y, c.NA η (1 / η) y ^ (q * 3) ∂P1 := lintegral_add_right _ (c.mNA.pow_const _)
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (by norm_num)]
          refine add_le_add ((mul_le_mul_right big 2).trans (mul_assoc _ _ _).symm.le) o2
  · have pe : ∀ t u : ℝ, ENNReal.ofReal (Real.exp t) ^ u = ENNReal.ofReal (Real.exp (u * t)) := fun t u => by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
    have key : ∀ᵐ y ∂P1, {y | K < |c.xi η (1 / η) y|}.indicator (fun y => c.X η (1 / η) y ^ (2 * (1 / η) / η - 1)) y ≤
        ENNReal.ofReal (Real.exp (-(q / 2 * K))) * (2 * (E3 * V y)) := aX.mono fun y hy => by
      by_cases hK : K < |c.xi η (1 / η) y|
      · rw [indicator_of_mem (show y ∈ {y | K < |c.xi η (1 / η) y|} from hK)]
        have u1 := pw_up (q₀ := q₀) (q := q) (W := 1) (J := 1) (N := c.N η (1 / η) y) (D := c.D (c.O y)) hy.1 hy.2 hη1 (c_mem hη3) (s_mem hη3) hq' (by linarith) (by linarith)
        have u2 := pw_low (q₀ := q₀) (q := q) (W := 1) (J := 1) (N := c.N η (1 / η) y) (D := c.D (c.O y)) hy.1 hy.2 hη1 (c_mem hη3) (s_mem hη3) hq' (by linarith) (by linarith)
        rw [mul_one, neg_neg, ← c.Z_eq hη0.1 hy.1 hy.2] at u1 u2
        unfold Cpl.Z at u1 u2
        rw [pe] at u1 u2
        have hx : ∀ t : ℝ, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(q / 2 * K))) * ENNReal.ofReal (Real.exp t) → ∀ A B : ℝ≥0∞, A * ENNReal.ofReal (Real.exp t) ≤ B →
            A ≤ ENNReal.ofReal (Real.exp (-(q / 2 * K))) * B := fun t h1 A B h2 => by
          calc A ≤ A * (ENNReal.ofReal (Real.exp (-(q / 2 * K))) * ENNReal.ofReal (Real.exp t)) := le_mul_of_one_le_right' h1
            _ = ENNReal.ofReal (Real.exp (-(q / 2 * K))) * (A * ENNReal.ofReal (Real.exp t)) := by ring
            _ ≤ _ := by gcongr
        have hy1 : ∀ t : ℝ, q / 2 * K ≤ t → (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(q / 2 * K))) * ENNReal.ofReal (Real.exp t) := fun t ht => by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
        have two : E3 * V y ≤ 2 * (E3 * V y) := by rw [two_mul]; exact le_self_add
        rcases le_total 0 (c.xi η (1 / η) y) with h | h
        · rw [abs_of_nonneg h] at hK
          refine (hx _ (hy1 _ ?_) _ _ u1).trans (mul_le_mul_right two _)
          nlinarith [mul_pos hq' (show (0 : ℝ) < η - 1 by linarith [hη3.1]), mul_nonneg (mul_nonneg hq'.le h) (show (0 : ℝ) ≤ η - 1 by linarith [hη3.1])]
        · rw [abs_of_nonpos h] at hK
          refine (hx _ (hy1 _ ?_) _ _ u2).trans (mul_le_mul_right two _)
          nlinarith [mul_pos hq' (show (0 : ℝ) < η - 1 by linarith [hη3.1]), mul_nonneg (mul_nonneg hq'.le (neg_nonneg.2 h)) (show (0 : ℝ) ≤ η - 1 by linarith [hη3.1])]
      · rw [indicator_of_notMem (show y ∉ {y | K < |c.xi η (1 / η) y|} from hK)]; exact zero_le
    refine (lintegral_mono_ae key).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num), mul_comm]
    refine mul_le_mul_left (((mul_le_mul_right big 2).trans (mul_assoc _ _ _).symm.le).trans le_self_add) _

end CriticalFK.P433
