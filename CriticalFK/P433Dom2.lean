import CriticalFK.P433Dom
import CriticalFK.P433Pw
import CriticalFK.P433Out
import CriticalFK.P433Ref
import CriticalFK.P433Fx

/-! P433, part D2: the integrand in the height is dominated, uniformly in `η`, `l` and `x`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l x M' : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- The bound, for the lateral field `Z`. -/
def Cpl.V (c : Cpl) (H : Hlf (dDr η)) (q₀ a l x M' : ℝ) (Z : Om → HField) (r : TwoSided × Om) : ℝ≥0∞ :=
  VV q₀ (c.X η a r.2) (ln η (hl (dDr η) η (c.om H l x M' Z r)) univ) (c.N η a r.2) (ln η (hl (dDr η) η (c.om H l x M' Z r)) Jp) (ED (c.D (c.O r.2)))

theorem a_mem (hη : η ∈ Ioo (3 / 2 : ℝ) 2) : 1 / η ∈ Ioc (1 / 2 : ℝ) 1 := by
  have h0 : 0 < η := by linarith [hη.1]
  exact ⟨by rw [div_lt_div_iff₀ two_pos h0]; linarith [hη.2], by rw [div_le_one h0]; linarith [hη.1]⟩

/-- The exponent of the weight. -/
theorem s_mem (hη : η ∈ Ioo (3 / 2 : ℝ) 2) : -(2 * (1 / η) / η - 1) ∈ Icc (0 : ℝ) (1 / 2) := by
  have h0 : 0 < η := by linarith [hη.1]
  have e : 2 * (1 / η) / η = 2 / (η * η) := by field_simp
  rw [e]
  have h1 : 2 / (η * η) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [hη.1]
  have h2 : 1 / 2 ≤ 2 / (η * η) := by rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith [hη.1, hη.2]
  constructor <;> linarith

/-- **All moments.** -/
theorem Cpl.vmom (c : Cpl) : ∃ (q₀ g : ℝ) (C : ℝ≥0∞), 0 < q₀ ∧ q₀ ≤ 1 / 8 ∧ g ∈ Ico (3 / 2 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∀ (H : Hlf (dDr η)) (l x M' : ℝ)
    (Z : Om → HField), Measurable Z → P1.map Z = latL → ∫⁻ r, c.V H q₀ (1 / η) l x M' Z r ∂QQ ≤ C := by
  obtain ⟨q₀, g₁, C₁, hq, hq1, hg₁, hC₁, h1⟩ := bead_mom
  obtain ⟨g₂, C₂, hg₂, hC₂, h2⟩ := hl_neg one_pos le_rfl
  obtain ⟨g₃, C₃, hg₃, hC₃, h3⟩ := left_neg two_pos
  have hD : ∫⁻ q, ED (c.D (c.O q)) ∂P1 < ⊤ := by
    have m : Measurable fun q => ENNReal.ofReal (Real.exp (c.D (c.O q))) := (c.mD.comp c.mO).exp.ennreal_ofReal
    unfold ED
    rw [lintegral_add_left m]
    exact ENNReal.add_lt_top.2 ⟨by simpa using c.mom 1, by simpa using c.mom (-1)⟩
  have hC4 : ENNReal.ofReal (Real.exp 12) * (4 * C₁) < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hC₁)
  refine ⟨q₀, max (3 / 2) (max g₁ (max g₂ g₃)), 1 + C₃ + ENNReal.ofReal (Real.exp 12) * (4 * C₁) + ∫⁻ q, ED (c.D (c.O q)) ∂P1 +
      ENNReal.ofReal (Real.exp 12) * (4 * C₁) + C₁ + C₂, hq, hq1, ⟨le_max_left _ _, max_lt (by norm_num) (max_lt hg₁.2 (max_lt hg₂.2 hg₃.2))⟩, ?_, ?_⟩
  · simp only [ENNReal.add_lt_top]; exact ⟨⟨⟨⟨⟨⟨ENNReal.one_lt_top, hC₃⟩, hC4⟩, hD⟩, hC4⟩, hC₁⟩, hC₂⟩
  · intro η hη H l x M' Z mZ hZ
    simp only [mem_Ioo, max_lt_iff] at hη
    obtain ⟨⟨e0, e1, e2, e3⟩, e4⟩ := hη
    have hη : η ∈ Ioo (3 / 2 : ℝ) 2 := ⟨e0, e4⟩
    have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, e4⟩
    have ha := a_mem hη
    have hab : 1 / η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    have hP : (twoSided.prod latL : Measure (TwoSided × HField)) = S04.stripNoiseLaw := rfl
    have mp := c.mpom H l x M' mZ hZ
    have mG : MeasurePreserving c.Gs P1 freeH := ⟨c.mGs, c.lawGs⟩
    have m2 : MeasurePreserving (Prod.snd : TwoSided × Om → Om) QQ P1 := measurePreserving_snd
    have o1 := (out_mom hη0 (by linarith [ha.1] : 0 < 1 / η) hq (by linarith) (by nlinarith [ha.1])).1
    have o2 : ENNReal.ofReal (Real.exp 12) * (4 * ∫⁻ ω, ln η (hl (1 / η) η ω) univ ^ q₀ ∂twoSided.prod latL) ≤ ENNReal.ofReal (Real.exp 12) * (4 * C₁) := by
      gcongr; exact (h1 η ⟨e1, e4⟩ _ hab q₀ ⟨hq, le_rfl⟩).1
    have mo : Measurable fun G : HField => ln η (tagFld η (1 / η) 1 G 0) outR ^ q₀ :=
      ((measurable_ln meas_outR).comp ((S24N12.measurable_tagFld η (1 / η) 1).comp (measurable_prodMk_right (y := (0 : ℝ))))).pow_const _
    have mx : Measurable fun G : HField => x₀ η (1 / η) G := measurable_x₀
    have a1 : ∫⁻ r, c.X η (1 / η) r.2 ^ (-2 : ℝ) ∂QQ ≤ C₃ := by
      calc _ = ∫⁻ q, c.X η (1 / η) q ^ (-2 : ℝ) ∂P1 := m2.lintegral_comp (c.mX.pow_const _)
        _ = ∫⁻ G, x₀ η (1 / η) G ^ (-2 : ℝ) ∂freeH := mG.lintegral_comp (mx.pow_const _)
        _ ≤ _ := h3 η ⟨e3, e4⟩ _ ⟨by linarith [ha.1], ha.2⟩
    have a2 : ∫⁻ r, c.N η (1 / η) r.2 ^ q₀ ∂QQ ≤ ENNReal.ofReal (Real.exp 12) * (4 * C₁) := by
      calc _ = ∫⁻ q, c.N η (1 / η) q ^ q₀ ∂P1 := m2.lintegral_comp (f := fun q => c.N η (1 / η) q ^ q₀) (mo.comp c.mGs)
        _ = ∫⁻ G, ln η (tagFld η (1 / η) 1 G 0) outR ^ q₀ ∂freeH := mG.lintegral_comp mo
        _ ≤ _ := o1.trans o2
    have a3 : ∫⁻ r, c.X η (1 / η) r.2 ^ q₀ ∂QQ ≤ ENNReal.ofReal (Real.exp 12) * (4 * C₁) :=
      (lintegral_mono fun r => ENNReal.rpow_le_rpow (measure_mono left_out) hq.le).trans a2
    have a4 : ∫⁻ r, ln η (hl (dDr η) η (c.om H l x M' Z r)) univ ^ q₀ ∂QQ ≤ C₁ := by
      rw [mp.lintegral_comp (f := fun ω => ln η (hl (dDr η) η ω) univ ^ q₀) (((measurable_ln .univ).comp (P283.measurable_hl _ _)).pow_const _), hP]
      exact (h1 η ⟨e1, e4⟩ _ (dDr_mem hη) q₀ ⟨hq, le_rfl⟩).1
    have a5 : ∫⁻ r, ln η (hl (dDr η) η (c.om H l x M' Z r)) Jp ^ (-1 : ℝ) ∂QQ ≤ C₂ := by
      rw [mp.lintegral_comp (f := fun ω => ln η (hl (dDr η) η ω) Jp ^ (-1 : ℝ)) (((measurable_ln measurableSet_Ioo).comp (P283.measurable_hl _ _)).pow_const _)]
      exact h2 η ⟨e2, e4⟩ _ (dDr_mem hη)
    have a6 : ∫⁻ r, ED (c.D (c.O r.2)) ∂QQ = ∫⁻ q, ED (c.D (c.O q)) ∂P1 := by
      have m := c.mD.comp c.mO
      exact m2.lintegral_comp (f := fun q => ED (c.D (c.O q))) (m.exp.ennreal_ofReal.add m.neg.exp.ennreal_ofReal)
    have n1 : Measurable fun r : TwoSided × Om => c.X η (1 / η) r.2 := c.mX.comp measurable_snd
    have n2 : Measurable fun r : TwoSided × Om => c.N η (1 / η) r.2 ^ q₀ := mo.comp (c.mGs.comp measurable_snd)
    have n3 : Measurable fun r : TwoSided × Om => ED (c.D (c.O r.2)) := by
      have m : Measurable fun r : TwoSided × Om => c.D (c.O r.2) := c.mD.comp (c.mO.comp measurable_snd)
      exact m.exp.ennreal_ofReal.add m.neg.exp.ennreal_ofReal
    have n4 : Measurable fun r => ln η (hl (dDr η) η (c.om H l x M' Z r)) univ ^ q₀ :=
      (((measurable_ln .univ).comp (P283.measurable_hl _ _)).comp mp.measurable).pow_const _
    unfold Cpl.V VV
    have hQ : IsProbabilityMeasure QQ := by unfold QQ; infer_instance
    have b0 : Measurable fun _ : TwoSided × Om => (1 : ℝ≥0∞) := measurable_const
    have b1 := b0.add (n1.pow_const (-2 : ℝ))
    have b2 := b1.add (n1.pow_const q₀)
    have b3 := b2.add n3
    have b4 := b3.add n2
    have b5 := b4.add n4
    refine (lintegral_add_left b5 _).le.trans (add_le_add ?_ a5)
    refine (lintegral_add_left b4 _).le.trans (add_le_add ?_ a4)
    refine (lintegral_add_left b3 _).le.trans (add_le_add ?_ a2)
    refine (lintegral_add_left b2 _).le.trans (add_le_add ?_ a6.le)
    refine (lintegral_add_left b1 _).le.trans (add_le_add ?_ a3)
    refine (lintegral_add_left measurable_const _).le.trans (add_le_add ?_ a1)
    simp

/-- The factor `Z` of the height. -/
theorem Cpl.Z_eq (c : Cpl) (hη : 0 < η) {q : Om} (h0 : c.X η a q ≠ 0) (ht : c.X η a q ≠ ⊤) :
    c.Z η a q = ENNReal.ofReal (Real.exp (η / 2 * (c.D (c.O q) + (η - a - dDr η)))) * (c.X η a q)⁻¹ := by
  have hX := ENNReal.toReal_pos h0 ht
  unfold Cpl.Z Cpl.xi
  rw [show η / 2 * (c.D (c.O q) - 2 / η * Real.log (c.X η a q).toReal + (η - a - dDr η)) =
      η / 2 * (c.D (c.O q) + (η - a - dDr η)) + -Real.log (c.X η a q).toReal by field_simp; ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.exp_neg, Real.exp_log hX, ENNReal.ofReal_inv_of_pos hX, ENNReal.ofReal_toReal ht]

theorem c_mem (hη : η ∈ Ioo (3 / 2 : ℝ) 2) : |η - 1 / η - dDr η| ≤ 3 := by
  have h1 := a_mem hη
  have h2 := dDr_mem hη
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hη.1, hη.2]

/-- The tests: bounded, and zero unless the length on the right is in `[δ, 1/δ]`. -/
structure Tst (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (S : ℝ≥0∞) (δ : ℝ) : Prop where
  d0 : 0 < δ
  d1 : δ ≤ 1
  St : S < ⊤
  le : ∀ p y, χ p * G y ≤ S
  supp : ∀ p y, χ p * G y ≠ 0 → p.2 ∈ Icc δ δ⁻¹

theorem Tst.obs {S : ℝ≥0∞} {δ : ℝ} (T : Tst χ G S δ) {p : ℝ} {B : Set ℝ} {k : HField} :
    obs χ G η p B k ≤ S ∧ (obs χ G η p B k ≠ 0 → ENNReal.ofReal δ ≤ ln η k (Ioi p) ∧ ln η k (Ioi p) ≤ ENNReal.ofReal δ⁻¹) := by
  refine ⟨T.le _ _, fun h => ?_⟩
  have h1 := T.supp _ _ h
  have h2 : ln η k (Ioi p) ≠ ⊤ := fun e => by
    have h3 := h1.1
    simp only [e, ENNReal.toReal_top] at h3
    linarith [T.d0]
  exact ⟨ENNReal.ofReal_le_of_le_toReal h1.1, by rw [← ENNReal.ofReal_toReal h2]; exact ENNReal.ofReal_le_ofReal h1.2⟩

/-- The constant of the pointwise bound. -/
def KD (S : ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ := S * ENNReal.ofReal (δ⁻¹ * (6 * Real.exp 4))

theorem KD_lt {S : ℝ≥0∞} (h : S < ⊤) (δ : ℝ) : KD S δ < ⊤ := ENNReal.mul_lt_top h ENNReal.ofReal_lt_top

/-- **Pointwise, for the field with the tag.** -/
theorem Cpl.dom_k (c : Cpl) {S : ℝ≥0∞} {δ q₀ : ℝ} (T : Tst χ G S δ) (hq : 0 < q₀) (hq1 : q₀ ≤ 1 / 8) (hη : η ∈ Ioo (3 / 2 : ℝ) 2) {H : Hlf (dDr η)}
    (hlx : 0 < l * x) (hu : 2 / η * Real.log (l * x) < M') {r : TwoSided × Om} (F : Fx c H (1 / η) l x M' r) :
    c.X η (1 / η) r.2 ^ (2 * (1 / η) / η - 1) * thE χ G η (c.k H (1 / η) l x M' r) ≤
      KD S δ * ENNReal.ofReal (Real.exp (-(q₀ / 6 * |M'|))) * c.V H q₀ (1 / η) l x M' c.Y r := by
  have ha := a_mem hη
  have h0 : 0 < η := by linarith [hη.1]
  obtain ⟨h1, h2⟩ := F.right hη ⟨by linarith [ha.1], ha.2⟩ hlx hu
  rw [c.Z_eq h0 F.X0.1 F.X0.2] at h1 h2
  have h3 := T.obs (η := η) (p := Real.exp 1) (B := Ioo 0 (Real.exp 1)) (k := c.k H (1 / η) l x M' r)
  have h4 := pw_main (q₀ := q₀) (q := q₀ / 3) F.X0.1 F.X0.2 ⟨by linarith [hη.1], hη.2.le⟩ (c_mem hη) (s_mem hη) (by positivity) (by linarith) (by linarith)
    T.d0 T.d1 h3.1 h3.2 h1 h2
  rw [neg_neg, show q₀ / 3 / 2 = q₀ / 6 by ring] at h4
  exact h4

/-- **Pointwise, for the field of the main term.** -/
theorem Cpl.dom_kB (c : Cpl) {S : ℝ≥0∞} {δ q₀ : ℝ} (T : Tst χ G S δ) (hq : 0 < q₀) (hq1 : q₀ ≤ 1 / 8) (hη : η ∈ Ioo (3 / 2 : ℝ) 2) {H : Hlf (dDr η)}
    {r : TwoSided × Om} (hX : c.X η (1 / η) r.2 ≠ 0 ∧ c.X η (1 / η) r.2 ≠ ⊤) (hb : Continuous (hat 2 (dDr η) r.1))
    (hY : LG η (dil hWin (-c.L H l x M' r.1) (c.Y' r.2))) :
    c.X η (1 / η) r.2 ^ (2 * (1 / η) / η - 1) * thB χ G η (c.kB H (1 / η) l x M' r) ≤
      KD S δ * ENNReal.ofReal (Real.exp (-(q₀ / 6 * |M'|))) * c.V H q₀ (1 / η) l x M' c.Y' r := by
  have h0 : 0 < η := by linarith [hη.1]
  have e := kB_right (M' := M') (l := l) (x := x) (a := 1 / η) (c := c) (H := H) ⟨h0, hη.2⟩ hb hY
  have g1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one)
  have h1 : ln η (c.kB H (1 / η) l x M' r) (Ioi 0) ≤ ENNReal.ofReal (Real.exp (η / 2 * M')) *
      (ENNReal.ofReal (Real.exp 1) * (c.Z η (1 / η) r.2 * ln η (hl (dDr η) η (c.om H l x M' c.Y' r)) univ) + (c.X η (1 / η) r.2)⁻¹ * c.N η (1 / η) r.2) := by
    rw [e]
    refine mul_le_mul_right (le_trans ?_ le_self_add) _
    exact (mul_le_mul_right (measure_mono (subset_univ _)) _).trans (le_mul_of_one_le_left' g1)
  have h2 : ENNReal.ofReal (Real.exp (η / 2 * M')) * (c.Z η (1 / η) r.2 * ln η (hl (dDr η) η (c.om H l x M' c.Y' r)) Jp) ≤
      ENNReal.ofReal (Real.exp 1) * ln η (c.kB H (1 / η) l x M' r) (Ioi 0) := by
    rw [← e]
    exact (measure_mono fun x hx => (Jp_small hx).1).trans (le_mul_of_one_le_left' g1)
  rw [c.Z_eq h0 hX.1 hX.2] at h1 h2
  have h3 := T.obs (η := η) (p := 0) (B := Iio 0) (k := c.kB H (1 / η) l x M' r)
  have h4 := pw_main (q₀ := q₀) (q := q₀ / 3) hX.1 hX.2 ⟨by linarith [hη.1], hη.2.le⟩ (c_mem hη) (s_mem hη) (by positivity) (by linarith) (by linarith)
    T.d0 T.d1 h3.1 h3.2 h1 h2
  rw [neg_neg, show q₀ / 3 / 2 = q₀ / 6 by ring] at h4
  exact h4

/-- The facts of the main term, for every height. -/
theorem Cpl.ae_kB (c : Cpl) (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) (H : Hlf (dDr η)) (l x M' : ℝ) :
    ∀ᵐ r ∂QQ, (c.X η a r.2 ≠ 0 ∧ c.X η a r.2 ≠ ⊤) ∧ Continuous (hat 2 (dDr η) r.1) ∧ LG η (dil hWin (-c.L H l x M' r.1) (c.Y' r.2)) := by
  have m1 : MeasurePreserving (Prod.snd : TwoSided × Om → Om) QQ P1 := measurePreserving_snd
  have m3 : MeasurePreserving (Prod.snd : TwoSided × HField → HField) (twoSided.prod latL) latL := measurePreserving_snd
  have m4 : MeasurePreserving c.Gs P1 freeH := ⟨c.mGs, c.lawGs⟩
  filter_upwards [m1.quasiMeasurePreserving.ae (m4.quasiMeasurePreserving.ae (ae_Tg hη ha)), (c.mpom H l x M' c.mY' c.lawY').quasiMeasurePreserving.ae P98.hat_continuous,
    (c.mpom H l x M' c.mY' c.lawY').quasiMeasurePreserving.ae (m3.quasiMeasurePreserving.ae (ae_LG hη))] with r h1 h2 h3
  exact ⟨lf_pos hη (h1 0).fi, h2 _, h3⟩

end CriticalFK.P433
