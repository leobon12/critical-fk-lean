import CriticalFK.P433Pro

/-! P433, part K: the integral over the heights and the positions, compared with the main term. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S24N15A (argF)
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-! ## Joint measurability -/

theorem mk3 (c : Cpl) (H : Hlf (dDr η)) (a l : ℝ) : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => c.k H a l p.1.1 p.1.2 p.2 := by
  have m0 : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => p.1.2 - 2 / η * Real.log (l * p.1.1) :=
    measurable_fst.snd.sub ((Real.measurable_log.comp (measurable_fst.fst.const_mul l)).const_mul _)
  have m1 : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => c.W H (p.1.2 - 2 / η * Real.log (l * p.1.1), p.2) := (c.mW H).comp (m0.prodMk measurable_snd)
  have m2 : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => 2 / η * Real.log (l * p.1.1 / (c.X η a p.2.2).toReal) :=
    (Real.measurable_log.comp ((measurable_fst.fst.const_mul l).div (c.mX.comp measurable_snd.snd).ennreal_toReal)).const_mul _
  exact (S24N12.measurable_tagFld η a 1).comp (m1.prodMk m2)

theorem mkB3 (c : Cpl) (H : Hlf (dDr η)) (a l : ℝ) : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => c.kB H a l p.1.1 p.1.2 p.2 := by
  have m0 : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => p.1.2 - 2 / η * Real.log (l * p.1.1) :=
    measurable_fst.snd.sub ((Real.measurable_log.comp (measurable_fst.fst.const_mul l)).const_mul _)
  have m1 : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => -c.L H l p.1.1 p.1.2 p.2.1 :=
    (S24N15A.measurable_argF.comp (H.mp.comp (m0.prodMk measurable_snd.fst))).neg
  exact meas_mk (measurable_fst.snd.add (c.mxi.comp measurable_snd.snd)) measurable_snd.fst (S24N15A.meas_dil m1 (c.mY'.comp measurable_snd.snd))

/-- The mean of the test at the tag, for one height and one position. -/
def Fk (c : Cpl) (H : Hlf (dDr η)) (a l : ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ r, c.X η a r.2 ^ (2 * a / η - 1) * thE χ G η (c.k H a l p.1 p.2 r) ∂QQ
def Fb (c : Cpl) (H : Hlf (dDr η)) (a l : ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ r, c.X η a r.2 ^ (2 * a / η - 1) * thB χ G η (c.kB H a l p.1 p.2 r) ∂QQ
def Ft (c : Cpl) (H : Hlf (dDr η)) (a l : ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ r, c.X η a r.2 ^ (2 * a / η - 1) * dst (thE χ G η (c.k H a l p.1 p.2 r)) (thB χ G η (c.kB H a l p.1 p.2 r)) ∂QQ

theorem mF3 (c : Cpl) (H : Hlf (dDr η)) (a l : ℝ) (hχ : Measurable χ) (hG : Measurable G) :
    Measurable (Fk c H a l χ G) ∧ Measurable (Fb c H a l χ G) ∧ Measurable (Ft c H a l χ G) := by
  have w : Measurable fun p : (ℝ × ℝ) × (TwoSided × Om) => c.X η a p.2.2 ^ (2 * a / η - 1) := (c.mX.comp measurable_snd.snd).pow_const _
  have m1 := (measurable_thE (η := η) hχ hG).comp (mk3 c H a l)
  have m2 := (measurable_thB (η := η) hχ hG).comp (mkB3 c H a l)
  exact ⟨(w.mul m1).lintegral_prod_right', (w.mul m2).lintegral_prod_right', (w.mul ((m1.sub m2).add (m2.sub m1))).lintegral_prod_right'⟩

theorem F_le (c : Cpl) (H : Hlf (dDr η)) (a l : ℝ) (hχ : Measurable χ) (hG : Measurable G) (p : ℝ × ℝ) :
    Fk c H a l χ G p ≤ Fb c H a l χ G p + Ft c H a l χ G p ∧ Fb c H a l χ G p ≤ Fk c H a l χ G p + Ft c H a l χ G p ∧
      Ft c H a l χ G p ≤ Fk c H a l χ G p + Fb c H a l χ G p := by
  have w : Measurable fun r : TwoSided × Om => c.X η a r.2 ^ (2 * a / η - 1) := (c.mX.comp measurable_snd).pow_const _
  have m1 := w.mul ((measurable_thE (η := η) hχ hG).comp (mk_k c H a l p.1 p.2))
  have m2 := w.mul ((measurable_thB (η := η) hχ hG).comp (c.mkB (a := a) (l := l) H p.1 p.2))
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (lintegral_mono fun r => ?_) (lintegral_add_left m2 _).le
    exact (mul_le_mul_right (dst_le _ _).1 _).trans (mul_add _ _ _).le
  · refine le_trans (lintegral_mono fun r => ?_) (lintegral_add_left m1 _).le
    exact (mul_le_mul_right (dst_le _ _).2 _).trans (mul_add _ _ _).le
  · refine le_trans (lintegral_mono fun r => ?_) (lintegral_add_left m1 _).le
    exact (mul_le_mul_right (add_le_add tsub_le_self tsub_le_self) _).trans (mul_add _ _ _).le

/-- **The domination in the height**, integrated over the samples. -/
theorem Cpl.dom_int (c : Cpl) : ∃ (q g : ℝ) (C : ℝ≥0∞), 0 < q ∧ g ∈ Ico (3 / 2 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∀ (H : Hlf (dDr η)) (l x : ℝ), 0 < l * x →
    ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (S : ℝ≥0∞) (δ : ℝ), Tst χ G S δ →
      (∀ᵐ M' : ℝ, 2 / η * Real.log (l * x) < M' → Fk c H (1 / η) l χ G (x, M') ≤ KD S δ * C * ENNReal.ofReal (Real.exp (-(q * |M'|)))) ∧
      ∀ M' : ℝ, Fb c H (1 / η) l χ G (x, M') ≤ KD S δ * C * ENNReal.ofReal (Real.exp (-(q * |M'|))) := by
  obtain ⟨q₀, g, C, hq, hq1, hg, hC, h⟩ := c.vmom
  refine ⟨q₀ / 6, g, C, by positivity, hg, hC, fun η hη H l x hlx χ G S δ T => ?_⟩
  have h32 : η ∈ Ioo (3 / 2 : ℝ) 2 := ⟨hg.1.trans_lt hη.1, hη.2⟩
  have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [h32.1], hη.2⟩
  have ha0 : 0 < 1 / η := by linarith [(a_mem h32).1]
  have fin : ∀ (M' : ℝ) {Z : Om → HField}, Measurable Z → P1.map Z = latL →
      ∫⁻ r, KD S δ * ENNReal.ofReal (Real.exp (-(q₀ / 6 * |M'|))) * c.V H q₀ (1 / η) l x M' Z r ∂QQ ≤ KD S δ * C * ENNReal.ofReal (Real.exp (-(q₀ / 6 * |M'|))) :=
    fun M' Z mZ hZ => by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (KD_lt T.St δ).ne ENNReal.ofReal_ne_top), mul_right_comm]
      gcongr; exact h η hη H l x M' Z mZ hZ
  constructor
  · filter_upwards [c.facts hη0 ha0 H hlx] with M' hF hu
    exact (lintegral_mono_ae ((hF hu).mono fun r F => c.dom_k T hq hq1 h32 hlx hu F)).trans (fin M' c.mY c.lawY)
  · intro M'
    exact (lintegral_mono_ae ((c.ae_kB hη0 ha0 H l x M').mono fun r F => c.dom_kB T hq hq1 h32 F.1 F.2.1 F.2.2)).trans (fin M' c.mY' c.lawY')

end CriticalFK.P433
