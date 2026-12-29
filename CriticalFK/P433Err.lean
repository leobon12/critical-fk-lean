import CriticalFK.P433Sm
import CriticalFK.P433Xn
import CriticalFK.P433Moll

/-! P433, part E: all errors at the tag are small in probability. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open CriticalFK.P98 (far)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

/-- A sequence of parameters. -/
structure Sq (g : ℝ) where
  η : ℕ → ℝ
  l : ℕ → ℝ
  H : ∀ n, Hlf (dDr (η n))
  mem : ∀ n, η n ∈ Ioo g 2
  two : Tendsto η atTop (𝓝 2)
  l0 : ∀ n, 0 < l n
  lz : Tendsto l atTop (𝓝 0)

variable {g : ℝ} (c : Cpl) (S : Sq g) (x M' : ℝ)

/-- The place of the maximum. -/
def La (n : ℕ) (r : TwoSided × Om) : ℝ := c.L (S.H n) (S.l n) x M' r.1

def er1 (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ := sz (Real.exp (-(La c S x M' n r / 2))) (c.Y r.2, c.Y' r.2)
def er2 (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(La c S x M' n r / 2)))
def er3 (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ :=
  ln (S.η n) (hl (dDr (S.η n)) (S.η n) (c.om (S.H n) (S.l n) x M' c.Y r)) {y | Real.exp (La c S x M' n r / 2) ≤ ‖y‖}
def er4 (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ :=
  ar (S.η n) (hl (dDr (S.η n)) (S.η n) (c.om (S.H n) (S.l n) x M' c.Y r)) {y | Real.exp (La c S x M' n r / 2) ≤ ‖y‖}
def er5 (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ := ENNReal.ofReal (S.l n * x) * ((c.X (S.η n) (1 / S.η n) r.2)⁻¹ * c.N (S.η n) (1 / S.η n) r.2)
def er6 (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ := ENNReal.ofReal ((S.l n * x) ^ (2 : ℝ)) * ((c.X (S.η n) (1 / S.η n) r.2)⁻¹ ^ (2 : ℝ) * c.NA (S.η n) (1 / S.η n) r.2)

/-- The sum of all errors. -/
def er (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ :=
  er1 c S x M' n r + er2 c S x M' n r + er3 c S x M' n r + er4 c S x M' n r + er5 c S x n r + er6 c S x n r

variable {c S x M'}

theorem Sq.u_top (hg : 3 / 2 ≤ g) (hx : 0 < x) : Tendsto (fun n => 2 / S.η n * Real.log (S.l n * x)) atTop atBot := by
  have h1 : Tendsto (fun n => Real.log (S.l n * x)) atTop atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using S.lz.mul_const x, Eventually.of_forall fun n => mul_pos (S.l0 n) hx⟩)
  have h2 : Tendsto (fun n => 2 / S.η n) atTop (𝓝 1) := by
    have h := Tendsto.div (tendsto_const_nhds (x := (2 : ℝ))) S.two two_ne_zero
    rw [div_self two_ne_zero] at h; exact h
  exact h2.pos_mul_atBot one_pos h1

theorem mLa (n : ℕ) : Measurable (La c S x M' n) := (c.mLb (S.H n) x M').comp measurable_fst

instance : IsProbabilityMeasure QQ := by unfold QQ; infer_instance

/-- The facts at the tag, for all parameters with a tag inside. -/
def Good (c : Cpl) (S : Sq g) (x M' : ℝ) (r : TwoSided × Om) : Prop :=
  ∀ n, 2 / S.η n * Real.log (S.l n * x) < M' → Fx c (S.H n) (1 / S.η n) (S.l n) x M' r

theorem Sq.m32 (S : Sq g) (hg : 3 / 2 ≤ g) (n : ℕ) : S.η n ∈ Ioo (3 / 2 : ℝ) 2 := ⟨hg.trans_lt (S.mem n).1, (S.mem n).2⟩

theorem La_top (hg : 3 / 2 ≤ g) (hx : 0 < x) {r : TwoSided × Om} (F : Good c S x M' r) : Tendsto (fun n => La c S x M' n r) atTop atTop := by
  have hu := (Sq.u_top (S := S) hg hx).eventually_lt_atBot M'
  obtain ⟨n₀, h0⟩ := hu.exists
  refine max_far (F n₀ h0).cts (fun n => dDr_mem (S.m32 hg n)) (hu.mono fun n hn => (F n hn).L0) ?_
  have h3 : Tendsto (fun n => -(M' - 2 / S.η n * Real.log (S.l n * x))) atTop atBot := by
    have := tendsto_atBot_add_const_right atTop (-M') (Sq.u_top (S := S) hg hx)
    exact this.congr fun n => by ring
  exact h3.congr' (hu.mono fun n hn => (F n hn).top.symm)

theorem Ra_zero (hg : 3 / 2 ≤ g) (hx : 0 < x) {r : TwoSided × Om} (F : Good c S x M' r) :
    Tendsto (fun n => Real.exp (-(La c S x M' n r / 2))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp ((La_top hg hx F).atTop_div_const two_pos)

theorem sm1 (hg : 3 / 2 ≤ g) (hx : 0 < x) (hF : ∀ᵐ r ∂QQ, Good c S x M' r) : Sm QQ (er1 c S x M') := by
  refine sm_ae (fun n => ?_) (hF.mono fun r F => ?_)
  · refine .iSup fun k => ?_
    refine Measurable.ite (measurableSet_lt measurable_const ((mLa n).div_const 2).neg.exp) ?_ measurable_const
    exact ((measurable_szV k).comp ((c.mY.comp measurable_snd).prodMk (c.mY'.comp measurable_snd))).abs.ennreal_ofReal
  · obtain ⟨n₀, h0⟩ := ((Sq.u_top (S := S) hg hx).eventually_lt_atBot M').exists
    obtain ⟨gg, g1, g2, g3, -⟩ := (F n₀ h0).z2
    exact (sz_small (p := (c.Y r.2, c.Y' r.2)) g1 g2 g3).comp (tendsto_nhdsWithin_iff.2 ⟨Ra_zero hg hx F, Eventually.of_forall fun n => Real.exp_pos _⟩)

theorem sm2 (hg : 3 / 2 ≤ g) (hx : 0 < x) (hF : ∀ᵐ r ∂QQ, Good c S x M' r) : Sm QQ (er2 c S x M') := by
  refine sm_ae (fun n => ((mLa n).div_const 2).neg.exp.ennreal_ofReal) (hF.mono fun r F => ?_)
  have h := ENNReal.tendsto_ofReal (Ra_zero hg hx F)
  rw [ENNReal.ofReal_zero] at h; exact h

theorem rad (K : ℝ) : ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ n r, er2 c S x M' n r < ρ → |K| < La c S x M' n r / 2 := by
  refine ⟨ENNReal.ofReal (Real.exp (-|K|)), ENNReal.ofReal_pos.2 (Real.exp_pos _), fun n r h => ?_⟩
  have := Real.exp_lt_exp.1 ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 h)
  linarith

theorem far_sub {E : Type} [Norm E] {K t : ℝ} (h : |K| < t) : {y : E | Real.exp t ≤ ‖y‖} ⊆ far E K := fun y hy => by
  have h3 : Real.exp t ≤ ‖y‖ := hy
  have h4 : t ≤ Real.log ‖y‖ := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h3)).2 h3
  exact ((le_abs_self K).trans_lt (h.trans_le h4)).trans_le (le_abs_self _)

theorem noise_eq : (twoSided.prod latL : Measure (TwoSided × HField)) = S04.stripNoiseLaw := rfl

/-- A tail of the bead, transported. -/
theorem sm_bead (hu : Sm QQ (er2 c S x M')) {F : ℕ → ℝ → TwoSided × HField → ℝ≥0∞} (mF : ∀ n K, Measurable (F n K)) {q : ℝ} (hq : 0 < q)
    (hF : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K, ∀ n, ∫⁻ ω, F n K ω ^ q ∂S04.stripNoiseLaw ≤ δ) {f : ℕ → TwoSided × Om → ℝ≥0∞}
    (h : ∀ K n r, |K| < La c S x M' n r / 2 → f n r ≤ F n K (c.om (S.H n) (S.l n) x M' c.Y r)) : Sm QQ f := by
  have mp := fun n => c.mpom (S.H n) (S.l n) x M' c.mY c.lawY
  refine sm_tail hu (F := fun n K r => F n K (c.om (S.H n) (S.l n) x M' c.Y r)) (fun n K => (mF n K).comp (mp n).measurable) hq (fun δ hδ => ?_) fun K => ?_
  · obtain ⟨K, hK⟩ := hF δ hδ
    refine ⟨K, Eventually.of_forall fun n => ?_⟩
    have h1 := (mp n).lintegral_comp (f := fun ω => F n K ω ^ q) ((mF n K).pow_const _)
    rw [noise_eq] at h1
    exact h1.le.trans (hK n)
  · obtain ⟨ρ, h3, h4⟩ := rad (c := c) (S := S) (x := x) (M' := M') K
    exact ⟨ρ, h3, fun n r h5 => h K n r (h4 n r h5)⟩

theorem sm_far {b : ℕ → ℝ} {F : ℕ → Om → ℝ≥0∞} {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞} (hC : C < ⊤) (hb : Tendsto b atTop (𝓝 0)) (mF : ∀ n, Measurable (F n))
    (hF : ∀ n, ∫⁻ y, F n y ^ q ∂P1 ≤ C) : Sm QQ fun n r => ENNReal.ofReal (b n) * F n r.2 := by
  have ps : MeasurePreserving (Prod.snd : TwoSided × Om → Om) QQ P1 := measurePreserving_snd
  refine sm_mom (fun n => ((mF n).comp measurable_snd).const_mul _) hq (C := fun n => ENNReal.ofReal (b n) ^ q * C) ?_ (Eventually.of_forall fun n => ?_)
  · have h3 : Tendsto (fun n => ENNReal.ofReal (b n) ^ q) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp (ENNReal.tendsto_ofReal hb)
      simpa [Function.comp_def, hq] using this
    simpa using ENNReal.Tendsto.mul_const h3 (Or.inr hC.ne)
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)]
    exact mul_le_mul_right ((ps.lintegral_comp ((mF n).pow_const q)).le.trans (hF n)) _

/-- **The errors are small in probability.** -/
theorem Cpl.errs (c : Cpl) : ∃ g ∈ Ico (3 / 2 : ℝ) 2, ∀ (S : Sq g) (x M' : ℝ), 0 < x → (∀ᵐ r ∂QQ, Good c S x M' r) → Sm QQ (er c S x M') := by
  obtain ⟨q, g₁, C, hq, hg₁, hC, h1⟩ := c.xn_mom
  obtain ⟨p₁, p₂, g₂, hp₁, hp₂, hg₂, h2⟩ := hl_tail
  refine ⟨max g₁ g₂, ⟨hg₁.1.trans (le_max_left _ _), max_lt hg₁.2 hg₂.2⟩, fun S x M' hx hF => ?_⟩
  have hg : 3 / 2 ≤ max g₁ g₂ := hg₁.1.trans (le_max_left _ _)
  have s2 := sm2 hg hx hF
  have h3 : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K, ∀ n, _ := fun δ hδ => (h2 δ hδ).imp fun K hK n =>
    hK (S.η n) ⟨(le_max_right _ _).trans_lt (S.mem n).1, (S.mem n).2⟩ _ (dDr_mem (S.m32 hg n))
  have s3 : Sm QQ (er3 c S x M') := sm_bead s2 (F := fun n K ω => ln (S.η n) (hl (dDr (S.η n)) (S.η n) ω) (P98.far ℝ K))
    (fun n K => (measurable_ln (P98.measurableSet_far ℝ K)).comp (P283.measurable_hl _ _)) hp₁ (fun δ hδ => (h3 δ hδ).imp fun K hK n => (hK n).1)
    fun K n r h => measure_mono (far_sub h)
  have s4 : Sm QQ (er4 c S x M') := sm_bead s2 (F := fun n K ω => ar (S.η n) (hl (dDr (S.η n)) (S.η n) ω) (P98.far ℂ K))
    (fun n K => (measurable_ar (P98.measurableSet_far ℂ K)).comp (P283.measurable_hl _ _)) hp₂ (fun δ hδ => (h3 δ hδ).imp fun K hK n => (hK n).2)
    fun K n r h => measure_mono (far_sub h)
  have mg : ∀ n, S.η n ∈ Ioo g₁ 2 := fun n => ⟨(le_max_left _ _).trans_lt (S.mem n).1, (S.mem n).2⟩
  have lx : Tendsto (fun n => S.l n * x) atTop (𝓝 0) := by simpa using S.lz.mul_const x
  have s5 : Sm QQ (er5 c S x) := sm_far (F := fun n y => (c.X (S.η n) (1 / S.η n) y)⁻¹ * c.N (S.η n) (1 / S.η n) y) hq hC lx (fun n => c.mX.inv.mul c.mN)
    fun n => (h1 _ (mg n)).2.1
  have lx2 : Tendsto (fun n => (S.l n * x) ^ (2 : ℝ)) atTop (𝓝 0) := by simpa using lx.rpow_const (p := 2) (Or.inr (by norm_num))
  have s6 : Sm QQ (er6 c S x) := sm_far (F := fun n y => (c.X (S.η n) (1 / S.η n) y)⁻¹ ^ (2 : ℝ) * c.NA (S.η n) (1 / S.η n) y) hq hC lx2
    (fun n => (c.mX.inv.pow_const _).mul c.mNA) fun n => (h1 _ (mg n)).2.2.1
  exact ((((sm1 hg hx hF).add s2).add s3).add s4).add s5 |>.add s6

end CriticalFK.P433
