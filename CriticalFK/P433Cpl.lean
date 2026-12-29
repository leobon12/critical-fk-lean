import CriticalFK.P433Form
import CriticalFK.P433Couple

/-! P433, part V: the exact formula in the coupling: the path about the tag is a bead seen from its maximum. The variables are `x` (length on
the left over `l`), `M'` (height of the maximum up to a function of the rest), the two sides `b` of the maximum, and the rest `q`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S24N15A (farW mem_far far_le GoodMax unlin argF)
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

/-- The coupling. -/
structure Cpl where
  Y : Om → HField
  Y' : Om → HField
  Gs : Om → HField
  O : Om → Fld outW
  f : Fld outW → Fld farW
  D : Fld outW → ℝ
  g : MoT.HalfPath × Om → HField
  mY : Measurable Y
  mY' : Measurable Y'
  mGs : Measurable Gs
  mO : Measurable O
  mf : Measurable f
  mD : Measurable D
  mg : Measurable g
  lawg : (MoT.wiener.prod P1).map g = freeH
  lawGs : P1.map Gs = freeH
  lawY : P1.map Y = latL
  lawY' : P1.map Y' = latL
  ind : IndepFun Y' O P1
  out : ∀ q, restrictField farW (Gs q) = f (O q)
  far : ∀ᵐ p ∂MoT.wiener.prod P1, restrictField farW (g p) = restrictField farW (Gs p.2)
  near : ∀ᵐ p ∂MoT.wiener.prod P1, ∀ η a u : ℝ, nearFld η (tagFld η a 1 (g p) u) = restrictField halfUnit (Y p.2) +
      regular halfUnit fun z => √2 * p.1 (-Real.log ‖z‖).toNNReal + D (O p.2) + u + tagMean η a 1 (affChart 1 (Real.exp 1) z)
  harm : ∀ᵐ q ∂P1, ∃ g, Ev g ∧ g 0 = 0 ∧ restrictField halfUnit (Y q) = restrictField halfUnit (Y' q) + regular halfUnit g
  mom : ∀ s : ℝ, ∫⁻ q, ENNReal.ofReal (Real.exp (s * D (O q))) ∂P1 < ⊤

theorem exists_cpl : Nonempty Cpl := by
  obtain ⟨Y, Y', Gs, O, f, D, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := couple
  exact ⟨⟨Y, Y', Gs, O, f, D, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩⟩

/-- The paths seen from the maximum. -/
structure Hlf (d : ℝ) where
  p : ℝ × TwoSided → MoT.HalfPath
  mp : Measurable p
  prob : IsProbabilityMeasure (expLaw d)
  law : ((expLaw d).prod twoSided).map (fun r => unlin d (p r)) = MoT.wiener
  good : ∀ᵐ r ∂(expLaw d).prod twoSided, GoodMax d (p r) r.1 r.2

theorem exists_hlf {d : ℝ} (hd : 0 < d) : Nonempty (Hlf d) := by
  obtain ⟨h, p, h1, h2, h3⟩ := half_gen hd
  exact ⟨⟨p, h1, h, h2, h3⟩⟩

/-- The rest of the sample space. -/
abbrev QQ : Measure (TwoSided × Om) := twoSided.prod P1

variable {η a l d : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- The field at a height. -/
def Cpl.W (c : Cpl) {d : ℝ} (H : Hlf d) (r : ℝ × TwoSided × Om) : HField := c.g (unlin d (H.p (r.1, r.2.1)), r.2.2)

theorem Cpl.mW (c : Cpl) (H : Hlf d) : Measurable (c.W H) := by
  have m1 : Measurable fun r : ℝ × TwoSided × Om => unlin d (H.p (r.1, r.2.1)) :=
    (S24N15A.measurable_unlin d).comp (H.mp.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  exact c.mg.comp (m1.prodMk (measurable_snd.comp measurable_snd))

theorem Cpl.mpW (c : Cpl) (H : Hlf d) : MeasurePreserving (c.W H) ((expLaw d).prod QQ) freeH := by
  have := H.prob
  have m1 : MeasurePreserving (fun r : ℝ × TwoSided => unlin d (H.p r)) ((expLaw d).prod twoSided) MoT.wiener :=
    ⟨(S24N15A.measurable_unlin d).comp H.mp, H.law⟩
  have m2 := m1.prod (MeasurePreserving.id P1)
  have m3 : MeasurePreserving c.g (MoT.wiener.prod P1) freeH := ⟨c.mg, c.lawg⟩
  exact (m3.comp m2).comp (measurePreserving_prodAssoc (expLaw d) twoSided P1).symm

/-- The density of the maximum. -/
theorem int_expLaw (hd : 0 < d) {F : ℝ → ℝ≥0∞} (u : ℝ) :
    ∫⁻ M, F M ∂expLaw d = ENNReal.ofReal (d * Real.exp (d * u)) * ∫⁻ M', (Ioi u).indicator (fun M' => ENNReal.ofReal (Real.exp (-(d * M'))) * F (M' - u)) M' := by
  have m1 : Measurable fun m : ℝ => ENNReal.ofReal (d * Real.exp (-(d * m))) := by fun_prop
  unfold expLaw
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ m1 (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_right_eq_self _ u, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun M => ?_
  by_cases h : u < M
  · rw [indicator_of_mem (show M - u ∈ Ioi (0 : ℝ) by show 0 < M - u; linarith), indicator_of_mem (show M ∈ Ioi u from h), Pi.mul_apply, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 4; ring
  · rw [indicator_of_notMem (show M - u ∉ Ioi (0 : ℝ) by show ¬ 0 < M - u; linarith), indicator_of_notMem (show M ∉ Ioi u from h), mul_zero]

/-! ## The formula -/

theorem tag_far (η a : ℝ) (G : HField) : restrictField farW (tagFld η a 1 G 0) = restrictField farW G + regular farW (tagMean η a 1) := by
  have e0 : tagFld η a 1 G 0 = G + regular hWin (tagMean η a 1) := S11T.shift_zero _
  rw [e0, S03S2.rest_add far_le, S03S2.rest_reg far_le (S03S2.loc_cont (cont_tagMean η a 1))]

theorem left_out : (Iio 0 : Set ℝ) ⊆ outR := fun x hx => by
  have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hx : x < 0 := hx
  show 1 ≤ |x - Real.exp 1|
  rw [abs_of_neg (by linarith)]; linarith

/-- What is off the half-disk depends on the rest only. -/
theorem Cpl.same (c : Cpl) (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) : ∀ᵐ p ∂MoT.wiener.prod P1,
    Tg η (tagFld η a 1 (c.g p) 0) ∧ Tg η (tagFld η a 1 (c.Gs p.2) 0) ∧
    (∀ B ⊆ outR, MeasurableSet B → ln η (tagFld η a 1 (c.g p) 0) B = ln η (tagFld η a 1 (c.Gs p.2) 0) B) ∧
    ∀ B ⊆ outC, MeasurableSet B → ar η (tagFld η a 1 (c.g p) 0) B = ar η (tagFld η a 1 (c.Gs p.2) 0) B := by
  have m3 : MeasurePreserving c.g (MoT.wiener.prod P1) freeH := ⟨c.mg, c.lawg⟩
  have m4 : MeasurePreserving c.Gs P1 freeH := ⟨c.mGs, c.lawGs⟩
  filter_upwards [c.far, m3.quasiMeasurePreserving.ae (ae_Tg hη ha),
    (Measure.quasiMeasurePreserving_snd (μ := MoT.wiener) (ν := P1)).ae (m4.quasiMeasurePreserving.ae (ae_Tg hη ha))] with p h1 h2 h3
  have e : restrictField farW (tagFld η a 1 (c.g p) 0) = restrictField farW (tagFld η a 1 (c.Gs p.2) 0) := by rw [tag_far, tag_far, h1]
  obtain ⟨e1, e2⟩ := far_eq hη (h2 0) (h3 0) e
  refine ⟨h2 0, h3 0, fun B hB mB => ?_, fun B hB mB => ?_⟩
  · rw [ln_lt hη, ln_lt hη, Measure.smul_apply, Measure.smul_apply, e1 B hB mB]
  · rw [ar_lt hη (h2 0).area, ar_lt hη (h3 0).area, Measure.smul_apply, Measure.smul_apply, e2 B hB mB]

/-- The length on the left, as a function of the rest. -/
def Cpl.X (c : Cpl) (η a : ℝ) (q : Om) : ℝ≥0∞ := x₀ η a (c.Gs q)

theorem Cpl.mX (c : Cpl) : Measurable (c.X η a) := measurable_x₀.comp c.mGs

/-- The tagged field with the length `l x` on the left, `M'` being the height of the maximum plus a constant. -/
def Cpl.k (c : Cpl) (H : Hlf (dDr η)) (a l x M' : ℝ) (r : TwoSided × Om) : HField :=
  tagFld η a 1 (c.W H (M' - 2 / η * Real.log (l * x), r)) (2 / η * Real.log (l * x / (c.X η a r.2).toReal))

/-- The integral of the formula. -/
def Cpl.BB (c : Cpl) (H : Hlf (dDr η)) (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (a l : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * ∫⁻ M', (Ioi (2 / η * Real.log (l * x))).indicator (fun M' =>
    ENNReal.ofReal (Real.exp (-(dDr η * M'))) * ∫⁻ r, c.X η a r.2 ^ (2 * a / η - 1) * thE χ G η (c.k H a l x M' r) ∂QQ) M'

theorem dDr_pos (hη : η ∈ Ioo (0 : ℝ) 2) : 0 < dDr η := by
  rw [dDr_eq hη.1.ne', sub_pos, div_lt_div_iff₀ two_pos hη.1]; nlinarith [hη.1, hη.2]

theorem Cpl.bb_form (c : Cpl) (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) (H : Hlf (dDr η)) : ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧
    ∀ (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (l : ℝ), Measurable φ → (∀ x, 0 ≤ φ x) → Measurable χ → Measurable G → 0 < l →
      TT φ χ G η a l = K * (ENNReal.ofReal (l ^ (2 * dDr η / η)) * c.BB H φ χ G a l) := by
  obtain ⟨K, hK, hKt, h⟩ := tt_form hη ha
  have hd := dDr_pos hη
  refine ⟨K * ENNReal.ofReal (dDr η), ENNReal.mul_pos hK.ne' (ENNReal.ofReal_pos.2 hd).ne', ENNReal.mul_lt_top hKt ENNReal.ofReal_lt_top,
    fun φ χ G l mφ h0 mχ mG hl0 => ?_⟩
  rw [h φ χ G l mφ h0 mχ mG hl0, mul_assoc]
  congr 1
  have hP := H.prob
  have m3 := c.mpW H
  have hs : ∀ᵐ r ∂(expLaw (dDr η)).prod QQ, x₀ η a (c.W H r) = c.X η a r.2.2 := by
    have m1 : MeasurePreserving (fun r : ℝ × TwoSided => unlin (dDr η) (H.p r)) ((expLaw (dDr η)).prod twoSided) MoT.wiener :=
      ⟨(S24N15A.measurable_unlin _).comp H.mp, H.law⟩
    have m2 := (m1.prod (MeasurePreserving.id P1)).comp (measurePreserving_prodAssoc (expLaw (dDr η)) twoSided P1).symm
    exact m2.quasiMeasurePreserving.ae ((c.same hη ha).mono fun p hp => hp.2.2.1 _ left_out measurableSet_Iio)
  unfold Cpl.BB
  rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have mF : Measurable fun g : HField => x₀ η a g ^ (2 * a / η - 1) * thE χ G η (tagFld η a 1 g (2 / η * Real.log (l * x / (x₀ η a g).toReal))) := by
    have m5 : Measurable fun g : HField => tagFld η a 1 g (2 / η * Real.log (l * x / (x₀ η a g).toReal)) :=
      Measurable.comp (g := fun q : HField × ℝ => tagFld η a 1 q.1 q.2) (S24N12.measurable_tagFld η a 1)
        (measurable_id.prodMk ((Real.measurable_log.comp (measurable_x₀.ennreal_toReal.const_div _)).const_mul _))
    exact (measurable_x₀.pow_const _).mul ((measurable_thE mχ mG).comp m5)
  beta_reduce
  have e1 : ∫⁻ g, x₀ η a g ^ (2 * a / η - 1) * thE χ G η (tagFld η a 1 g (2 / η * Real.log (l * x / (x₀ η a g).toReal))) ∂freeH =
      ∫⁻ M, (∫⁻ r, c.X η a r.2 ^ (2 * a / η - 1) * thE χ G η (tagFld η a 1 (c.W H (M, r)) (2 / η * Real.log (l * x / (c.X η a r.2).toReal))) ∂QQ) ∂expLaw (dDr η) := by
    rw [← m3.map_eq, lintegral_map mF m3.measurable]
    refine (lintegral_prod _ (mF.comp m3.measurable).aemeasurable).trans ?_
    refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod hs).mono fun M hM => lintegral_congr_ae (hM.mono fun r hr => ?_))
    simp only [Function.comp_apply, hr]
  have e2 : Real.exp (dDr η * (2 / η * Real.log (l * x))) = l ^ (2 * dDr η / η) * x ^ (2 * dDr η / η) := by
    rw [← Real.mul_rpow hl0.le hx.le, Real.rpow_def_of_pos (mul_pos hl0 hx)]; congr 1; ring
  have e3 : ENNReal.ofReal (φ x) * ENNReal.ofReal (dDr η * Real.exp (dDr η * (2 / η * Real.log (l * x)))) =
      ENNReal.ofReal (dDr η) * ENNReal.ofReal (l ^ (2 * dDr η / η)) * ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) := by
    rw [← ENNReal.ofReal_mul (h0 x), ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (by positivity), e2]
    congr 1; ring
  rw [e1, int_expLaw hd (2 / η * Real.log (l * x)), ← mul_assoc, e3, mul_assoc]
  rfl

end CriticalFK.P433
