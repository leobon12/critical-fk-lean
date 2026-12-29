import CriticalFK.P433Ref

/-! P433, part X: the facts which hold for almost every sample: the field about the tag against the two beads, and the field off the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S24N15A (farW mem_far far_le GoodMax unlin argF)
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l x M' : ℝ}

/-- The good samples. -/
structure Fx (c : Cpl) (H : Hlf (dDr η)) (a l x M' : ℝ) (r : TwoSided × Om) : Prop where
  L0 : 0 < c.L H l x M' r.1
  X0 : c.X η a r.2 ≠ 0 ∧ c.X η a r.2 ≠ ⊤
  tg : Tg η (c.k H a l x M' r)
  tg0 : Tg η (tagFld η a 1 (c.Gs r.2) 0)
  lY : LG η (dil hWin (-c.L H l x M' r.1) (c.Y r.2))
  lY' : LG η (dil hWin (-c.L H l x M' r.1) (c.Y' r.2))
  cts : ∀ d, Continuous (hat 2 d r.1)
  top : hat 2 (dDr η) r.1 (c.L H l x M' r.1) = -(M' - 2 / η * Real.log (l * x))
  z1 : zoomFld η (c.L H l x M' r.1) (c.k H a l x M' r) =
    restrictField (WL (c.L H l x M' r.1)) (bd (dDr η) η (M' + c.xi η a r.2) r.1 (dil hWin (-c.L H l x M' r.1) (c.Y r.2))) +
      regular (WL (c.L H l x M' r.1)) fun z => ep a η ((Real.exp (-c.L H l x M' r.1) : ℂ) * z)
  z2 : ∃ g : ℂ → ℝ, ContinuousOn g (Metric.ball 0 1) ∧ g 0 = 0 ∧
    restrictField halfUnit (c.Y r.2) = restrictField halfUnit (c.Y' r.2) + regular halfUnit g ∧
    zoomFld η (c.L H l x M' r.1) (c.k H a l x M' r) = restrictField (WL (c.L H l x M' r.1)) (c.kB H a l x M' r) +
      regular (WL (c.L H l x M' r.1)) fun z => ep a η ((Real.exp (-c.L H l x M' r.1) : ℂ) * z) + g ((Real.exp (-c.L H l x M' r.1) : ℂ) * z)
  farL : ∀ B ⊆ outR, MeasurableSet B → ln η (c.k H a l x M' r) B =
    ENNReal.ofReal (Real.exp (η / 2 * (2 / η * Real.log (l * x / (c.X η a r.2).toReal)))) * ln η (tagFld η a 1 (c.Gs r.2) 0) B
  farA : ∀ B ⊆ outC, MeasurableSet B → ar η (c.k H a l x M' r) B =
    ENNReal.ofReal (Real.exp (η * (2 / η * Real.log (l * x / (c.X η a r.2).toReal)))) * ar η (tagFld η a 1 (c.Gs r.2) 0) B

theorem ae_expLaw {d : ℝ} (hd : 0 < d) {P : ℝ → Prop} (h : ∀ᵐ M ∂expLaw d, P M) (u : ℝ) : ∀ᵐ M' : ℝ, u < M' → P (M' - u) := by
  have m1 : Measurable fun m : ℝ => ENNReal.ofReal (d * Real.exp (-(d * m))) := by fun_prop
  have h1 := (ae_withDensity_iff m1).1 h
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  have h2 := (measurePreserving_sub_right (volume : Measure ℝ) u).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with M' hM hu
  exact hM (show 0 < M' - u by linarith) (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem ep0 (a η : ℝ) : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (Metric.ball 0 1) := continuousOn_const

theorem Cpl.facts (c : Cpl) (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) (H : Hlf (dDr η)) (hlx : 0 < l * x) :
    ∀ᵐ M' : ℝ, 2 / η * Real.log (l * x) < M' → ∀ᵐ r ∂QQ, Fx c H a l x M' r := by
  have hd := dDr_pos hη
  have hP := H.prob
  have m1 : MeasurePreserving (fun r : ℝ × TwoSided => unlin (dDr η) (H.p r)) ((expLaw (dDr η)).prod twoSided) MoT.wiener :=
    ⟨(S24N15A.measurable_unlin _).comp H.mp, H.law⟩
  have m2 := (m1.prod (MeasurePreserving.id P1)).comp (measurePreserving_prodAssoc (expLaw (dDr η)) twoSided P1).symm
  have hw0 : ∀ᵐ p ∂MoT.wiener.prod P1, (p.1 : MoT.HalfPath) 0 = 0 := Measure.quasiMeasurePreserving_fst.ae S09C.ae_zero_wiener
  have h1 := m2.quasiMeasurePreserving.ae (((c.same hη ha).and (c.near.and hw0)))
  have h2 : ∀ᵐ r ∂(expLaw (dDr η)).prod QQ, GoodMax (dDr η) (H.p (r.1, r.2.1)) r.1 r.2.1 := by
    have h3 := (Measure.quasiMeasurePreserving_fst (μ := (expLaw (dDr η)).prod twoSided) (ν := P1)).ae H.good
    exact (measurePreserving_prodAssoc (expLaw (dDr η)) twoSided P1).symm.quasiMeasurePreserving.ae h3
  have hY : ∀ {Z : Om → HField}, Measurable Z → P1.map Z = latL → ∀ᵐ q ∂P1, LG η (Z q) := fun mZ hZ => ae_of_ae_map mZ.aemeasurable (by rw [hZ]; exact ae_LG hη)
  have h4 : ∀ᵐ r ∂QQ, LG η (c.Y r.2) ∧ LG η (c.Y' r.2) ∧ (∀ d, Continuous (hat 2 d r.1)) ∧
      ∃ g, Ev g ∧ g 0 = 0 ∧ restrictField halfUnit (c.Y r.2) = restrictField halfUnit (c.Y' r.2) + regular halfUnit g := by
    have h5 : ∀ᵐ b ∂twoSided, ∀ d, Continuous (hat 2 d b) := by
      have h6 : ∀ᵐ ω ∂twoSided.prod latL, ∀ d, Continuous (hat 2 d ω.1) := P98.hat_continuous
      exact (Measure.ae_ae_of_ae_prod h6).mono fun b hb => hb.exists.elim fun _ h => h
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hY c.mY c.lawY), Measure.quasiMeasurePreserving_snd.ae (hY c.mY' c.lawY'),
      Measure.quasiMeasurePreserving_fst.ae h5, Measure.quasiMeasurePreserving_snd.ae c.harm] with r a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  filter_upwards [ae_expLaw hd (Measure.ae_ae_of_ae_prod (h1.and h2)) (2 / η * Real.log (l * x))] with M' hM hu
  filter_upwards [hM hu, h4] with r ⟨⟨⟨t1, t2, f1, f2⟩, nr, w0⟩, gm⟩ ⟨y1, y2, ct, g, ge, g0, gY⟩
  set u₀ := 2 / η * Real.log (l * x) with hu₀
  have eL : c.L H l x M' r.1 = maxTime (dDr η) r.1 (M' - u₀) := gm.arg
  have t1 : Tg η (tagFld η a 1 (c.W H (M' - u₀, r)) 0) := t1
  have t2 : Tg η (tagFld η a 1 (c.Gs r.2) 0) := t2
  have f1 : ∀ B ⊆ outR, MeasurableSet B → ln η (tagFld η a 1 (c.W H (M' - u₀, r)) 0) B = ln η (tagFld η a 1 (c.Gs r.2) 0) B := f1
  have f2 : ∀ B ⊆ outC, MeasurableSet B → ar η (tagFld η a 1 (c.W H (M' - u₀, r)) 0) B = ar η (tagFld η a 1 (c.Gs r.2) 0) B := f2
  have hX0 := lf_pos hη t2.fi
  have hXp : 0 < (c.X η a r.2).toReal := ENNReal.toReal_pos hX0.1 hX0.2
  set u := 2 / η * Real.log (l * x / (c.X η a r.2).toReal) with hu'
  have ek : c.k H a l x M' r = shift (tagFld η a 1 (c.W H (M' - u₀, r)) 0) u := tag_fld_shift _ _
  have tk : Tg η (c.k H a l x M' r) := by rw [ek]; exact Tg.shift hη t1 u
  have hw : unlin (dDr η) (H.p (M' - u₀, r.1)) = unlin (dDr η) (H.p (M' - u₀, r.1)) := rfl
  have em : M' - u₀ + (c.D (c.O r.2) + u) + (η - a - dDr η) = M' + c.xi η a r.2 := by
    unfold Cpl.xi; rw [hu', Real.log_div hlx.ne' hXp.ne', hu₀]; ring
  have hk := nr η a u
  have hk' : nearFld η (c.k H a l x M' r) = restrictField halfUnit (c.Y r.2) + regular halfUnit fun z =>
      √2 * unlin (dDr η) (H.p (M' - u₀, r.1)) (-Real.log ‖z‖).toNNReal + (c.D (c.O r.2) + u) + tagMean η a 1 (affChart 1 (Real.exp 1) z) := by
    refine hk.trans (congrArg (fun f => restrictField halfUnit (c.Y r.2) + regular halfUnit f) (funext fun z => ?_))
    show √2 * _ + _ + u + _ = _
    rw [add_assoc (√2 * _)]; rfl
  refine ⟨by rw [eL]; exact gm.pos, hX0, tk, t2, LG.dil hη y1 _, LG.dil hη y2 _, ct, ?_, ?_, ⟨g, ge.cont, g0, gY, ?_⟩, ?_, ?_⟩
  · have h7 := gm.path 0
    have h8 := unl (a := dDr η) (H.p (M' - u₀, r.1)) 0
    have w0' : unlin (dDr η) (H.p (M' - u₀, r.1)) 0 = 0 := w0
    rw [w0', h7] at h8
    rw [eL]
    simp only [NNReal.coe_zero, mul_zero, sub_zero] at h8
    linarith
  · have h9 := zoom_tag hη.1.ne' a hk' gm hw (ep0 a η) (Y₁ := c.Y r.2) (by rw [Lib.N25_2.regular_zero, add_zero])
    rw [← eL, em] at h9
    simpa only [add_zero] using h9
  · have h9 := zoom_tag hη.1.ne' a hk' gm hw ge.cont gY
    rw [← eL, em] at h9
    exact h9
  · intro B hB mB
    rw [ek, ln_shift hη t1.edge, Measure.smul_apply, smul_eq_mul, f1 B hB mB]
  · intro B hB mB
    rw [ek, ar_shift hη t1.area, Measure.smul_apply, smul_eq_mul, f2 B hB mB]

end CriticalFK.P433
