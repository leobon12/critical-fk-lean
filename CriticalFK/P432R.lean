import CriticalFK.P432Two

/-! P432, part 31: **`Q7_R`**. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.S41 (len bank chainLen pointAt moveStart trunkLaw viewLaw chainBy D1 D2 D3 sideLens GoodShape viewInput viewCut consBead)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField} {F : ℝ × Cn × Cn → ℝ≥0∞} {S : HField × Curve → Cn × Cn}

/-- The right side for one `T` and one field, as a Borel function. -/
theorem rhs_swap (hG : Ok3 G) (hF : Measurable F) :
    ∫⁻ T in Ioi 0, ∫⁻ h, (∫⁻ t in Ioo 0 (sideLens 2 h).2, (∫⁻ r, (∫⁻ r', F (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left ((sideLens 2 h).2 - t + T)) ∂chainBy 2 1 .right T)) ∂D3 =
    ∫⁻ h, (∫⁻ T in Ioi 0, ∫⁻ t in Ioo 0 (sideLens 2 h).2, (∫⁻ r, (∫⁻ r', F (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left ((sideLens 2 h).2 - t + T)) ∂chainBy 2 1 .right T)) ∂D3 := by
  let K : ℝ × (HField × ℝ) × Cn → ℝ≥0∞ := fun q => P291.mass .left (fun y => F (q.2.1.2, jn (moveStart 2 .right q.2.1.2 q.2.1.1, q.2.2), y)) q.1
  have mK : Measurable K := by
    have b1 : Measurable fun q : ((HField × ℝ) × Cn) × Cn => jn (moveStart 2 .right q.1.1.2 q.1.1.1, q.1.2) :=
      measurable_jn.comp ((mst measurable_fst.fst.fst measurable_fst.fst.snd).prodMk measurable_fst.snd)
    have m1 : Measurable fun q : ((HField × ℝ) × Cn) × Cn => F (q.1.1.2, jn (moveStart 2 .right q.1.1.2 q.1.1.1, q.1.2), q.2) :=
      hF.comp (measurable_fst.fst.snd.prodMk (b1.prodMk measurable_snd))
    exact measurable_mass₂ (Y := (HField × ℝ) × Cn) .left (H := fun q => F (q.1.1.2, jn (moveStart 2 .right q.1.1.2 q.1.1.1, q.1.2), q.2)) m1
  let W : (ℝ × HField) × ℝ → ℝ≥0∞ := fun q => if 0 < q.2 ∧ q.2 < rl .right q.1.2 then
    P291.mass .right (fun x => K (rl .right q.1.2 - q.2 + q.1.1, (q.1.2, q.2), x)) q.1.1 else 0
  have mW : Measurable W := by
    have c1 : Measurable fun q : ((ℝ × HField) × ℝ) × Cn => K (rl .right q.1.1.2 - q.1.2 + q.1.1.1, (q.1.1.2, q.1.2), q.2) :=
      mK.comp (((((measurable_rl .right).comp measurable_fst.fst.snd).sub measurable_fst.snd).add measurable_fst.fst.fst).prodMk
        ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd))
    have c2 : Measurable fun q : (ℝ × HField) × ℝ => P291.mass .right (fun x => K (rl .right q.1.2 - q.2 + q.1.1, (q.1.2, q.2), x)) q.1.1 :=
      Measurable.comp (g := fun q : ℝ × ((ℝ × HField) × ℝ) => P291.mass .right (fun x => K (rl .right q.2.1.2 - q.2.2 + q.2.1.1, (q.2.1.2, q.2.2), x)) q.1)
        (f := fun q : (ℝ × HField) × ℝ => (q.1.1, q))
        (measurable_mass₂ (Y := (ℝ × HField) × ℝ) .right (H := fun q => K (rl .right q.1.1.2 - q.1.2 + q.1.1.1, (q.1.1.2, q.1.2), q.2)) c1)
        (measurable_fst.fst.prodMk measurable_id)
    exact mite (mand (measurableSet_lt measurable_const measurable_snd) (measurableSet_lt measurable_snd ((measurable_rl .right).comp measurable_fst.snd))) c2
  have e : ∀ T ∈ Ioi (0 : ℝ), ∀ h, ∫⁻ t in Ioo 0 (sideLens 2 h).2, (∫⁻ r, (∫⁻ r', F (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left ((sideLens 2 h).2 - t + T)) ∂chainBy 2 1 .right T) = ∫⁻ t, W ((T, h), t) := fun T hT h => by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases k : 0 < t ∧ t < rl .right h
    · rw [indicator_of_mem (show t ∈ Ioo 0 (sideLens 2 h).2 from k)]
      refine Eq.trans ?_ (ite_eq_left k).symm
      refine lintegral_congr_ae ?_
      filter_upwards [lab_pos .right T, gd_by hG .right hT] with r k1 k2
      show _ = ∫⁻ r', F (t, jn (moveStart 2 .right t h, plainBeads 2 r), plainBeads 2 r') ∂chainBy 2 1 .left (rl .right h - t + T)
      rw [jn_eq _ (k2.1.cod hG.toOk), cons_bead _ k1]; rfl
    · rw [indicator_of_notMem (show t ∉ Ioo 0 (sideLens 2 h).2 from k)]
      exact (ite_eq_right k).symm
  rw [setLIntegral_congr_fun measurableSet_Ioi fun T hT => lintegral_congr fun h => e T hT h]
  rw [lintegral_lintegral_swap (f := fun T h => ∫⁻ t, W ((T, h), t)) (Measurable.lintegral_prod_right' (ν := volume) mW).aemeasurable]
  exact lintegral_congr fun h => (setLIntegral_congr_fun measurableSet_Ioi fun T hT => e T hT h).symm

/-- The sides of the input, as a Borel function. -/
theorem view_ae (hG : Ok3 G) (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) :
    ∀ᵐ q ∂viewInput, S41.Cut.sides 2 (viewCut q) = S (vw q.1, q.2) := by
  have hN : MeasurableSet {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1} :=
    mand (measurableSet_lt measurable_const measurable_snd) (measurableSet_lt measurable_snd ((measurable_rl .left).comp measurable_fst))
  have h1 : ∀ᵐ p ∂(D3.prod volume).restrict {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1}, p.1 ∈ G ∧ 0 < p.2 ∧ p.2 < rl .left p.1 :=
    (ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hG.three)).and (ae_restrict_mem hN)
  have h2 : ∀ᵐ c ∂viewLaw, Good c := P289.Q5_geometry_of.2.1.mono fun c hc => ⟨hc.1.1, hc.1.2.1⟩
  unfold S41.viewInput
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with q k1 k2
  unfold S41.viewCut
  rw [hS _ _ k2, vw_eq (point_neg (hG.fin _ k1.1 .left) k1.2.1 k1.2.2)]

theorem input_int (hG : Ok3 G) (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (mS : Measurable S) (hF : Measurable F) :
    ∫⁻ q, F ((sideLens 2 q.1.1).2, S41.Cut.sides 2 (viewCut q)) ∂viewInput = ∫⁻ h, Ph F S h ∂D3 := by
  rw [lintegral_congr_ae ((view_ae hG hS).mono fun q hq => congrArg (fun x => F ((sideLens 2 q.1.1).2, x)) hq)]
  have a1 : Measurable fun q : (HField × ℝ) × Curve => F (rl .right q.1.1, S (vw q.1, q.2)) :=
    hF.comp (((measurable_rl .right).comp measurable_fst.fst).prodMk (mS.comp ((measurable_vw.comp measurable_fst).prodMk measurable_snd)))
  have hN : MeasurableSet {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1} :=
    mand (measurableSet_lt measurable_const measurable_snd) (measurableSet_lt measurable_snd ((measurable_rl .left).comp measurable_fst))
  unfold S41.viewInput
  refine (lintegral_prod _ a1.aemeasurable).trans ?_
  have a2 : Measurable fun p : HField × ℝ => ∫⁻ Z, F (rl .right p.1, S (vw p, Z)) ∂viewLaw := a1.lintegral_prod_right'
  refine (lintegral_indicator hN _).symm.trans ((lintegral_prod _ (a2.indicator hN).aemeasurable).trans (lintegral_congr fun h => ?_))
  unfold Ph
  rw [← lintegral_indicator measurableSet_Ioo]; rfl

theorem three_ne : D3 ≠ 0 := fun h0 => by
  have w : S41.beadWeight 2 = 3 := by norm_num [S41.beadWeight]
  have h := P280.Q3_density_of S41.beadWeight (Or.inr rfl) 2 P291.near_two
  rw [w] at h
  have h1 := h.1
  rw [show S41.beadLaw 2 3 = 0 from h0, Measure.map_zero] at h1
  have mn : Measurable (S41.beadDensity 2 3) := Measure.measurable_rnDeriv _ _
  have h2 := (withDensity_eq_zero_iff mn.aemeasurable).1 h1.symm
  have h3 : ∀ᵐ p ∂volume.restrict S41.quadrant, False := by
    filter_upwards [h2, h.2.1] with p k1 k2 using k2.1.ne' k1
  have h4 : (volume : Measure (ℝ × ℝ)).restrict S41.quadrant = 0 := by
    rw [← Measure.measure_univ_eq_zero]; exact measure_mono_null (fun p _ => fun h => h) h3
  rw [Measure.restrict_eq_zero] at h4
  have h5 : (volume : Measure (ℝ × ℝ)) S41.quadrant = ⊤ := by
    show ((volume : Measure ℝ).prod volume) (Ioi 0 ×ˢ Ioi 0) = ⊤
    rw [Measure.prod_prod, Real.volume_Ioi, ENNReal.top_mul_top]
  rw [h5] at h4
  exact ENNReal.top_ne_zero h4

theorem root_mul {t : ℝ} (ht : 0 < t) : ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (t ^ (1 / 2 : ℝ)) = 1 := by
  rw [ofReal_rpow_mul ht]; norm_num

/-- The identity with the powers of `t` removed. -/
theorem ident_two (h1 : S41.Q6_law) (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (mS : Measurable S)
    (M : ℝ) (hF : Measurable F) : Ax hG M 1 * ∫⁻ h, Ph F S h ∂D3 =
      ka .right * Ac hG M 1 * ∫⁻ h, ∫⁻ r, ∫⁻ r', Fv hG F h (plainBeads 2 r) (plainBeads 2 r') ∂D1 ∂D1 ∂D3 := by
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))
  have mw : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  have mF₀ : Measurable fun q : ℝ × Cn × Cn => F q * w q.1 := hF.mul (mw.comp measurable_fst)
  have h := ident h1 hG h2 hS mS M mF₀
  have mP := measurable_Ph hF mS
  have e1 : ∫⁻ h, PhG G (fun q : ℝ × Cn × Cn => F q * w q.1) S h * Ax hG M (rl .right h) ∂D3 = Ax hG M 1 * ∫⁻ h, Ph F S h ∂D3 := by
    rw [← lintegral_const_mul _ mP]
    refine lintegral_congr_ae (hG.three.mono fun h hh => ?_)
    have hR : 0 < rl .right h := ENNReal.toReal_pos (P291.len_pos (hG.inv.nice h hh) .right).ne' (hG.fin h hh .right).ne
    have e : Ph (fun q : ℝ × Cn × Cn => F q * w q.1) S h = Ph F S h * w (rl .right h) := by
      unfold Ph
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun b => ?_
      exact lintegral_mul_const' (w (rl .right h)) (fun Z => F (rl .right h, S (vw (h, b), Z))) ENNReal.ofReal_ne_top
    show PhG G _ S h * _ = _
    unfold PhG
    rw [ite_eq_left hh, e, Ax_scale hG M hR, mul_assoc, ← mul_assoc (w _), root_mul hR, one_mul, mul_comm]
  have e2 : ∀ h x y, Fv hG (fun q : ℝ × Cn × Cn => F q * w q.1 * Ac hG M q.1) h x y = Ac hG M 1 * Fv hG F h x y := fun h x y => by
    unfold Fv
    split_ifs with k
    · dsimp only
      rw [Ac_scale hG M k.2.1, mul_assoc, ← mul_assoc (w _), root_mul k.2.1, one_mul, mul_comm]
    · rw [mul_zero]
  have b1 : Measurable fun q : (HField × RawChain HField) × RawChain HField => Fv hG F q.1.1 (plainBeads 2 q.1.2) (plainBeads 2 q.2) :=
    mFv hG hF measurable_fst.fst ((measurable_plainBeads 2).comp measurable_fst.snd) ((measurable_plainBeads 2).comp measurable_snd)
  have b2 : Measurable fun q : HField × RawChain HField => ∫⁻ r', Fv hG F q.1 (plainBeads 2 q.2) (plainBeads 2 r') ∂D1 := b1.lintegral_prod_right'
  have b3 : Measurable fun h : HField => ∫⁻ r, ∫⁻ r', Fv hG F h (plainBeads 2 r) (plainBeads 2 r') ∂D1 ∂D1 := b2.lintegral_prod_right'
  simp only [e2] at h
  rw [e1] at h
  rw [h, mul_assoc, ← lintegral_const_mul _ b3]
  congr 1
  refine lintegral_congr fun h => ?_
  have b4 : Measurable fun r : RawChain HField => ∫⁻ r', Fv hG F h (plainBeads 2 r) (plainBeads 2 r') ∂D1 := b2.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ b4]
  refine lintegral_congr fun r => ?_
  have b5 : Measurable fun r' : RawChain HField => Fv hG F h (plainBeads 2 r) (plainBeads 2 r') :=
    b1.comp (g := fun q : (HField × RawChain HField) × RawChain HField => Fv hG F q.1.1 (plainBeads 2 q.1.2) (plainBeads 2 q.2)) (f := fun r' => ((h, r), r')) (measurable_const.prodMk measurable_id)
  exact lintegral_const_mul _ b5

/-- **`Q7_R`.** -/
theorem Q7_R_of (h1 : CriticalFK.S41.Q6_law) : CriticalFK.S41.Q7_R := by
  obtain ⟨G, hG, h2⟩ := exists_set
  obtain ⟨S, mS, hS⟩ := exists_sd
  obtain ⟨M, M0, x0⟩ := Ax_pos hG
  have x1 := Ax_fin hG M
  have c1 := Ac_fin hG M0
  have key := fun {F : ℝ × Cn × Cn → ℝ≥0∞} (hF : Measurable F) => ident_two h1 hG h2 hS mS M hF
  have c0 : Ac hG M 1 ≠ 0 := fun h0 => by
    have h := key (F := fun _ => 1) measurable_const
    rw [h0, mul_zero, zero_mul, mul_eq_zero, or_iff_right x0.ne', lintegral_eq_zero_iff (measurable_Ph measurable_const mS)] at h
    refine three_ne ?_
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [h, hG.three] with h k1 k2
    have k1 : Ph (fun _ => 1) S h = 0 := k1
    unfold Ph at k1
    simp only [lintegral_one, measure_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at k1
    exact absurd (ENNReal.toReal_pos (P291.len_pos (hG.inv.nice h k2) .left).ne' (hG.fin h k2 .left).ne) (not_lt.2 k1)
  refine ⟨?_, (Ax hG M 1)⁻¹ * (ka .right * Ac hG M 1), ?_, ?_, fun F hF => ?_⟩
  · refine ⟨fun q => S (vw q.1, q.2), mS.comp ((measurable_vw.comp measurable_fst).prodMk measurable_snd), view_ae hG hS⟩
  · exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 x1.ne) (mul_ne_zero (ka_pos _).ne' c0)
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 x0) (ENNReal.mul_lt_top (ka_fin _) c1)
  · refine Eq.trans ?_ (congrArg (fun x => (Ax hG M 1)⁻¹ * (ka .right * Ac hG M 1) * x) ((rhs_swap hG hF).trans (rhs_side hG hF)).symm)
    rw [mul_assoc, ← key hF, ← mul_assoc, ENNReal.inv_mul_cancel x0.ne' x1.ne, one_mul]
    exact input_int hG hS mS hF

end CriticalFK.P432
