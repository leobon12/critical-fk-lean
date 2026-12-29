import MoT.S24N5AA
import MoT.Pf.S02_C6
import CriticalFK.P13Wiener
import LBMHigherDim.Brownian.BridgeDensity

/-! P170: Brownian bridges in the plane and the exact cut of a bridge at an intermediate time. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace
namespace CriticalFK.P170

/-- The fraction of time passed. -/
def frac (s t : ℝ≥0) : ℝ := ((min s t : ℝ≥0) : ℝ) / t

theorem continuous_frac (t : ℝ≥0) : Continuous fun s => frac s t :=
  (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _

/-- The path minus its chord on `[0, t]`, constant after `t`. -/
def nz (t : ℝ≥0) (w : PathC) : PathC :=
  ⟨fun s => w (min s t) - w 0 - (frac s t : ℂ) * (w t - w 0), by
    have := continuous_frac t; fun_prop⟩

/-- The bridge of duration `t` from `x` to `y` built from a path. -/
def br (x y : ℂ) (t : ℝ≥0) (w : PathC) : PathC :=
  ⟨fun s => x + (frac s t : ℂ) * (y - x) + (w (min s t) - w 0 - (frac s t : ℂ) * (w t - w 0)), by
    have := continuous_frac t; fun_prop⟩

/-- The path after time `b`. -/
def shiftC (b : ℝ≥0) (w : PathC) : PathC := ⟨fun s => w (b + s), by fun_prop⟩

theorem nz_apply (t : ℝ≥0) (w : PathC) (s : ℝ≥0) :
    nz t w s = w (min s t) - w 0 - (frac s t : ℂ) * (w t - w 0) := rfl
theorem br_apply (x y : ℂ) (t : ℝ≥0) (w : PathC) (s : ℝ≥0) :
    br x y t w s = x + (frac s t : ℂ) * (y - x) + (w (min s t) - w 0 - (frac s t : ℂ) * (w t - w 0)) := rfl
theorem shiftC_apply (b : ℝ≥0) (w : PathC) (s : ℝ≥0) : shiftC b w s = w (b + s) := rfl
theorem stopC_apply (b : ℝ≥0) (w : PathC) (s : ℝ≥0) : stopC b w s = w (min s b) := rfl
theorem incrC_apply (b : ℝ≥0) (w : PathC) (s : ℝ≥0) : incrC b w s = w (b + s) - w b := rfl

theorem measurable_path {α : Type*} [MeasurableSpace α] {f : α → PathC} (h : ∀ s, Measurable fun a => f a s) :
    Measurable f := ContinuousMap.measurable_iff_eval.2 h

theorem measurable_eval2 : Measurable fun p : PathC × ℝ≥0 => p.1 p.2 :=
  (by fun_prop : Continuous fun p : PathC × ℝ≥0 => p.1 p.2).measurable

theorem measurable_frac (s : ℝ≥0) : Measurable fun t : ℝ≥0 => frac s t := by unfold frac; fun_prop

theorem measurable_nz (t : ℝ≥0) : Measurable (nz t) := measurable_path fun s =>
  ((measurable_evalC _).sub (measurable_evalC _)).sub
    (((measurable_evalC _).sub (measurable_evalC _)).const_mul _)

/-- Joint measurability of the bridge in all its data. -/
theorem measurable_br {α : Type*} [MeasurableSpace α] {x y : α → ℂ} {t : α → ℝ≥0} {w : α → PathC}
    (hx : Measurable x) (hy : Measurable y) (ht : Measurable t) (hw : Measurable w) :
    Measurable fun a => br (x a) (y a) (t a) (w a) := measurable_path fun s => by
  have e (r : α → ℝ≥0) (hr : Measurable r) : Measurable fun a => w a (r a) :=
    measurable_eval2.comp (hw.prodMk hr)
  have h1 : Measurable fun a => (frac s (t a) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_frac s).comp ht)
  have h0 := e _ (measurable_const (a := (0 : ℝ≥0)))
  exact (hx.add (h1.mul (hy.sub hx))).add
    (((e _ (measurable_const.min ht)).sub h0).sub (h1.mul ((e _ ht).sub h0)))

theorem frac_self {t : ℝ≥0} (ht : 0 < t) : frac t t = 1 := by
  rw [frac, min_self, div_self (NNReal.coe_ne_zero.2 ht.ne')]
theorem frac_zero (t : ℝ≥0) : frac 0 t = 0 := by simp [frac]
theorem frac_ge {s t : ℝ≥0} (ht : 0 < t) (h : t ≤ s) : frac s t = 1 := by
  rw [frac, min_eq_right h, div_self (NNReal.coe_ne_zero.2 ht.ne')]

theorem br_zero (x y : ℂ) (t : ℝ≥0) (w : PathC) : br x y t w 0 = x := by
  simp [br_apply, frac_zero]
theorem br_end (x y : ℂ) {t s : ℝ≥0} (ht : 0 < t) (h : t ≤ s) (w : PathC) : br x y t w s = y := by
  rw [br_apply, frac_ge ht h, min_eq_right h]; push_cast; ring

/-- The chord free part is independent of the end point. -/
theorem lint_nz {t : ℝ≥0} (ht : 0 < t) {F : PathC × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (nz t w, w t - w 0) ∂wienerC =
      ∫⁻ w, ∫⁻ v, F (nz t w, v) ∂planarGaussian t ∂wienerC := by
  let Q := BouRabeeGwynne.euclideanWienerLaw 2
  have hcm := P13.complexPath_measurable
  let J : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hJ : Measurable J := (by fun_prop : Continuous J).measurable
  have h0 : ∀ᵐ W ∂Q, W 0 = 0 := LBMHigherDim.ae_wiener_eval_zero
  have e1 : (fun W => (nz t (P13.complexPath W), P13.complexPath W t - P13.complexPath W 0)) =ᵐ[Q]
      fun W => (P13.complexPath (LBMHigherDim.bridgeNoise t W), J (W t)) := by
    filter_upwards [h0] with W hW
    have h00 : P13.complexPath W 0 = 0 := by simp [P13.complexPath, hW]
    refine Prod.ext (ContinuousMap.ext fun s => ?_) (by simp only [h00, sub_zero]; rfl)
    simp only [nz_apply, h00, sub_zero]
    simp [P13.complexPath, LBMHigherDim.bridgeNoise, frac]
    ring
  have hind : IndepFun (fun W => P13.complexPath (LBMHigherDim.bridgeNoise t W)) (fun W => J (W t)) Q :=
    (LBMHigherDim.indepFun_bridgeNoise (d := 2) ht).comp hcm hJ
  have m1 : Measurable fun W => P13.complexPath (LBMHigherDim.bridgeNoise t W) :=
    hcm.comp (LBMHigherDim.measurable_bridgeNoise t)
  have m2 : Measurable fun W : P13.WPath => J (W t) :=
    hJ.comp (by fun_prop : Continuous fun W : P13.WPath => W t).measurable
  have m3 : Measurable fun W => nz t (P13.complexPath W) := (measurable_nz t).comp hcm
  have l1 : Q.map (fun W => P13.complexPath (LBMHigherDim.bridgeNoise t W)) =
      Q.map fun W => nz t (P13.complexPath W) :=
    Measure.map_congr (e1.mono fun W h => (congrArg Prod.fst h).symm)
  have l2 : Q.map (fun W => J (W t)) = planarGaussian t := by
    rw [← map_evalC t, ← P13.complexPath_law, Measure.map_map (measurable_evalC t) hcm]; rfl
  have key := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 hind
  rw [l1, l2] at key
  have mL : Measurable fun w : PathC => (nz t w, w t - w 0) :=
    (measurable_nz t).prodMk ((measurable_evalC t).sub (measurable_evalC 0))
  have mR : Measurable fun w => ∫⁻ v, F (nz t w, v) ∂planarGaussian t :=
    hF.lintegral_prod_right'.comp (measurable_nz t)
  rw [← P13.complexPath_law, lintegral_map (f := fun w => F (nz t w, w t - w 0)) (hF.comp mL) hcm,
    lintegral_map mR hcm,
    lintegral_congr_ae (e1.mono fun W h => congrArg F h),
    ← lintegral_map hF (m1.prodMk m2), key, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' m3]

/-- The Gaussian law of the intermediate point. -/
theorem gauss_mid {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) :
    ((planarGaussian b).prod (planarGaussian c)).map
      (fun p : ℂ × ℂ => (((c : ℝ) * p.1 - (b : ℝ) * p.2) / ((b + c : ℝ≥0) : ℝ) : ℂ)) =
      planarGaussian (b * c / (b + c)) := by
  have hm : Measurable fun p : ℂ × ℂ => (((c : ℝ) * p.1 - (b : ℝ) * p.2) / ((b + c : ℝ≥0) : ℝ) : ℂ) := by
    fun_prop
  have hP : IsProbabilityMeasure (((planarGaussian b).prod (planarGaussian c)).map
      fun p : ℂ × ℂ => (((c : ℝ) * p.1 - (b : ℝ) * p.2) / ((b + c : ℝ≥0) : ℝ) : ℂ)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have ht : ((b + c : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (add_pos hb hc).ne'
  let u : ℂ := (((c : ℝ) / ((b + c : ℝ≥0) : ℝ) : ℝ) : ℂ) * s
  let v : ℂ := ((-((b : ℝ) / ((b + c : ℝ≥0) : ℝ)) : ℝ) : ℂ) * s
  have h (p : ℂ × ℂ) : ⟪(((c : ℝ) * p.1 - (b : ℝ) * p.2) / ((b + c : ℝ≥0) : ℝ) : ℂ), s⟫ =
      ⟪p.1, u⟫ + ⟪p.2, v⟫ := by
    have e : (((c : ℝ) * p.1 - (b : ℝ) * p.2) / ((b + c : ℝ≥0) : ℝ) : ℂ) =
        ((c : ℝ) / ((b + c : ℝ≥0) : ℝ) : ℝ) • p.1 + (-((b : ℝ) / ((b + c : ℝ≥0) : ℝ)) : ℝ) • p.2 := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← real_inner_smul_right,
      ← real_inner_smul_right, Complex.real_smul, Complex.real_smul]
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp only [h, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℂ => Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I))
    (fun x : ℂ => Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I)), ← charFun_apply, ← charFun_apply,
    MoT.Pf.S02_C6.charFun_planarGaussian, MoT.Pf.S02_C6.charFun_planarGaussian,
    MoT.Pf.S02_C6.charFun_planarGaussian, ← Complex.exp_add]
  congr 1
  have n1 : ‖u‖ ^ 2 = ((c : ℝ) / ((b + c : ℝ≥0) : ℝ)) ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have n2 : ‖v‖ ^ 2 = ((b : ℝ) / ((b + c : ℝ≥0) : ℝ)) ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
  have ht' : (((b : ℝ) + c : ℝ) : ℂ) ≠ 0 := by
    rw [← NNReal.coe_add]; exact_mod_cast ht
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, n1, n2]
  push_cast at ht' ⊢
  field_simp
  ring

/-- The intermediate point, relative to the root. -/
def mid (b c : ℝ≥0) (p : ℂ × ℂ) : ℂ := ((c : ℝ) * p.1 - (b : ℝ) * p.2) / ((b + c : ℝ≥0) : ℝ)

theorem measurable_mid (b c : ℝ≥0) : Measurable (mid b c) := by unfold mid; fun_prop

/-- The cut of a bridge, first form: the two pieces and their Gaussian end points. -/
theorem cut_first {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) (z : ℂ) {G : PathC × PathC → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ w, G (stopC b (br z z (b + c) w), shiftC b (br z z (b + c) w)) ∂wienerC =
      ∫⁻ w, ∫⁻ v, ∫⁻ w', ∫⁻ v', G (br z (z + mid b c (v, v')) b w, br (z + mid b c (v, v')) z c w')
        ∂planarGaussian c ∂wienerC ∂planarGaussian b ∂wienerC := by
  have htp : 0 < b + c := add_pos hb hc
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ht' : (b : ℂ) + c ≠ 0 := by exact_mod_cast htp.ne'
  have hmid := measurable_mid b c
  let K : (PathC × ℂ) × (PathC × ℂ) → ℝ≥0∞ := fun q =>
    G (⟨fun s => z + (frac s b : ℂ) * mid b c (q.1.2, q.2.2) + q.1.1 s, by
          have := continuous_frac b; fun_prop⟩,
      ⟨fun s => z + mid b c (q.1.2, q.2.2) - (frac s c : ℂ) * mid b c (q.1.2, q.2.2) + q.2.1 s, by
          have := continuous_frac c; fun_prop⟩)
  have hK : Measurable K := by
    have m0 : Measurable fun q : (PathC × ℂ) × (PathC × ℂ) => mid b c (q.1.2, q.2.2) := hmid.comp (by fun_prop)
    refine hG.comp (Measurable.prodMk (measurable_path fun s => ?_) (measurable_path fun s => ?_))
    · exact (measurable_const.add (m0.const_mul _)).add ((measurable_evalC s).comp (by fun_prop))
    · exact ((measurable_const.add m0).sub (m0.const_mul _)).add ((measurable_evalC s).comp (by fun_prop))
  have e1 (w : PathC) : G (stopC b (br z z (b + c) w), shiftC b (br z z (b + c) w)) =
      K ((nz b (stopC b w), stopC b w b - stopC b w 0), (nz c (incrC b w), incrC b w c - incrC b w 0)) := by
    refine congrArg G (Prod.ext (ContinuousMap.ext fun s => ?_) (ContinuousMap.ext fun s => ?_))
    · change br z z (b + c) w (min s b) = z + (frac s b : ℂ) * mid b c (_, _) + nz b (stopC b w) s
      have a1 : min (min s b) (b + c) = min s b := min_eq_left ((min_le_right s b).trans le_self_add)
      simp only [br_apply, nz_apply, stopC_apply, incrC_apply, mid, frac, a1, min_self, min_assoc,
        zero_min, add_zero, sub_self]
      push_cast
      field_simp
      ring
    · change br z z (b + c) w (b + s) = z + mid b c (_, _) - (frac s c : ℂ) * mid b c (_, _) + nz c (incrC b w) s
      have a1 : min (b + s) (b + c) = b + min s c := min_add_add_left b s c
      simp only [br_apply, nz_apply, stopC_apply, incrC_apply, mid, frac, a1, min_self,
        zero_min, add_zero, sub_self]
      push_cast
      field_simp
      ring
  have e2 (w w' : PathC) (v v' : ℂ) : K ((nz b w, v), (nz c w', v')) =
      G (br z (z + mid b c (v, v')) b w, br (z + mid b c (v, v')) z c w') := by
    refine congrArg G (Prod.ext (ContinuousMap.ext fun s => ?_) (ContinuousMap.ext fun s => ?_))
    · change z + (frac s b : ℂ) * mid b c (v, v') + nz b w s = _
      simp only [br_apply, nz_apply]; ring
    · change z + mid b c (v, v') - (frac s c : ℂ) * mid b c (v, v') + nz c w' s = _
      simp only [br_apply, nz_apply]; ring
  let D1 : ℝ≥0 → PathC → PathC × ℂ := fun b w => (nz b w, w b - w 0)
  have hD1 (b : ℝ≥0) : Measurable (D1 b) :=
    (measurable_nz b).prodMk ((measurable_evalC b).sub (measurable_evalC 0))
  have hH : Measurable fun q : PathC × PathC => K (D1 b q.1, D1 c q.2) :=
    hK.comp (((hD1 b).comp measurable_fst).prodMk ((hD1 c).comp measurable_snd))
  have s1 : ∫⁻ w, G (stopC b (br z z (b + c) w), shiftC b (br z z (b + c) w)) ∂wienerC =
      ∫⁻ w, ∫⁻ w', K (D1 b (stopC b w), D1 c w') ∂wienerC ∂wienerC := by
    rw [← lint_stop_incr b hH]; exact lintegral_congr fun w => e1 w
  have hst (w : PathC) : D1 b (stopC b w) = D1 b w :=
    Prod.ext (ContinuousMap.ext fun s => by
      simp only [D1, nz_apply, stopC_apply, min_self, min_assoc, zero_min])
      (by simp only [D1, stopC_apply, min_self, zero_min])
  rw [s1]
  simp only [hst]
  have s2 : ∫⁻ w, ∫⁻ w', K (D1 b w, D1 c w') ∂wienerC ∂wienerC =
      ∫⁻ w, ∫⁻ v, ∫⁻ w', ∫⁻ v', K ((nz b w, v), (nz c w', v')) ∂planarGaussian c ∂wienerC
        ∂planarGaussian b ∂wienerC := by
    have m1 : Measurable fun q : PathC × ℂ => ∫⁻ w', K (q, D1 c w') ∂wienerC :=
      (hK.comp (measurable_fst.prodMk ((hD1 c).comp measurable_snd))).lintegral_prod_right'
    rw [lint_nz hb m1]
    refine lintegral_congr fun w => lintegral_congr fun v => ?_
    exact lint_nz hc (hK.comp (measurable_const.prodMk measurable_id))
  rw [s2]
  simp only [e2]

/-- The exchange of the integrals over the pieces and the end points. -/
theorem cut_swap {ν ν' : Measure ℂ} {M : Measure PathC} [SFinite ν] [SFinite ν'] [SFinite M]
    {H : (PathC × PathC) × ℂ × ℂ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w, ∫⁻ v, ∫⁻ w', ∫⁻ v', H ((w, w'), (v, v')) ∂ν' ∂M ∂ν ∂M =
      ∫⁻ v, ∫⁻ v', ∫⁻ w, ∫⁻ w', H ((w, w'), (v, v')) ∂M ∂M ∂ν' ∂ν := by
  have x1 : ∀ w v, ∫⁻ w', ∫⁻ v', H ((w, w'), (v, v')) ∂ν' ∂M = ∫⁻ v', ∫⁻ w', H ((w, w'), (v, v')) ∂M ∂ν' :=
    fun w v => lintegral_lintegral_swap (f := fun w' v' => H ((w, w'), (v, v')))
      (hH.comp (by fun_prop : Measurable fun q : PathC × ℂ => ((w, q.1), (v, q.2)))).aemeasurable
  simp only [x1]
  have mA : Measurable fun q : (PathC × ℂ) × ℂ => ∫⁻ w', H ((q.1.1, w'), (q.1.2, q.2)) ∂M :=
    Measurable.lintegral_prod_right' (f := fun q : ((PathC × ℂ) × ℂ) × PathC =>
      H ((q.1.1.1, q.2), (q.1.1.2, q.1.2))) (hH.comp (by fun_prop))
  have mB : Measurable fun q : PathC × ℂ => ∫⁻ v', ∫⁻ w', H ((q.1, w'), (q.2, v')) ∂M ∂ν' :=
    Measurable.lintegral_prod_right' (f := fun q : (PathC × ℂ) × ℂ => ∫⁻ w', H ((q.1.1, w'), (q.1.2, q.2)) ∂M) mA
  rw [lintegral_lintegral_swap (f := fun w v => ∫⁻ v', ∫⁻ w', H ((w, w'), (v, v')) ∂M ∂ν') mB.aemeasurable]
  refine lintegral_congr fun v => ?_
  exact lintegral_lintegral_swap (f := fun w v' => ∫⁻ w', H ((w, w'), (v, v')) ∂M)
    (mA.comp (by fun_prop : Measurable fun q : PathC × ℂ => ((q.1, v), q.2))).aemeasurable

/-- **The cut of a bridge.** -/
theorem cut_bridge {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) (z : ℂ) {G : PathC × PathC → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ w, G (stopC b (br z z (b + c) w), shiftC b (br z z (b + c) w)) ∂wienerC =
      ∫⁻ v, (∫⁻ w, ∫⁻ w', G (br z (z + v) b w, br (z + v) z c w') ∂wienerC ∂wienerC)
        ∂planarGaussian (b * c / (b + c)) := by
  have hmid := measurable_mid b c
  let H : (PathC × PathC) × ℂ × ℂ → ℝ≥0∞ := fun q =>
    G (br z (z + mid b c q.2) b q.1.1, br (z + mid b c q.2) z c q.1.2)
  have m0 : Measurable fun q : (PathC × PathC) × ℂ × ℂ => z + mid b c q.2 :=
    measurable_const.add (hmid.comp measurable_snd)
  have hH : Measurable H :=
    hG.comp ((measurable_br measurable_const m0 measurable_const (by fun_prop)).prodMk
      (measurable_br m0 measurable_const measurable_const (by fun_prop)))
  have m1 : Measurable fun q : (ℂ × PathC) × PathC => z + q.1.1 := by fun_prop
  have mG2 : Measurable fun q : (ℂ × PathC) × PathC =>
      G (br z (z + q.1.1) b q.1.2, br (z + q.1.1) z c q.2) :=
    hG.comp ((measurable_br measurable_const m1 measurable_const (by fun_prop)).prodMk
      (measurable_br m1 measurable_const measurable_const (by fun_prop)))
  have mI : Measurable fun v => ∫⁻ w, ∫⁻ w', G (br z (z + v) b w, br (z + v) z c w') ∂wienerC ∂wienerC :=
    Measurable.lintegral_prod_right' (f := fun q : ℂ × PathC =>
      ∫⁻ w', G (br z (z + q.1) b q.2, br (z + q.1) z c w') ∂wienerC) mG2.lintegral_prod_right'
  rw [cut_first hb hc z hG]
  refine (cut_swap (ν := planarGaussian b) (ν' := planarGaussian c) (M := wienerC) hH).trans ?_
  have hg : ((planarGaussian b).prod (planarGaussian c)).map (mid b c) = planarGaussian (b * c / (b + c)) :=
    gauss_mid hb hc
  rw [← hg, lintegral_map mI hmid]
  exact (lintegral_prod _ (mI.comp hmid).aemeasurable).symm

end CriticalFK.P170
