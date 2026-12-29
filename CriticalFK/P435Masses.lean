import CriticalFK.P435Lens
import CriticalFK.P435Fiber

/-! P435, part 5: `C2_masses`. The outer lengths are read from the ordered chains of surfaces; the families on the right have, for almost
every length `T` of the curve, the densities `(a+T)^(-2)` and `n₁(T,·)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435
open S41 P438

theorem measurable_lens : Measurable (sideLens 2) :=
  (P281.measurable_len 2 .left).ennreal_toReal.prodMk (P281.measurable_len 2 .right).ennreal_toReal

theorem measurable_chainLens : Measurable (chainLens 2) :=
  (measurable_chainLen .left).ennreal_toReal.prodMk (measurable_chainLen .right).ennreal_toReal

theorem quad_eq : (volume : Measure (ℝ × ℝ)).restrict quadrant = pos.prod pos := by
  unfold quadrant pos
  rw [Measure.prod_restrict]; rfl

/-! ## Measurability in the length -/

theorem measurable_beadBy (W : ℝ) (s : Side) {G : HField → ℝ≥0∞} (hG : Measurable G) : Measurable fun T => ∫⁻ h, G h ∂beadBy 2 W s T := by
  simp only [lintegral_beadBy W s _ hG]
  have : IsProbabilityMeasure (noise.map (beadShape 2 W)) := P281.shape_prob 2 W
  have m1 : Measurable fun q : ℝ × HField => setLen 2 s q.1 q.2 :=
    S08I.measurable_shiftBy measurable_snd
      (measurable_const.mul (Real.measurable_log.comp (measurable_fst.div ((P281.measurable_len 2 s).comp measurable_snd).ennreal_toReal)))
  have m2 : Measurable fun q : ℝ × HField => len 2 s q.2 ^ rate 2 W * G (setLen 2 s q.1 q.2) :=
    (((P281.measurable_len 2 s).comp measurable_snd).pow_const _).mul (hG.comp m1)
  exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))).mul m2.lintegral_prod_right'

theorem measurable_chainBy (s : Side) {G : RawChain HField → ℝ≥0∞} (hG : Measurable G) : Measurable fun T => ∫⁻ r, G r ∂chainBy 2 1 s T := by
  simp only [P281.lintegral_chainBy 2 1 s _ hG]
  have m1 : Measurable fun q : ℝ × RawChain HField => setChainLen 2 s q.1 (upTo 1 q.2) := by
    simp only [P281.setChain_up]
    refine measurable_pi_iff.2 fun n => ?_
    have h1 : Measurable fun q : (ℝ × HField) × ℝ => P281.cutE q.2 q.1 := by
      unfold P281.cutE
      refine Measurable.ite (measurableSet_le measurable_fst.fst measurable_const) (measurable_some.comp ?_) measurable_const
      exact measurable_fst.fst.prodMk (S08I.measurable_shiftBy measurable_fst.snd measurable_snd)
    have h2 : Measurable fun q : ℝ × RawChain HField => P281.amt 2 q.1 (P281.upLen 2 s q.2) :=
      measurable_const.mul (Real.measurable_log.comp (measurable_fst.div ((P281.measurable_upLen 2 s).comp measurable_snd).ennreal_toReal))
    exact (P281.measurable_elim₂ none h1).comp (((measurable_pi_apply n).comp measurable_snd).prodMk h2)
  have m2 : Measurable fun q : ℝ × RawChain HField => P281.upLen 2 s q.2 ^ (-rate 2 (2 ^ 2 - 1)) * G (setChainLen 2 s q.1 (upTo 1 q.2)) :=
    (((P281.measurable_upLen 2 s).comp measurable_snd).pow_const _).mul (hG.comp m1)
  exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))).mul m2.lintegral_prod_right'

/-! ## The disk -/

/-- `(a+T)^(-2)`. -/
def wt (q : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((q.1 + q.2) ^ (-2 : ℝ))
theorem measurable_wt : Measurable wt := ENNReal.measurable_ofReal.comp ((measurable_fst.add measurable_snd).pow_const _)

theorem disk_fiber (h1 : CriticalFK.S41.Q3_lengths) (h2 : CriticalFK.S41.Q3_density) (h3 : CriticalFK.S41.Q3_disk) :
    ∀ᵐ T ∂pos, (beadBy 2 2 .right T).map (fun h => (len 2 .left h).toReal) = pos.withDensity fun a => wt (a, T) := by
  obtain ⟨-, -, -, -, k5, k6⟩ := h1 (fun _ => 2) (Or.inl rfl) 2 near_two .right
  have d1 := (h2 (fun _ => 2) (Or.inl rfl) 2 near_two).1
  have mL := (P281.measurable_len 2 .left).ennreal_toReal
  have mR := (P281.measurable_len 2 .right).ennreal_toReal
  refine ae_fiber (fun T hT => ?_) (fun A hA => ?_) (fun A hA => ?_) fun A S hA hS => ?_
  · have := (k5 T hT).2.1
    exact Measure.isFiniteMeasure_map _ _
  · have m := measurable_beadBy 2 .right (G := fun h => A.indicator 1 (len 2 .left h).toReal) ((measurable_one.indicator hA).comp mL)
    refine Measurable.aemeasurable (cast ?_ m)
    congr 1; funext T
    rw [← lintegral_map (measurable_one.indicator hA) mL, lintegral_indicator_one hA]
  · simp only [withDensity_apply _ hA]
    exact (measurable_wt.lintegral_prod_left' (μ := pos.restrict A)).aemeasurable
  · have g1 : Measurable fun x : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) x.1 * S.indicator 1 x.2 :=
      ((measurable_one.indicator hA).comp measurable_fst).mul ((measurable_one.indicator hS).comp measurable_snd)
    have e1 : ∫⁻ x, A.indicator (1 : ℝ → ℝ≥0∞) x.1 * S.indicator 1 x.2 ∂D2.map (sideLens 2) =
        ∫⁻ T in S, (beadBy 2 2 .right T).map (fun h => (len 2 .left h).toReal) A ∂pos := by
      have g3 : Measurable fun h => A.indicator (1 : ℝ → ℝ≥0∞) (sideLens 2 h).1 * S.indicator 1 (sideLens 2 h).2 := g1.comp measurable_lens
      rw [lintegral_map g1 measurable_lens, ← lintegral_indicator hS]
      refine (k6 _ g3).trans ?_
      refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
      have h4 : ∀ᵐ h ∂beadBy 2 2 .right T, (len 2 .right h).toReal = T := (k5 T hT).2.2.2.mono fun h hh => by
        rw [hh.1, ENNReal.toReal_ofReal (le_of_lt hT)]
      have h5 : ∫⁻ h, A.indicator (1 : ℝ → ℝ≥0∞) (sideLens 2 h).1 * S.indicator 1 (sideLens 2 h).2 ∂beadBy 2 2 .right T =
          ∫⁻ h, A.indicator (1 : ℝ → ℝ≥0∞) (len 2 .left h).toReal * S.indicator 1 T ∂beadBy 2 2 .right T :=
        lintegral_congr_ae (h4.mono fun h hh => by simp only [sideLens, hh])
      refine h5.trans ?_
      have g4 : Measurable fun h => A.indicator (1 : ℝ → ℝ≥0∞) (len 2 .left h).toReal := (measurable_one.indicator hA).comp mL
      rw [lintegral_mul_const _ g4, ← lintegral_map (measurable_one.indicator hA) mL, lintegral_indicator_one hA]
      by_cases hs : T ∈ S <;> simp [hs]
    rw [← e1]
    change D2.map (sideLens 2) = _ at d1
    rw [d1, withDensity_congr_ae h3.1, quad_eq]
    change ∫⁻ x, _ ∂(pos.prod pos).withDensity wt = _
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_wt g1, ← lintegral_indicator hS,
      lintegral_prod_symm _ (measurable_wt.mul g1).aemeasurable]
    refine lintegral_congr fun T => ?_
    by_cases hs : T ∈ S
    · simp only [Pi.mul_apply, indicator_of_mem hs, Pi.one_apply, mul_one, withDensity_apply _ hA]
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ A <;> simp [ha]
    · simp [indicator_of_notMem hs]

/-! ## The chain -/

theorem chain_fiber (h1 : CriticalFK.S41.Q3_chain) :
    ∀ᵐ T ∂pos, (chainBy 2 1 .left T).map (fun r => (chainLen 2 .right r).toReal) = pos.withDensity fun t => chainDensity 2 1 (T, t) := by
  have hw : chainWeight 2 = 1 := by norm_num [chainWeight]
  have h := h1 2 near_two
  simp only [hw] at h
  obtain ⟨-, -, k3, k4, k5, -⟩ := h
  have mL := (measurable_chainLen .left).ennreal_toReal
  have mR := (measurable_chainLen .right).ennreal_toReal
  have md : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  obtain ⟨FL, mFL, hFL⟩ := exists_lift .left (P438.measurable_len .left)
  obtain ⟨FR, mFR, hFR⟩ := exists_lift .right (P438.measurable_len .right)
  refine ae_fiber (fun T hT => ?_) (fun A hA => ?_) (fun A hA => ?_) fun A S hA hS => ?_
  · have := (k3 .left T hT).1
    exact Measure.isFiniteMeasure_map _ _
  · have m := measurable_chainBy .left (G := fun h => A.indicator 1 (chainLen 2 .right h).toReal) ((measurable_one.indicator hA).comp mR)
    refine Measurable.aemeasurable (cast ?_ m)
    congr 1; funext T
    rw [← lintegral_map (measurable_one.indicator hA) mR, lintegral_indicator_one hA]
  · simp only [withDensity_apply _ hA]
    exact (md.lintegral_prod_right' (ν := pos.restrict A)).aemeasurable
  · have g1 : Measurable fun x : ℝ × ℝ => S.indicator (1 : ℝ → ℝ≥0∞) x.1 * A.indicator 1 x.2 :=
      ((measurable_one.indicator hS).comp measurable_fst).mul ((measurable_one.indicator hA).comp measurable_snd)
    have g2 : Measurable fun x : Chain (Bead 2) => S.indicator (1 : ℝ → ℝ≥0∞) (total FL x).toReal * A.indicator 1 (total FR x).toReal :=
      g1.comp ((measurable_total mFL).ennreal_toReal.prodMk (measurable_total mFR).ennreal_toReal)
    have e1 : ∫⁻ x, S.indicator (1 : ℝ → ℝ≥0∞) x.1 * A.indicator 1 x.2 ∂(chainUpTo 2 1).map (chainLens 2) =
        ∫⁻ T in S, (chainBy 2 1 .left T).map (fun h => (chainLen 2 .right h).toReal) A ∂pos := by
      rw [lintegral_map g1 measurable_chainLens]
      have h6 := k4 .left _ g2
      have h7 : ∫⁻ r, S.indicator (1 : ℝ → ℝ≥0∞) (total FL (plainBeads 2 r)).toReal * A.indicator 1 (total FR (plainBeads 2 r)).toReal ∂chainUpTo 2 1 =
          ∫⁻ r, S.indicator (1 : ℝ → ℝ≥0∞) (chainLens 2 r).1 * A.indicator 1 (chainLens 2 r).2 ∂chainUpTo 2 1 :=
        lintegral_congr_ae (ae_same_upTo.mono fun r hr => by simp only [total_same hFL hr, total_same hFR hr, chainLens])
      rw [← h7, h6, ← lintegral_indicator hS]
      refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
      have h5 : ∫⁻ r, S.indicator (1 : ℝ → ℝ≥0∞) (total FL (plainBeads 2 r)).toReal * A.indicator 1 (total FR (plainBeads 2 r)).toReal ∂chainBy 2 1 .left T =
          ∫⁻ r, S.indicator (1 : ℝ → ℝ≥0∞) T * A.indicator 1 (chainLen 2 .right r).toReal ∂chainBy 2 1 .left T := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_same_chainBy .left T, (k3 .left T hT).2.2] with r hr h8
        simp only [total_same hFL hr, total_same hFR hr, h8.2, ENNReal.toReal_ofReal (le_of_lt hT)]
      refine h5.trans ?_
      have g4 : Measurable fun h => A.indicator (1 : ℝ → ℝ≥0∞) (chainLen 2 .right h).toReal := (measurable_one.indicator hA).comp mR
      rw [lintegral_const_mul _ g4, ← lintegral_map (measurable_one.indicator hA) mR, lintegral_indicator_one hA]
      by_cases hs : T ∈ S <;> simp [hs]
    rw [← e1, k5, quad_eq, lintegral_withDensity_eq_lintegral_mul _ md g1, ← lintegral_indicator hS,
      lintegral_prod _ (md.mul g1).aemeasurable]
    refine lintegral_congr fun T => ?_
    by_cases hs : T ∈ S
    · simp only [Pi.mul_apply, indicator_of_mem hs, Pi.one_apply, one_mul, withDensity_apply _ hA]
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ A <;> simp [ha]
    · simp [indicator_of_notMem hs]

/-! ## The identity -/

/-- **(C2) for the masses.** -/
theorem C2_masses_of (h : CriticalFK.S41.C2) (h1 : CriticalFK.S41.Q3_lengths) (h2 : CriticalFK.S41.Q3_density) (h3 : CriticalFK.S41.Q3_disk)
    (h4 : CriticalFK.S41.Q3_chain) (h5 : CriticalFK.S41.Cut_totals) : CriticalFK.S41.C2_masses := by
  obtain ⟨⟨hm, c, c0, c1, hc⟩, hG⟩ := h false .right
  change AEMeasurable (Cut.sides 2) (D3.prod (lineTouching .right)) at hm
  change ∀ᵐ p ∂D3.prod (lineTouching .right), GoodCut 2 p at hG
  have := prob_line .right
  have md : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  obtain ⟨FL, mFL, hFL⟩ := exists_lift .left (P438.measurable_len .left)
  obtain ⟨FR, mFR, hFR⟩ := exists_lift .right (P438.measurable_len .right)
  set g : ℝ × ℝ → ℝ≥0∞ := fun p => c * ∫⁻ m, wt (p.1, m) * chainDensity 2 1 (m, p.2) ∂pos with hg
  have mI : Measurable fun p : ℝ × ℝ => ∫⁻ m, wt (p.1, m) * chainDensity 2 1 (m, p.2) ∂pos :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => wt (q.1.1, q.2) * chainDensity 2 1 (q.2, q.1.2))
      ((measurable_wt.comp (measurable_fst.fst.prodMk measurable_snd)).mul (md.comp (measurable_snd.prodMk measurable_fst.snd)))
  have mg : Measurable g := mI.const_mul c
  have key : D3.map (sideLens 2) = (volume.restrict quadrant).withDensity g := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have mF : Measurable fun x : Chain (Bead 2) × Chain (Bead 2) => f ((total FL x.1).toReal, (total FR x.2).toReal) :=
      hf.comp (((measurable_total mFL).comp measurable_fst).ennreal_toReal.prodMk ((measurable_total mFR).comp measurable_snd).ennreal_toReal)
    have e1 : ∫⁻ p, f ((total FL (Cut.sides 2 p).1).toReal, (total FR (Cut.sides 2 p).2).toReal) ∂D3.prod (lineTouching .right) =
        ∫⁻ h, f (sideLens 2 h) ∂D3 := by
      have e2 : ∫⁻ p, f ((total FL (Cut.sides 2 p).1).toReal, (total FR (Cut.sides 2 p).2).toReal) ∂D3.prod (lineTouching .right) =
          ∫⁻ p, f (sideLens 2 p.1) ∂D3.prod (lineTouching .right) := by
        refine lintegral_congr_ae (hG.mono fun p hp => ?_)
        have a1 : total FL (Cut.sides 2 p).1 = len 2 .left p.1 := total_outer h5 hp .left hFL
        have a2 : total FR (Cut.sides 2 p).2 = len 2 .right p.1 := total_outer h5 hp .right hFR
        simp only [a1, a2, sideLens]
      rw [e2]
      have m3 : Measurable fun h => f (sideLens 2 h) := hf.comp measurable_lens
      have m6 : Measurable fun p : HField × Curve => f (sideLens 2 p.1) := m3.comp measurable_fst
      rw [lintegral_prod _ m6.aemeasurable]
      exact lintegral_congr fun h => by simp
    rw [lintegral_map hf measurable_lens, ← e1]
    refine (hc _ mF).trans ?_
    have e3 : weldInt (diskBy 2 2 .right) (chainBy 2 1 .left) (fun r r' =>
        f ((total FL (plainBeads 2 r)).toReal, (total FR (plainBeads 2 r')).toReal)) =
        ∫⁻ T, ∫⁻ a, ∫⁻ t, f (a, t) ∂pos.withDensity (fun t => chainDensity 2 1 (T, t)) ∂pos.withDensity (fun a => wt (a, T)) ∂pos := by
      unfold weldInt
      refine lintegral_congr_ae ?_
      filter_upwards [disk_fiber h1 h2 h3, chain_fiber h4] with T d1 d2
      have m4 : Measurable fun a => ∫⁻ t, f (a, t) ∂(chainBy 2 1 .left T).map (fun r => (chainLen 2 .right r).toReal) :=
        hf.lintegral_prod_right'
      have mL := (P281.measurable_len 2 .left).ennreal_toReal
      have mR := (measurable_chainLen .right).ennreal_toReal
      have e4 : ∀ a, ∫⁻ t, f (a, t) ∂(chainBy 2 1 .left T).map (fun r => (chainLen 2 .right r).toReal) =
          ∫⁻ r', f (a, (total FR (plainBeads 2 r')).toReal) ∂chainBy 2 1 .left T := fun a => by
        have m7 : Measurable fun t => f (a, t) := hf.comp measurable_prodMk_left
        rw [lintegral_map m7 mR]
        exact lintegral_congr_ae ((ae_same_chainBy .left T).mono fun r hr => by simp only [total_same hFR hr])
      rw [← d1, ← d2, lintegral_map m4 mL]
      simp only [e4]
      have m5 : Measurable fun r : RawChain HField =>
          ∫⁻ r', f ((total FL (plainBeads 2 r)).toReal, (total FR (plainBeads 2 r')).toReal) ∂chainBy 2 1 .left T := by
        simp only [← e4]
        exact m4.comp ((measurable_total mFL).comp (measurable_plainBeads 2)).ennreal_toReal
      unfold diskBy
      rw [lintegral_map m5 RawChain.measurable_single]
      exact lintegral_congr_ae ((ae_same_beadBy 2 .right T).mono fun x hx => by simp only [total_single hFL hx])
    show c * weldInt (diskBy 2 2 .right) (chainBy 2 1 .left) _ = _
    have m8 : Measurable fun p : ℝ × ℝ => f p * ∫⁻ T, wt (p.1, T) * chainDensity 2 1 (T, p.2) ∂pos := hf.mul mI
    rw [e3, weld_density measurable_wt md hf, lintegral_withDensity_eq_lintegral_mul _ mg hf, quad_eq, ← lintegral_const_mul _ m8]
    exact lintegral_congr fun p => by simp only [Pi.mul_apply, hg]; ring
  refine ⟨c, c0, c1, ?_⟩
  have d3 := (h2 beadWeight (Or.inr rfl) 2 near_two).1
  rw [show beadWeight 2 = 3 by norm_num [beadWeight]] at d3
  exact (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv _ _).aemeasurable mg.aemeasurable).1 (d3.symm.trans key)

end CriticalFK.P435
