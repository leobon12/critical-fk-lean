import CriticalFK.P280Law
import CriticalFK.P280Kernel
import CriticalFK.P281Sym
import CriticalFK.P281Len

/-! P280, 9: `Q3_density`. The pair of lengths of a bead has an explicit density: a power times the density of the ratio. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S41

/-- The density of the two lengths; `D` is a density of the logarithm of the ratio. -/
def dens (γ r : ℝ) (D : ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / γ * p.1 ^ (-1 - r)) * (ENNReal.ofReal p.2⁻¹ * D (Real.log (p.2 / p.1)))

theorem measurable_dens (γ r : ℝ) {D : ℝ → ℝ≥0∞} (hD : Measurable D) : Measurable (dens γ r D) :=
  ((measurable_fst.pow_const _).const_mul _).ennreal_ofReal.mul
    (measurable_snd.inv.ennreal_ofReal.mul (hD.comp (Real.measurable_log.comp (measurable_snd.div measurable_fst))))

theorem dens_pos {γ : ℝ} (hγ : 0 < γ) (r : ℝ) {D : ℝ → ℝ≥0∞} (h : ∀ x, 0 < D x ∧ D x < ⊤) {p : ℝ × ℝ} (hp : p ∈ quadrant) :
    0 < dens γ r D p ∧ dens γ r D p < ⊤ := by
  have h1 : 0 < p.1 := hp.1
  have h2 : 0 < p.2 := hp.2
  refine ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (h _).1.ne').ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h _).2)⟩

theorem dens_scale {γ : ℝ} (hγ : 0 < γ) (r : ℝ) (D : ℝ → ℝ≥0∞) {p : ℝ × ℝ} (hp : p ∈ quadrant) {t : ℝ} (ht : 0 < t) :
    dens γ r D (t * p.1, t * p.2) = ENNReal.ofReal (t ^ (-2 - r)) * dens γ r D p := by
  have h1 : 0 < p.1 := hp.1
  have h2 : 0 < p.2 := hp.2
  unfold dens
  try simp only
  rw [mul_div_mul_left _ _ ht.ne', ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.mul_rpow ht.le h1.le, show (-2 - r) = (-1 - r) + -1 by ring, Real.rpow_add ht, Real.rpow_neg_one, mul_inv]
  ring

/-- The quadrant with the product measure. -/
theorem quad_prod : (volume : Measure (ℝ × ℝ)).restrict quadrant = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [Measure.prod_restrict]; rfl

theorem exists_dens {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) : ∃ D : ℝ → ℝ≥0∞, Measurable D ∧ (∀ x, 0 < D x ∧ D x < ⊤) ∧
    (beadLaw γ (W γ)).map (sideLens γ) = (volume.restrict quadrant).withDensity (dens γ (rate γ (W γ)) D) := by
  have hg := near_pos hγ
  have hfine := fine_ae hW hγ
  set r := rate γ (W γ) with hr
  let w : Noise → ℝ≥0∞ := fun ω => len γ .left (beadShape γ (W γ) ω) ^ r
  have mw : AEMeasurable w noise := aem_len_pow γ (W γ) .left r
  have hτ : AEMeasurable (tau γ (W γ)) noise := aem_tau γ (W γ)
  have hτ' : AEMeasurable (tau γ (W γ)) (noise.withDensity w) := hτ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hf0 : IsFiniteMeasure (noise.withDensity w) := isFiniteMeasure_withDensity (len_moment hW hγ .left).ne
  set m := (noise.withDensity w).map (tau γ (W γ)) with hm
  have hf1 : IsFiniteMeasure m := Measure.isFiniteMeasure_map _ _
  obtain ⟨a1, a2⟩ := tau_law hW hγ
  have b1 : m ≪ volume := Measure.AbsolutelyContinuous.mk fun N hN h0 => by
    rw [hm, Measure.map_apply_of_aemeasurable hτ' hN]
    refine withDensity_absolutelyContinuous _ _ ?_
    have := a1 h0
    rwa [Measure.map_apply_of_aemeasurable hτ hN] at this
  have b2 : volume ≪ m := Measure.AbsolutelyContinuous.mk fun N hN h0 => by
    refine a2 ?_
    rw [Measure.map_apply_of_aemeasurable hτ hN]
    rw [hm, Measure.map_apply_of_aemeasurable hτ' hN] at h0
    refine withDensity_absolutelyContinuous' mw (hfine.mono fun ω h => ?_) h0
    exact (ENNReal.rpow_pos (h.pos .left) (h.fin .left).ne).ne'
  set D₀ := m.rnDeriv volume with hD₀
  have mD₀ : Measurable D₀ := Measure.measurable_rnDeriv _ _
  have hS : MeasurableSet {x | 0 < D₀ x ∧ D₀ x < ⊤} := (measurableSet_lt measurable_const mD₀).inter (measurableSet_lt mD₀ measurable_const)
  classical
  let D : ℝ → ℝ≥0∞ := fun x => if 0 < D₀ x ∧ D₀ x < ⊤ then D₀ x else 1
  have mD : Measurable D := Measurable.ite hS mD₀ measurable_const
  have eD : m = volume.withDensity D := by
    rw [← Measure.withDensity_rnDeriv_eq m volume b1]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_pos' b2, Measure.rnDeriv_lt_top m volume] with x h1 h2
    exact (ite_eq_left (⟨h1, h2⟩ : 0 < D₀ x ∧ D₀ x < ⊤)).symm
  refine ⟨D, mD, fun x => ?_, ?_⟩
  · show 0 < (if 0 < D₀ x ∧ D₀ x < ⊤ then D₀ x else 1) ∧ (if 0 < D₀ x ∧ D₀ x < ⊤ then D₀ x else 1) < ⊤
    split_ifs with h
    · exact h
    · exact ⟨one_pos, ENNReal.one_lt_top⟩
  have key : ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G → ∫⁻ h, G (sideLens γ h) ∂beadLaw γ (W γ) =
      ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, dens γ r D (a, b) * G (a, b) := fun G hG => by
    have mGs : Measurable fun h : HField => G (sideLens γ h) := hG.comp (measurable_sideLens γ)
    rw [(Q3_lengths_of W hW γ hγ .left).2.2.2.2.2 _ mGs]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    have ha0 : 0 < a := ha
    have mH : Measurable fun x : ℝ => G (a, a * Real.exp x) := hG.comp (measurable_const.prodMk (Real.measurable_exp.const_mul _))
    try simp only
    rw [lint_beadBy γ (W γ) .left a mGs]
    have e1 : ∫⁻ ω, len γ .left (beadShape γ (W γ) ω) ^ rate γ (W γ) * G (sideLens γ (setLen γ .left a (beadShape γ (W γ) ω))) ∂noise =
        ∫⁻ x, G (a, a * Real.exp x) ∂m := by
      have mK : AEMeasurable (fun ω => G (a, a * Real.exp (tau γ (W γ) ω))) noise := mH.comp_aemeasurable hτ
      rw [hm, lintegral_map' mH.aemeasurable hτ', lintegral_withDensity_eq_lintegral_mul₀ mw mK]
      refine lintegral_congr_ae (hfine.mono fun ω h => ?_)
      have h1 := ENNReal.toReal_pos (h.pos .left).ne' (h.fin .left).ne
      have h2 := ENNReal.toReal_pos (h.pos .right).ne' (h.fin .right).ne
      have e : sideLens γ (setLen γ .left a (beadShape γ (W γ) ω)) = (a, a * Real.exp (tau γ (W γ) ω)) := by
        unfold sideLens
        rw [len_setLen_self hg (h.pos .left) (h.fin .left) ha0, len_setLen hg (h.pos .left) (h.fin .left) ha0, ENNReal.toReal_ofReal ha0.le,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), tau, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
        congr 1; ring
      simp only [Pi.mul_apply, w, e]
      rfl
    rw [e1, eD, lintegral_withDensity_eq_lintegral_mul _ mD mH, height_length two_pos ha0,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
    have hb0 : 0 < b := hb
    simp only [Pi.mul_apply, dens]
    rw [div_self (two_ne_zero' ℝ), one_mul, one_mul, Real.exp_log (div_pos hb0 ha0), mul_div_cancel₀ _ ha0.ne']
    ring
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have md := measurable_dens γ r mD
  rw [lintegral_map hG (measurable_sideLens γ), key G hG, lintegral_withDensity_eq_lintegral_mul _ md hG, quad_prod,
    lintegral_prod _ (md.mul hG).aemeasurable]
  rfl

theorem Q3_density_of : CriticalFK.S41.Q3_density := by
  intro W hW γ hγ
  have hg := near_pos hγ
  obtain ⟨D, mD, hD, h⟩ := exists_dens hW hγ
  set r := rate γ (W γ)
  set n := dens γ r D with hn
  have mn : Measurable n := measurable_dens γ r mD
  have hq : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict quadrant, p ∈ quadrant := ae_restrict_mem measurableSet_quadrant
  have e0 : beadDensity γ (W γ) =ᵐ[volume] quadrant.indicator n := by
    unfold beadDensity
    rw [h, ← withDensity_indicator measurableSet_quadrant]
    exact Measure.rnDeriv_withDensity _ (mn.indicator measurableSet_quadrant)
  have e1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ quadrant → beadDensity γ (W γ) p = n p :=
    e0.mono fun p hp h1 => by rw [hp, indicator_of_mem h1]
  have e2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict quadrant, beadDensity γ (W γ) p = n p := (ae_restrict_iff' measurableSet_quadrant).2 e1
  have c1 : (beadLaw γ (W γ)).map (sideLens γ) = (volume.restrict quadrant).withDensity (beadDensity γ (W γ)) := by
    rw [h]; exact (withDensity_congr_ae e2).symm
  -- symmetry
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.restrict quadrant) (volume.restrict quadrant) := by
    rw [quad_prod]; exact Measure.measurePreserving_swap
  have hswM : ((beadLaw γ (W γ)).map (sideLens γ)).map Prod.swap = (beadLaw γ (W γ)).map (sideLens γ) := by
    have hR := P281.refl_mirror γ
    rw [Measure.map_map measurable_swap (measurable_sideLens γ)]
    conv_rhs => rw [← P281.beadLaw_refl hR (W γ)]
    rw [Measure.map_map (measurable_sideLens γ) hR.meas]
    congr 1
    funext k
    simp only [Function.comp, sideLens, Prod.swap, P281.len_mirror]
    rfl
  have hsym : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict quadrant, n p.swap = n p := by
    rw [h] at hswM
    have h1 : ((volume.restrict quadrant).withDensity n).map Prod.swap = (volume.restrict quadrant).withDensity (n ∘ Prod.swap) := by
      ext A hA
      rw [Measure.map_apply measurable_swap hA, withDensity_apply _ (measurable_swap hA), withDensity_apply _ hA]
      have h2 := hsw.setLIntegral_comp_preimage hA (f := n ∘ Prod.swap) (mn.comp measurable_swap)
      rw [← h2]
      simp [Function.comp]
    rw [h1] at hswM
    exact (withDensity_eq_iff_of_sigmaFinite (mn.comp measurable_swap).aemeasurable mn.aemeasurable).1 hswM
  have c2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict quadrant, 0 < beadDensity γ (W γ) p ∧ beadDensity γ (W γ) p < ⊤ ∧
      beadDensity γ (W γ) p.swap = beadDensity γ (W γ) p := by
    filter_upwards [hq, e2, hsw.quasiMeasurePreserving.ae e2, hsym] with p h1 h2 h3 h4
    have h5 := dens_pos hg r hD h1
    refine ⟨h2 ▸ h5.1, h2 ▸ h5.2, ?_⟩
    rw [h3, h4, h2]
  refine ⟨c1, c2, fun t ht => ?_, ?_⟩
  · have q1 : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => (t * p.1, t * p.2)) volume volume := by
      refine ⟨(measurable_fst.const_mul t).prodMk (measurable_snd.const_mul t), ?_⟩
      have h1 := Measure.map_addHaar_smul (volume : Measure (ℝ × ℝ)) ht.ne'
      change Measure.map (fun p : ℝ × ℝ => (t * p.1, t * p.2)) volume = _ at h1
      rw [h1]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hq, e2, ae_restrict_of_ae (q1.ae e1)] with p h1 h2 h3
    have h4 : (t * p.1, t * p.2) ∈ quadrant := ⟨mul_pos ht h1.1, mul_pos ht h1.2⟩
    rw [h3 h4, h2]
    exact dens_scale hg r D h1 ht
  · have hst : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have H : ∃ K, IsLengthKernel (beadLaw γ (W γ)) (sideLens γ) K :=
      exists_kernel (measurable_sideLens γ) (Measure.measurable_rnDeriv _ _) (c2.mono fun p hp => hp.2.1) c1
    unfold beadAt
    rw [dite_eq_left H]
    exact H.choose_spec

end CriticalFK.P280
