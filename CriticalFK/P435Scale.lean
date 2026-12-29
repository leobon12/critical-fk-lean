import CriticalFK.P435Rhs

/-! P435, second cut, part 23: the right-hand side of `Q7_R` at the scale `l` in scaled variables. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens consBead chainBy chainLen chainLens chainUpTo chainDensity quadrant viewInput viewCut)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable (w₁ w w' : Win) (Ls : List Tst) (Rs : List (ℕ × Tst)) (B : HField → ℝ≥0∞)

/-- The mean over the mark on the right bank, `B` being the test of the moved bead. -/
def Wt (ψ : ℝ → ℝ≥0∞) (h : HField) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 (len 2 .right h).toReal, w₁.fn (ENNReal.ofReal t) * B (moveStart 2 .right t h) * ψ ((len 2 .right h).toReal - t)

/-- **The functional of Q8**, for the weights `κ` of the length `f` on the left and `ψ` of the length on the right. -/
def UU (l : ℝ) (κ ψ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ h, (ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left h).toReal ^ (1 / 2 : ℝ)) * κ ((len 2 .left h).toReal / l))) * Wt w₁ B ψ h ∂D3

/-- The weight which belongs to the length `y` of the chain on the left. -/
def kk (y x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x ^ (-(1 / 2) : ℝ) * om (x + y))

theorem measurable_kk₂ : Measurable fun q : ℝ × ℝ => kk q.1 q.2 :=
  ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const _).mul (om_cont.measurable.comp (measurable_snd.add measurable_fst)))
theorem measurable_kk (y : ℝ) : Measurable (kk y) := measurable_kk₂.comp measurable_prodMk_left

theorem meas_rl (s : Side) : Measurable fun h => (len 2 s h).toReal := (P281.measurable_len 2 s).ennreal_toReal

theorem meas_mv {B : HField → ℝ≥0∞} (hB : Measurable B) : Measurable fun q : HField × ℝ => w₁.fn (ENNReal.ofReal q.2) * B (moveStart 2 .right q.2 q.1) := by
  have h : Measurable fun q : HField × ℝ => B (moveStart 2 .right q.2 q.1) :=
    Measurable.comp (g := B) (f := fun q : HField × ℝ => moveStart 2 .right q.2 q.1) hB (P430.measurable_moveStart .right)
  exact (w₁.cont.measurable.comp measurable_snd.ennreal_ofReal).mul h

theorem quad_meas : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

/-- The densities are homogeneous. -/
theorem dens_scale {l : ℝ} (hl : 0 < l) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p in quadrant, chainDensity 2 1 p * Φ p = ENNReal.ofReal (l ^ (1 / 2 : ℝ)) * ∫⁻ p in quadrant, chainDensity 2 1 p * Φ (l * p.1, l * p.2) := by
  have h := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  obtain ⟨-, -, -, -, -, -, k7, -⟩ := h
  have hr : S41.rate 2 (S41.beadWeight 2) - 2 = -(3 / 2) := by rw [weight3, rate3]; norm_num
  have k := k7 l hl
  rw [hr] at k
  have mn : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  let Ψ : ℝ × ℝ → ℝ≥0∞ := quadrant.indicator fun p => chainDensity 2 1 p * Φ p
  have mΨ : Measurable Ψ := (mn.mul hΦ).indicator quad_meas
  have ms : Measurable fun p : ℝ × ℝ => l • p := measurable_const_smul l
  have e1 : ∫⁻ p, Ψ (l • p) = ENNReal.ofReal ((l ^ 2)⁻¹) * ∫⁻ p, Ψ p := by
    have h1 := Measure.map_addHaar_smul (volume : Measure (ℝ × ℝ)) hl.ne'
    rw [Module.finrank_prod, Module.finrank_self, abs_of_pos (by positivity)] at h1
    rw [← lintegral_map mΨ ms, h1, lintegral_smul_measure]; rfl
  have e2 : ∫⁻ p, Ψ p = ENNReal.ofReal (l ^ 2) * ∫⁻ p, Ψ (l • p) := by
    rw [e1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  have e3 : ∫⁻ p, Ψ (l • p) = ∫⁻ p in quadrant, ENNReal.ofReal (l ^ (-(3 / 2) : ℝ)) * (chainDensity 2 1 p * Φ (l * p.1, l * p.2)) := by
    rw [← lintegral_indicator quad_meas]
    have k' := (ae_restrict_iff' quad_meas).1 k
    refine lintegral_congr_ae (k'.mono fun p hp => ?_)
    by_cases hq : p ∈ quadrant
    · have hq' : l • p ∈ quadrant := ⟨mul_pos hl hq.1, mul_pos hl hq.2⟩
      show quadrant.indicator _ (l • p) = _
      rw [indicator_of_mem hq', indicator_of_mem hq]
      show chainDensity 2 1 (l * p.1, l * p.2) * Φ (l * p.1, l * p.2) = _
      rw [hp hq, mul_assoc]
    · have hq' : l • p ∉ quadrant := fun h => hq ⟨(mul_pos_iff_of_pos_left hl).1 h.1, (mul_pos_iff_of_pos_left hl).1 h.2⟩
      show quadrant.indicator _ (l • p) = _
      rw [indicator_of_notMem hq', indicator_of_notMem hq]
  rw [← lintegral_indicator quad_meas, show (∫⁻ p, quadrant.indicator (fun p => chainDensity 2 1 p * Φ p) p) = ∫⁻ p, Ψ p from rfl, e2, e3,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num

theorem ol_kk {l L y : ℝ} (hl : 0 < l) (hL : 0 < L) : ENNReal.ofReal (l ^ (1 / 2 : ℝ)) * ol l (L + l * y) =
    ENNReal.ofReal l⁻¹ * (ENNReal.ofReal (L ^ (1 / 2 : ℝ)) * kk y (L / l)) := by
  unfold ol kk
  have h1 : (L + l * y) / l = L / l + y := by field_simp
  have h2 := om_nonneg (L / l + y)
  rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : L ^ (1 / 2 : ℝ) * (L / l) ^ (-(1 / 2) : ℝ) = l ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hL.le hl.le, Real.rpow_neg hL.le, Real.rpow_neg hl.le]
    have : L ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    have : l ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
    field_simp
  rw [← h3]; ring

variable {w₁ w w' Ls Rs}

/-- **The right-hand side of `Q7_R`** at the scale `l`. -/
theorem rhs_eq {l : ℝ} (hl : 0 < l) :
    ∫⁻ T in Ioi 0, ∫⁻ h, (∫⁻ t in Ioo 0 (sideLens 2 h).2, (∫⁻ r, (∫⁻ r',
        FF w₁ w w' Ls Rs l (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
          ∂chainBy 2 1 .left ((sideLens 2 h).2 - t + T)) ∂chainBy 2 1 .right T)) ∂D3 =
    ∫⁻ p in quadrant, chainDensity 2 1 p * UU w₁ (Ag w Ls) l (kk p.1) fun m => Hf w' Rs (m + l * p.2) := by
  have s3 : SigmaFinite D3 := by have := P291.sigma_three; rwa [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] at this
  have mH := measurable_Hf w' Rs
  have mn : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  let I : HField → Set ℝ := fun h => Ioo 0 (len 2 .right h).toReal
  let A : HField × ℝ → ℝ≥0∞ := fun q => {q : HField × ℝ | q.2 ∈ I q.1}.indicator (fun q => w₁.fn (ENNReal.ofReal q.2) * Ag w Ls (moveStart 2 .right q.2 q.1)) q
  have mI : MeasurableSet {q : HField × ℝ | q.2 ∈ I q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd ((meas_rl .right).comp measurable_fst))
  have mA : Measurable A := (meas_mv w₁ (measurable_Ag w Ls)).indicator mI
  have hA : ∀ (h : HField) (G : ℝ → ℝ≥0∞), ∫⁻ t in I h, w₁.fn (ENNReal.ofReal t) * Ag w Ls (moveStart 2 .right t h) * G t = ∫⁻ t, A (h, t) * G t := fun h G => by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    show _ = {q : HField × ℝ | q.2 ∈ I q.1}.indicator _ (h, t) * G t
    by_cases ht : t ∈ I h
    · rw [indicator_of_mem ht, indicator_of_mem (show (h, t) ∈ {q : HField × ℝ | q.2 ∈ I q.1} from ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show (h, t) ∉ {q : HField × ℝ | q.2 ∈ I q.1} from ht), zero_mul]
  have hAt : ∀ q, A q ≠ ⊤ := fun q => by
    show {q : HField × ℝ | q.2 ∈ I q.1}.indicator _ q ≠ ⊤
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := w₁.sup)) (pb_ne w Ls.length)) ?_
    exact (indicator_le_self' (fun _ _ => zero_le) q).trans (mul_le_mul' (w₁.le _) (Ag_le _ _ _))
  -- the trunk inside
  let J : ℝ × (HField × ℝ) → ℝ≥0∞ := fun q => A q.2 * (Vl l (len 2 .left q.2.1).toReal q.1 * Hf w' Rs ((len 2 .right q.2.1).toReal - q.2.2 + q.1))
  have mJ : Measurable J := by
    refine (mA.comp measurable_snd).mul (Measurable.mul ?_ (mH.comp ((((meas_rl .right).comp measurable_snd.fst).sub measurable_snd.snd).add measurable_fst)))
    exact Measurable.comp (g := fun p : ℝ × ℝ => Vl l p.1 p.2) (f := fun q : ℝ × (HField × ℝ) => ((len 2 .left q.2.1).toReal, q.1)) (measurable_Vl l)
      (((meas_rl .left).comp measurable_snd.fst).prodMk measurable_fst)
  have e1 : ∀ T ∈ Ioi (0 : ℝ), ∫⁻ h, (∫⁻ t in Ioo 0 (sideLens 2 h).2, (∫⁻ r, (∫⁻ r',
        FF w₁ w w' Ls Rs l (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
          ∂chainBy 2 1 .left ((sideLens 2 h).2 - t + T)) ∂chainBy 2 1 .right T)) ∂D3 = ∫⁻ q, J (T, q) ∂D3.prod volume := fun T hT => by
    have m : Measurable fun q => J (T, q) := mJ.comp measurable_prodMk_left
    rw [lintegral_prod _ m.aemeasurable]
    refine lintegral_congr_ae (ae_mv.mono fun h M => ?_)
    refine Eq.trans ?_ (hA h fun t => Vl l (len 2 .left h).toReal T * Hf w' Rs ((len 2 .right h).toReal - t + T))
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => rhs_in M ht hT l
  rw [setLIntegral_congr_fun measurableSet_Ioi e1, lintegral_lintegral_swap mJ.aemeasurable]
  -- the two lengths of the chain
  let K : (HField × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun q => A q.1 * (chainDensity 2 1 q.2 *
    ((ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left q.1.1).toReal ^ (1 / 2 : ℝ)) * kk q.2.1 ((len 2 .left q.1.1).toReal / l))) *
      Hf w' Rs ((len 2 .right q.1.1).toReal - q.1.2 + l * q.2.2)))
  have mK : Measurable K := by
    refine (mA.comp measurable_fst).mul ((mn.comp measurable_snd).mul (Measurable.mul (measurable_const.mul (Measurable.mul
      (ENNReal.measurable_ofReal.comp (((meas_rl .left).comp measurable_fst.fst).pow_const _)) ?_)) ?_))
    · exact Measurable.comp (g := fun p : ℝ × ℝ => kk p.1 p.2) (f := fun q : (HField × ℝ) × (ℝ × ℝ) => (q.2.1, (len 2 .left q.1.1).toReal / l)) measurable_kk₂
        (measurable_snd.fst.prodMk (((meas_rl .left).comp measurable_fst.fst).div_const _))
    · exact mH.comp ((((meas_rl .right).comp measurable_fst.fst).sub measurable_fst.snd).add (measurable_snd.snd.const_mul _))
  have e2 : ∀ᵐ q ∂D3.prod (volume : Measure ℝ), ∫⁻ T in Ioi 0, J (T, q) = ∫⁻ p in quadrant, K (q, p) := by
    have hG : ∀ᵐ h ∂D3, 0 < (len 2 .left h).toReal := ae_gd.mono fun h G => ENNReal.toReal_pos (G.pos _).ne' (G.fin _).ne
    refine ((Measure.quasiMeasurePreserving_fst (μ := D3) (ν := (volume : Measure ℝ))).ae hG).mono fun q hq => ?_
    obtain ⟨h, t⟩ := q
    have hq : 0 < (len 2 .left h).toReal := hq
    set L := (len 2 .left h).toReal
    set m := (len 2 .right h).toReal - t
    show ∫⁻ T in Ioi 0, A (h, t) * (Vl l L T * Hf w' Rs (m + T)) = ∫⁻ p in quadrant, A (h, t) * (chainDensity 2 1 p *
      ((ENNReal.ofReal l⁻¹ * (ENNReal.ofReal (L ^ (1 / 2 : ℝ)) * kk p.1 (L / l))) * Hf w' Rs (m + l * p.2)))
    rw [lintegral_const_mul' _ _ (hAt _), lintegral_const_mul' _ _ (hAt _), E_eq,
      dens_scale hl (Φ := fun p => ol l (L + p.1) * Hf w' Rs (m + p.2)) (((measurable_ol l).comp (measurable_const.add measurable_fst)).mul
        (mH.comp (measurable_const.add measurable_snd))), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun p => ?_
    simp only []
    rw [← ol_kk hl hq]; ring
  rw [lintegral_congr_ae e2, lintegral_lintegral_swap mK.aemeasurable]
  refine lintegral_congr fun p => ?_
  let c : HField → ℝ≥0∞ := fun h => ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left h).toReal ^ (1 / 2 : ℝ)) * kk p.1 ((len 2 .left h).toReal / l))
  let N : HField × ℝ → ℝ≥0∞ := fun q => A q * (c q.1 * Hf w' Rs ((len 2 .right q.1).toReal - q.2 + l * p.2))
  have mN : Measurable N := by
    refine mA.mul (Measurable.mul (measurable_const.mul (Measurable.mul (ENNReal.measurable_ofReal.comp (((meas_rl .left).comp measurable_fst).pow_const _)) ?_)) ?_)
    · exact (measurable_kk p.1).comp (((meas_rl .left).comp measurable_fst).div_const _)
    · exact mH.comp ((((meas_rl .right).comp measurable_fst).sub measurable_snd).add measurable_const)
  have e3 : ∫⁻ q, K (q, p) ∂D3.prod volume = chainDensity 2 1 p * ∫⁻ q, N q ∂D3.prod volume := by
    rw [← lintegral_const_mul _ mN]
    refine lintegral_congr fun q => ?_
    show A q * (chainDensity 2 1 p * (c q.1 * _)) = chainDensity 2 1 p * (A q * (c q.1 * _))
    ring
  rw [e3, lintegral_prod _ mN.aemeasurable]
  congr 1
  refine lintegral_congr fun h => ?_
  have hc : c h ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  show _ = c h * ∫⁻ t in I h, w₁.fn (ENNReal.ofReal t) * Ag w Ls (moveStart 2 .right t h) * Hf w' Rs ((len 2 .right h).toReal - t + l * p.2)
  rw [hA h fun t => Hf w' Rs ((len 2 .right h).toReal - t + l * p.2), ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun t => ?_
  show A (h, t) * (c h * _) = c h * (A (h, t) * _)
  ring

end CriticalFK.P435
