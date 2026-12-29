import CriticalFK.S41Defs
import CriticalFK.P110Star

/-! P281, part H: the two rays of the disk of Section 4 have the lengths `s(1-U)`, `sU` with `U` uniform. The field is re-rooted at two
points sampled from the length (`P110.marked_int`), and the relative length of the arc between the marks is the same in both charts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41 S04 P110

variable {γ s : ℝ}

/-- The relative length of the arc from `-1` to `1`. -/
def splt (γ : ℝ) (H : StripField) : ℝ := lengthTurn (diskState γ H).2.2 (-1) 1

theorem measurable_splt (γ : ℝ) : Measurable (splt γ) := by
  have h : Measurable fun H => ((diskState γ H).2.2 : Measure ℂ) :=
    measurable_subtype_coe.comp ((P101.measurable_diskState γ).snd.snd)
  exact (((Measure.measurable_coe (P91.measurableSet_arc _ _)).comp h).div ((Measure.measurable_coe MeasurableSet.univ).comp h)).ennreal_toReal

/-! ### The rays -/

theorem turn_one : turn (-1) 1 = 1 / 2 := by
  have h : (1 : ℂ) / (-1) = -1 := by norm_num
  unfold turn
  rw [h, Complex.arg_neg_one, ite_eq_left Real.pi_pos.le]
  field_simp

theorem turn_ray {x : ℝ} (hx : x ≠ 0) : turn (-1) (S04.cayley x) < turn (-1) 1 ↔ 0 < x := by
  have hi : (S04.cayley (x : ℂ) / (-1)).im = 2 * x / (x ^ 2 + 1) := by
    have h0 := P91.den_ne x
    have : S04.cayley (x : ℂ) / (-1) = (((1 - x ^ 2) / (x ^ 2 + 1) : ℝ) : ℂ) + ((2 * x / (x ^ 2 + 1) : ℝ) : ℂ) * Complex.I := by
      have h1 : (x : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : (x ^ 2 + 1 : ℝ) ≠ 0)
      unfold S04.cayley
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  have hp : 0 < 2 * Real.pi := by positivity
  rw [turn_one]
  unfold turn
  set w := S04.cayley (x : ℂ) / (-1) with hw
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : w.im < 0 := by rw [hi]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have h2 : w.arg < 0 := Complex.arg_neg_iff.2 h1
    have h3 := Complex.neg_pi_lt_arg w
    rw [ite_eq_right (not_le.2 h2)]
    refine iff_of_false (not_lt.2 ?_) (not_lt.2 h.le)
    have : -(1 / 2) ≤ w.arg / (2 * Real.pi) := by rw [le_div_iff₀ hp]; linarith
    linarith
  · have h1 : 0 < w.im := by rw [hi]; positivity
    have h2 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 h1.le
    have h3 : w.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')
    rw [ite_eq_left h2]
    refine iff_of_true ?_ h
    rw [div_lt_iff₀ hp]; linarith

theorem sideLens_eq (hγ : γ ≤ 2) (hs : 0 < s) {H : StripField} (hH : CircleLength (diskState γ H).2.2 s) :
    sideLens γ (ofStrip γ H) = (s * (1 - splt γ H), s * splt γ H) := by
  obtain ⟨h1, h2⟩ := state_len hs hH
  set m := halfLength γ (ofStrip γ H) with hm
  have h0 : m {0} = 0 := half_zero hγ (ofStrip γ H)
  have ha : ∀ᵐ a ∂m, a ≠ 0 := by rw [ae_iff]; simpa using h0
  have r : m (Side.ray .right) = ENNReal.ofReal (splt γ H * s) := by
    have e1 : ((diskState γ H).2.2 : Measure ℂ) (initialArc (-1) (turn (-1) 1)) = m (Side.ray .right) := by
      rw [h1, Measure.map_apply P91.measurable_bd (P91.measurableSet_arc _ _)]
      refine measure_congr (Filter.eventuallyEqSet_iff.2 (ha.mono fun x hx => ?_))
      show P91.bd x ∈ boundaryCircle ∧ turn (-1) (P91.bd x) < turn (-1) 1 ↔ 0 < 1 * x
      rw [one_mul, P91.bd_ne hx, turn_ray hx]
      exact and_iff_right (P91.cayley_mem x)
    rw [← e1, P91.arc_eq hs hH, ← P91.coord_eq hs hH]; rfl
  have u : m univ = ENNReal.ofReal s := by
    rw [← hH.2.1, h1, Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ]
  have hu0 : 0 ≤ splt γ H := ENNReal.toReal_nonneg
  have r' : (m (Side.ray .right)).toReal = s * splt γ H := by
    rw [r, ENNReal.toReal_ofReal (mul_nonneg hu0 hs.le), mul_comm]
  have hd : m (Side.ray .left) + m (Side.ray .right) = m univ := by
    have hdis : Disjoint (Side.ray .left) (Side.ray .right) := Set.disjoint_left.2 fun x hx hy => by
      have h1 : 0 < -1 * x := hx
      have h2 : 0 < 1 * x := hy
      linarith
    rw [← measure_union hdis (measurableSet_lt measurable_const (measurable_const.mul measurable_id))]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (ha.mono fun x hx => iff_of_true ?_ trivial))
    rcases lt_or_gt_of_ne hx with h | h
    · exact Or.inl (show 0 < -1 * x by linarith)
    · exact Or.inr (show 0 < 1 * x by linarith)
  have l' : (m (Side.ray .left)).toReal = s * (1 - splt γ H) := by
    have := congrArg ENNReal.toReal hd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), u, ENNReal.toReal_ofReal hs.le, r'] at this
    linarith
  exact Prod.ext l' r'

/-! ### The uniform law -/

theorem turn_measurable (hs : 0 < s) {ν : Measure ℂ} (H : CircleLength ν s) {x : ℂ} (hx : x ∈ boundaryCircle) : Measurable (lengthTurn ν x) := by
  have e : lengthTurn ν x = P91.cdf ν s x ∘ turn x := funext fun y => P91.coord_eq hs H x y
  rw [e]; exact (P91.cdf_cont hs H hx).measurable.comp (P91.measurable_turn_right x)

/-- The relative length of the arc between the marks is the same in the chart in which the marks are the ends. -/
theorem splt_aut (hI : S04.U4_3_intrinsic_version) (hγ : S04.Subcritical γ ∨ γ = 2) {H K : StripField} (hH : Good γ s H)
    (hK : Good γ s K) {x b : ℂ} (h : Marks x b) (u : ℝ) (e : unitOf γ K = autField γ (mAut h u) (unitOf γ H)) :
    splt γ K = lengthTurn (diskState γ H).2.2 x b := by
  set g := mAut h u
  have h1 := boundary_aut hI hγ hH hK g e
  have hback : ((diskState γ K).2.2 : Measure ℂ).map (autMap g) = (diskState γ H).2.2 := by
    rw [h1, Measure.map_map (P88.measurable_autMap g) (P88.measurable_autInv g)]
    have h2 : (autMap g ∘ autInv g) =ᵐ[((diskState γ H).2.2 : Measure ℂ)] id := by
      have h3 : ∀ᵐ z ∂((diskState γ H).2.2 : Measure ℂ), z ∈ boundaryCircle := by rw [ae_iff]; exact hH.len.1
      filter_upwards [h3] with z hz
      exact P88.autMap_autInv g (le_of_eq hz)
    rw [Measure.map_congr h2, Measure.map_id]
  have h2 := P104.arc_mass g hK.len.1 (x := -1) (y := 1) (by simp) (by simp) (by norm_num)
  rw [hback, mAut_neg, mAut_one] at h2
  unfold splt lengthTurn
  rw [h2, hK.len.2.1, hH.len.2.1]

theorem split_law (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ H, f (splt γ H) ∂stripLaw γ s = ∫⁻ u in Ioo (0 : ℝ) 1, f u := by
  obtain ⟨T, C, hC⟩ := strip_centre hγ s
  have hprob := strip_prob hγ s
  let W : StripField × (ℂ × ℂ) → StripField := fun q => C (mk γ q.1 q.2.1 q.2.2)
  have mW : Measurable W := hC.meas.comp (measurable_mk γ)
  have hW : (twoMarks γ s).map W = stripLaw γ s := by
    refine Measure.ext fun B hB => ?_
    have m1 : Measurable fun h => B.indicator (1 : StripField → ℝ≥0∞) (C h) := (measurable_one.indicator hB).comp hC.meas
    have h1 := marked_int hL hγ hs m1 fun h u => by simp only [hC.shift]
    rw [Measure.map_apply mW hB, ← lintegral_indicator_one (mW hB), two_int hγ (measurable_one.indicator (mW hB))]
    refine Eq.trans h1 ?_
    rw [← lintegral_indicator_one hB]
    exact lintegral_congr_ae (hC.ae.mono fun h hh => by simp only [hh.2])
  have hT : ∀ᵐ q ∂twoMarks γ s, mk γ q.1 q.2.1 q.2.2 ∈ T := by
    have m1 : Measurable (Tᶜ.indicator (1 : StripField → ℝ≥0∞)) := measurable_one.indicator hC.setMeas.compl
    have h1 := marked_int hL hγ hs m1 fun h u => by
      by_cases h' : h ∈ T
      · rw [ind_zero h', ind_zero ((hC.inv h u).2 h')]
      · rw [ind_one h', ind_one fun k => h' ((hC.inv h u).1 k)]
    have m2 := measurable_mk γ hC.setMeas.compl
    rw [ae_iff]
    show twoMarks γ s ((fun q : StripField × (ℂ × ℂ) => mk γ q.1 q.2.1 q.2.2) ⁻¹' Tᶜ) = 0
    rw [← lintegral_indicator_one m2, two_int hγ (measurable_one.indicator m2)]
    refine Eq.trans h1 ?_
    rw [lintegral_indicator_one hC.setMeas.compl]
    exact ae_iff.1 (hC.ae.mono fun _ h => h.1)
  have hG := ae_good hL hI hγ hs
  have hG2 : ∀ᵐ q ∂twoMarks γ s, Good γ s (W q) := ae_of_ae_map mW.aemeasurable (by rw [hW]; exact hG)
  have key : ∀ᵐ q ∂twoMarks γ s, Good γ s q.1 → splt γ (W q) = lengthTurn (diskState γ q.1).2.2 q.2.1 q.2.2 := by
    filter_upwards [hT, hG2, ae_marks hL hγ hs] with q h1 h3 h4 h2
    obtain ⟨c, hc⟩ := raw_eq (γ := γ) h4 (diskState γ q.1) 0
    have hc' : S05.auxiliaryRawField γ (((diskState γ q.1, q.2.1), 0), q.2.2) = tra γ c (mk γ q.1 q.2.1 q.2.2) := hc
    have e1 : W q = tra γ (S05.fieldGauge (S05.auxiliaryRawField γ (((diskState γ q.1, q.2.1), 0), q.2.2)))
        (S05.auxiliaryRawField γ (((diskState γ q.1, q.2.1), 0), q.2.2)) := by
      rw [hC.centre _ (by rw [hc', hC.inv]; exact h1), hc', hC.shift]
    refine splt_aut hI hγ h2 h3 h4 (S05.fieldGauge (S05.auxiliaryRawField γ (((diskState γ q.1, q.2.1), 0), q.2.2))) ?_
    rw [e1]
    exact field_eq h4 (diskState γ q.1) 0 _
  have mF : Measurable fun q => f (splt γ (W q)) := hf.comp ((measurable_splt γ).comp mW)
  have step : ∫⁻ H, f (splt γ H) ∂stripLaw γ s = ∫⁻ q, f (splt γ (W q)) ∂twoMarks γ s := by
    conv_lhs => rw [← hW]
    exact lintegral_map (hf.comp (measurable_splt γ)) mW
  rw [step, two_int hγ mF]
  have hit : ∀ᵐ H ∂stripLaw γ s, ∀ᵐ z ∂(lenK γ ×ₖ lenK γ) H, Good γ s H →
      splt γ (W (H, z)) = lengthTurn (diskState γ H).2.2 z.1 z.2 := Measure.ae_ae_of_ae_compProd key
  have hall : ∀ᵐ H ∂stripLaw γ s, ∫⁻ x, ∫⁻ b, f (splt γ (W (H, (x, b)))) ∂lengthProbability (diskState γ H).2.2
      ∂lengthProbability (diskState γ H).2.2 = ∫⁻ u in Ioo (0 : ℝ) 1, f u := by
    filter_upwards [hit, hG] with H h1 h2
    have hp := P91.lengthProbability_prob hs h2.len
    rw [Kernel.prod_apply] at h1
    have h3 : ∀ᵐ x ∂lengthProbability ((diskState γ H).2.2 : Measure ℂ), ∀ᵐ b ∂lengthProbability ((diskState γ H).2.2 : Measure ℂ),
        Good γ s H → splt γ (W (H, (x, b))) = lengthTurn (diskState γ H).2.2 x b := Measure.ae_ae_of_ae_prod h1
    have h4 : ∀ᵐ x ∂lengthProbability ((diskState γ H).2.2 : Measure ℂ),
        ∫⁻ b, f (splt γ (W (H, (x, b)))) ∂lengthProbability ((diskState γ H).2.2 : Measure ℂ) = ∫⁻ u in Ioo (0 : ℝ) 1, f u := by
      filter_upwards [h3, P91.lengthProbability_circle h2.len] with x hx hxc
      rw [← P91.map_coord hs h2.len hxc, lintegral_map hf (turn_measurable hs h2.len hxc)]
      exact lintegral_congr_ae (hx.mono fun b hb => by simp only [hb h2])
    rw [lintegral_congr_ae h4, lintegral_const, measure_univ, mul_one]
  rw [lintegral_congr_ae hall, lintegral_const, measure_univ, mul_one]

end CriticalFK.P281
