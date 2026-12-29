import CriticalFK.P99Marks
import MoT.S04L4H

/-! P99: the two field laws with a third mark agree at the critical value; the marking identity for surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6 MoT.For MoT.S33P1
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

variable {s : ℝ}

/-- The normalized critical length, zero when the total is not `s`. -/
def critK (s : ℝ) : Kernel HField ℝ where
  toFun h := if (ENNReal.ofReal s)⁻¹ * halfLength 2 h univ = 1 then (ENNReal.ofReal s)⁻¹ • halfLength 2 h else 0
  measurable' := by
    have h1 : Measurable fun h => (ENNReal.ofReal s)⁻¹ * halfLength 2 h univ :=
      ((Measure.measurable_coe MeasurableSet.univ).comp measurable_halfLength_two).const_mul _
    refine Measurable.ite (h1 (measurableSet_singleton 1)) (Measure.measurable_of_measurable_coe _ fun B hB => ?_) measurable_const
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hB).comp measurable_halfLength_two).const_mul _

theorem critK_on {h : HField} (H : (ENNReal.ofReal s)⁻¹ * halfLength 2 h univ = 1) : critK s h = (ENNReal.ofReal s)⁻¹ • halfLength 2 h :=
  ite_eq_left H

instance : IsFiniteKernel (critK s) := ⟨1, ENNReal.one_lt_top, fun h => by
  by_cases H : (ENNReal.ofReal s)⁻¹ * halfLength 2 h univ = 1
  · rw [critK_on H, Measure.smul_apply, smul_eq_mul, H]
  · have : critK s h = 0 := ite_eq_right H
    rw [this]; simp⟩

theorem critK_good {ω : StripNoise} (H : Good 2 s ω) : critK s (half 2 s ω) = nlen 2 s ω := by
  refine critK_on ?_
  have := H.prob.measure_univ
  rwa [nlen, Measure.smul_apply, smul_eq_mul] at this

/-- The two fields with a third mark. -/
def one (p : HField × ℝ) : HField := mkr 2 p.1 p.2
def moved (p : HField × (ℝ × ℝ × ℝ)) : HField × ℝ := (S24N9B.mv 2 p.1 p.2.2.1 p.2.1, third p.2.2.1 p.2.1 p.2.2.2)
def three : HField × (ℝ × ℝ × ℝ) → HField := one ∘ moved

theorem measurable_one' : Measurable one := measurable_mkr 2

theorem measurable_moved : Measurable moved :=
  ((S24N9B.measurable_mv 2).comp (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst))).prodMk
    (measurable_third.comp measurable_snd)

theorem measurable_three : Measurable three := measurable_one'.comp measurable_moved

theorem cis_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    ∫ ω, cis (X ω) ∂P = ((∫ ω, Real.cos (X ω) ∂P : ℝ) : ℂ) + ((∫ ω, Real.sin (X ω) ∂P : ℝ) : ℂ) * Complex.I := by
  have i1 : Integrable (fun ω => ((Real.cos (X ω) : ℝ) : ℂ)) P :=
    (Integrable.of_bound (Real.measurable_cos.comp hX).aestronglyMeasurable 1 (ae_of_all _ fun ω => Real.abs_cos_le_one _)).ofReal
  have i2 : Integrable (fun ω => ((Real.sin (X ω) : ℝ) : ℂ) * Complex.I) P :=
    (Integrable.of_bound (Real.measurable_sin.comp hX).aestronglyMeasurable 1 (ae_of_all _ fun ω => Real.abs_sin_le_one _)).ofReal.mul_const _
  have e : ∀ u : ℝ, cis u = ((Real.cos u : ℝ) : ℂ) + ((Real.sin u : ℝ) : ℂ) * Complex.I := fun u => by
    rw [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp only [e]
  rw [integral_add i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]

theorem bead_mkr (h : HField) (x : ℝ) : Bead.of 2 (mkr 2 h x) = Bead.of 2 h := by
  rw [← S04L4.bead_chart 2 (Real.log |x|) h]
  unfold mkr
  congr 2
  funext z
  simp [affChart, mulChart]

section Laws
variable (hc : U4_2_local_chaos) (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) (hs : 0 < s)
include hc h2 h3 hs

omit hc in
theorem measurable_half_two : Measurable (half 2 s) :=
  (P91.measurable_ofStrip 2).comp ((L4_4_joint_of h2 h3 s hs).1 2 (Or.inr rfl)).1.fst

omit hc in
/-- The law of the disk on the half-plane. -/
theorem half_prob : IsProbabilityMeasure (stripNoiseLaw.map (half 2 s)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_half_two h2 h3 hs).aemeasurable).2 inferInstance

/-- Good facts under the law of the field. -/
theorem half_good : ∀ᵐ h ∂stripNoiseLaw.map (half 2 s), critK s h = (ENNReal.ofReal s)⁻¹ • halfLength 2 h ∧ critK s h univ = 1 := by
  have h1 : Measurable fun h => (ENNReal.ofReal s)⁻¹ * halfLength 2 h univ :=
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_halfLength_two).const_mul _
  have : ∀ᵐ h ∂stripNoiseLaw.map (half 2 s), (ENNReal.ofReal s)⁻¹ * halfLength 2 h univ = 1 := by
    refine (ae_map_iff (measurable_half_two h2 h3 hs).aemeasurable (h1 (measurableSet_singleton 1))).2 ?_
    filter_upwards [critical_good hc h2 h3 hs] with ω H
    have := H.prob.measure_univ
    rwa [nlen, Measure.smul_apply, smul_eq_mul] at this
  filter_upwards [this] with h H
  refine ⟨critK_on H, ?_⟩
  rw [critK_on H, Measure.smul_apply, smul_eq_mul, H]

/-- The means of a real test under the two laws. -/
theorem mean_test {c : ℝ → ℝ} {M : ℝ} (cc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) (hM : ∀ x, |c x| ≤ M) (φ : HTest) :
    ∫ p, c (one p φ) ∂(stripNoiseLaw.map (half 2 s)) ⊗ₘ critK s =
      ∫ p, c (three p φ) ∂(stripNoiseLaw.map (half 2 s)) ⊗ₘ (critK s ×ₖ (critK s ×ₖ critK s)) := by
  have mh := measurable_half_two h2 h3 hs
  have := half_prob h2 h3 hs
  have ev : Measurable fun H : HField => c (H φ) := cc.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have m1 : Measurable fun p => c (one p φ) := ev.comp measurable_one'
  have m3 : Measurable fun p => c (three p φ) := ev.comp measurable_three
  rw [Measure.integral_compProd (Integrable.of_bound m1.aestronglyMeasurable M (ae_of_all _ fun p => hM _)),
    Measure.integral_compProd (Integrable.of_bound m3.aestronglyMeasurable M (ae_of_all _ fun p => hM _)),
    integral_map mh.aemeasurable (m1.stronglyMeasurable.integral_kernel_prod_right' (κ := critK s)).aestronglyMeasurable,
    integral_map mh.aemeasurable (m3.stronglyMeasurable.integral_kernel_prod_right' (κ := critK s ×ₖ (critK s ×ₖ critK s))).aestronglyMeasurable]
  refine Eq.trans ?_ ((critical_id hc h2 h3 hs cc hc0 hM φ).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [critical_good hc h2 h3 hs] with ω H
    rw [critK_good H]
    refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 (H.atom 0)).mono fun x hx => ?_)
    exact (ite_eq_right hx).symm
  · refine integral_congr_ae ?_
    filter_upwards [critical_good hc h2 h3 hs] with ω H
    have := H.prob
    simp only [Kernel.prod_apply]
    rw [critK_good H]
    refine integral_congr_ae ((distinct H.atom).mono fun q hq => ?_)
    exact ite_eq_right (third_ne hq.2.1)

theorem laws_eq : ((stripNoiseLaw.map (half 2 s)) ⊗ₘ critK s).map one =
    ((stripNoiseLaw.map (half 2 s)) ⊗ₘ (critK s ×ₖ (critK s ×ₖ critK s))).map three := by
  have := half_prob h2 h3 hs
  refine Lib.N37_4Fin.law_ext fun φ => ?_
  have mc : Measurable fun k : HField => cis (k φ) :=
    (by unfold cis; fun_prop : Continuous cis).measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have ev : Measurable fun H : HField => H φ := LQGMetric.measurable_distOn_apply φ
  rw [integral_map measurable_one'.aemeasurable mc.aestronglyMeasurable, integral_map measurable_three.aemeasurable mc.aestronglyMeasurable,
    cis_split (X := fun p => one p φ) (ev.comp measurable_one'), cis_split (X := fun p => three p φ) (ev.comp measurable_three)]
  -- a test plus one, minus the total mass
  have key : ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
      ∫ p, f (one p φ) ∂(stripNoiseLaw.map (half 2 s)) ⊗ₘ critK s =
        ∫ p, f (three p φ) ∂(stripNoiseLaw.map (half 2 s)) ⊗ₘ (critK s ×ₖ (critK s ×ₖ critK s)) := fun f hf hb => by
    have e1 := mean_test hc h2 h3 hs (c := fun x => 1 + f x) (M := 2) (continuous_const.add hf) (fun x => by linarith [(abs_le.1 (hb x)).1])
      (fun x => abs_le.2 ⟨by linarith [(abs_le.1 (hb x)).1], by linarith [(abs_le.1 (hb x)).2]⟩) φ
    have e0 := mean_test hc h2 h3 hs (c := fun _ => 1) (M := 1) continuous_const (fun _ => zero_le_one) (fun _ => by simp) φ
    have i1 : Integrable (fun p => f (one p φ)) ((stripNoiseLaw.map (half 2 s)) ⊗ₘ critK s) :=
      Integrable.of_bound (hf.measurable.comp (ev.comp measurable_one')).aestronglyMeasurable 1 (ae_of_all _ fun p => hb _)
    have i3 : Integrable (fun p => f (three p φ)) ((stripNoiseLaw.map (half 2 s)) ⊗ₘ (critK s ×ₖ (critK s ×ₖ critK s))) :=
      Integrable.of_bound (hf.measurable.comp (ev.comp measurable_three)).aestronglyMeasurable 1 (ae_of_all _ fun p => hb _)
    rw [integral_add (integrable_const _) i1, integral_add (integrable_const _) i3, e0] at e1
    exact add_left_cancel e1
  exact congrArg₂ (fun a b : ℝ => (a : ℂ) + (b : ℂ) * Complex.I) (key _ Real.continuous_cos Real.abs_cos_le_one)
    (key _ Real.continuous_sin Real.abs_sin_le_one)

/-- The two ends of the critical disk are samples from the length, for functions of the surface. -/
theorem bead_id {F : Bead 2 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (Bead.of 2 h) ∂stripNoiseLaw.map (half 2 s) =
      ∫⁻ h, ∫⁻ b, ∫⁻ a, F (Bead.of 2 (S24N9B.mv 2 h a b)) ∂critK s h ∂critK s h ∂stripNoiseLaw.map (half 2 s) := by
  have := half_prob h2 h3 hs
  have mF : Measurable fun h : HField => F (Bead.of 2 h) := hF.comp (Bead.measurable_of 2)
  have e := congrArg (fun μ : Measure HField => ∫⁻ h, F (Bead.of 2 h) ∂μ) (laws_eq hc h2 h3 hs)
  rw [lintegral_map mF measurable_one', lintegral_map mF measurable_three, Measure.lintegral_compProd (f := fun p => F (Bead.of 2 (one p))) (mF.comp measurable_one'),
    Measure.lintegral_compProd (f := fun p => F (Bead.of 2 (three p))) (mF.comp measurable_three)] at e
  simp only [three, Function.comp_apply, moved, one, bead_mkr] at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine lintegral_congr_ae ((half_good hc h2 h3 hs).mono fun h H => ?_)
    simp [H.2]
  · refine lintegral_congr_ae ((half_good hc h2 h3 hs).mono fun h H => ?_)
    have m2 : Measurable fun q : ℝ × ℝ × ℝ => F (Bead.of 2 (S24N9B.mv 2 h q.2.1 q.1)) :=
      mF.comp ((S24N9B.measurable_mv 2).comp (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_fst)))
    simp only [Kernel.prod_apply]
    rw [lintegral_prod _ m2.aemeasurable]
    refine lintegral_congr fun b => ?_
    have mb : Measurable fun y : ℝ × ℝ => F (Bead.of 2 (S24N9B.mv 2 h y.1 b)) :=
      mF.comp ((S24N9B.measurable_mv 2).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_const)))
    refine (lintegral_prod _ mb.aemeasurable).trans ?_
    refine lintegral_congr fun a => ?_
    simp [H.2]

/-- **The marking identity at the critical value.** -/
theorem marking : MarkingIdentity 2 s := by
  intro F G hF hG hfin hinv
  have h0 : (ENNReal.ofReal s)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hs).ne'
  have hL : diskHalfLaw 2 s = stripNoiseLaw.map (half 2 s) := by rw [diskHalfLaw, shapeLaw, ite_eq_left rfl]; rfl
  rw [hL]
  refine (bead_id hc h2 h3 hs (F := fun b => G b * F b) (hG.mul hF)).trans ?_
  refine lintegral_congr_ae ((half_good hc h2 h3 hs).mono fun h H => ?_)
  have hi : ∀ a b, G (Bead.of 2 (S24N9B.mv 2 h a b)) = G (Bead.of 2 h) := fun a b => hinv h a b
  simp only [hi]
  rw [H.1]
  simp only [lintegral_const_mul' _ _ (hfin _), lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ h0]
  rw [sq]
  simp only [mul_assoc]
  rfl

end Laws

end CriticalFK.P99
