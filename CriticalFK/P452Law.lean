import CriticalFK.P452Sep
import CriticalFK.P452Lap

/-! P452, part 5: the free chain. Its chains are good, the law of its two lengths has the density `n₁`, and a factor of the intensity is a factor
of the law of the ordered chain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.POIA
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452
open CriticalFK.S42 (Masses HasExponent freeChain)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

instance den_sfinite (n : ℝ → ℝ → ℝ≥0∞) : SFinite (den n) := by unfold den; infer_instance

/-- Labels and lengths. -/
abbrev inten (n3 : ℝ → ℝ → ℝ≥0∞) : Measure (ℝ × L) := (volume.restrict (Ioi (0 : ℝ))).prod (den n3)
abbrev PP (n3 : ℝ → ℝ → ℝ≥0∞) : Measure S42.LChain := poissonSeq (inten n3)

theorem free_eq (n3 : ℝ → ℝ → ℝ≥0∞) : freeChain n3 = ((volume.restrict (Ioi (0 : ℝ))).prod (PP n3)).map fun p => S41.upTo p.1 p.2 := rfl

theorem lint_free (n3 : ℝ → ℝ → ℝ≥0∞) {F : S42.LChain → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F r ∂freeChain n3 = ∫⁻ u in Ioi 0, ∫⁻ r, F (S41.upTo u r) ∂PP n3 := by
  rw [free_eq, lintegral_map hF measurable_upTo]
  exact lintegral_prod (fun p : ℝ × S42.LChain => F (S41.upTo p.1 p.2)) (hF.comp measurable_upTo).aemeasurable

theorem ae_free (n3 : ℝ → ℝ → ℝ≥0∞) {p : S42.LChain → Prop} (hp : MeasurableSet {r | p r}) (h : ∀ u : ℝ, ∀ᵐ r ∂PP n3, p (S41.upTo u r)) :
    ∀ᵐ r ∂freeChain n3, p r := by
  rw [free_eq, ae_map_iff measurable_upTo.aemeasurable hp]
  exact (Measure.ae_prod_iff_ae_ae (measurable_upTo hp)).2 (ae_of_all _ h)

/-! ## The Laplace functional -/

/-- `αa + βb`. -/
def lin (α β : ℝ) (p : L) : ℝ≥0∞ := ENNReal.ofReal α * ENNReal.ofReal p.1 + ENNReal.ofReal β * ENNReal.ofReal p.2
theorem measurable_lin (α β : ℝ) : Measurable (lin α β) := by unfold lin; fun_prop

theorem lin_top (α β : ℝ) (p : L) : lin α β p ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

theorem one_sub_lin {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {p : L} (hp : p ∈ cq) : 1 - nexp (lin α β p) = ox α β p := by
  unfold lin ox
  rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_add (mul_nonneg hα hp.1) (mul_nonneg hβ hp.2),
    nexp_ofReal (add_nonneg (mul_nonneg hα hp.1) (mul_nonneg hβ hp.2)), ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

/-- The function on points: beads with label at most `u`. -/
def cutLin (α β u : ℝ) (q : ℝ × L) : ℝ≥0∞ := if q.1 ≤ u then lin α β q.2 else 0
theorem measurable_cutLin (α β u : ℝ) : Measurable (cutLin α β u) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) ((measurable_lin α β).comp measurable_snd) measurable_const

theorem point_lin (α β u : ℝ) (r : S42.LChain) : ∫⁻ q, cutLin α β u q ∂pointMeasure r =
    ENNReal.ofReal α * S42.outer (S41.upTo u r) + ENNReal.ofReal β * S42.trunk (S41.upTo u r) := by
  rw [S04J0.lintegral_pointMeasure _ (measurable_cutLin α β u)]
  unfold S42.outer S42.trunk
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [upTo_elim u r (fun x : L => ENNReal.ofReal x.1), upTo_elim u r (fun x : L => ENNReal.ofReal x.2)]
  cases r n with
  | none => simp
  | some q => by_cases h : q.1 ≤ u <;> simp [cutLin, lin, h]

theorem int_cut (M : Masses n1 n3 c) {α β Φ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ∫⁻ p, ox α β p ∂den n3 = ENNReal.ofReal Φ) (u : ℝ) :
    ∫⁻ q, (1 - nexp (cutLin α β u q)) ∂inten n3 = ENNReal.ofReal u * ENNReal.ofReal Φ := by
  have := den3_sf M
  have m1 : Measurable fun q => 1 - nexp (cutLin α β u q) := measurable_const.sub (measurable_nexp.comp (measurable_cutLin α β u))
  rw [lintegral_prod _ m1.aemeasurable]
  have e : ∀ x : ℝ, ∫⁻ p, (1 - nexp (cutLin α β u (x, p))) ∂den n3 = (Iic u).indicator (fun _ => ENNReal.ofReal Φ) x := fun x => by
    by_cases hx : x ≤ u
    · rw [indicator_of_mem (mem_Iic.2 hx), ← h]
      refine lintegral_congr_ae ((den_quad n3).mono fun p hp => ?_)
      simp only [cutLin, hx, ite_true]
      exact one_sub_lin hα hβ (quad_cq hp)
    · rw [indicator_of_notMem (show x ∉ Iic u from hx)]
      simp [cutLin, hx]
  simp only [e]
  rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero, mul_comm]

theorem inten_sf (M : Masses n1 n3 c) : SigmaFinite (inten n3) := by
  have := den3_sf M
  infer_instance

theorem laplace_upTo (M : Masses n1 n3 c) {α β Φ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ∫⁻ p, ox α β p ∂den n3 = ENNReal.ofReal Φ) (u : ℝ) :
    ∫⁻ r, nexp (ENNReal.ofReal α * S42.outer (S41.upTo u r) + ENNReal.ofReal β * S42.trunk (S41.upTo u r)) ∂PP n3 = nexp (ENNReal.ofReal u * ENNReal.ofReal Φ) := by
  have := inten_sf M
  have h1 := POIA.laplace (S04J0.isPoisson_poissonSeq (inten n3)) (measurable_cutLin α β u)
  simp only [point_lin] at h1
  rw [h1, int_cut M hα hβ h u]

/-- Both total lengths are finite. -/
theorem fin_upTo (M : Masses n1 n3 c) (u : ℝ) : ∀ᵐ r ∂PP n3, S42.outer (S41.upTo u r) < ⊤ ∧ S42.trunk (S41.upTo u r) < ⊤ := by
  have := inten_sf M
  obtain ⟨Φ, -, h, -⟩ := expo M zero_le_one zero_le_one (by norm_num)
  have h1 := POIA.ae_lintegral_lt_top (S04J0.isPoisson_poissonSeq (inten n3)) (measurable_cutLin 1 1 u)
    (fun q => by unfold cutLin; split_ifs; exacts [lin_top _ _ _, ENNReal.zero_ne_top])
    (by rw [int_cut M zero_le_one zero_le_one h u]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine h1.mono fun r hr => ?_
  rw [point_lin, ENNReal.ofReal_one, one_mul, one_mul] at hr
  exact ENNReal.add_lt_top.1 hr

theorem good_upTo (M : Masses n1 n3 c) (u : ℝ) : ∀ᵐ r ∂PP n3, Good (S41.upTo u r) := by
  have := inten_sf M
  have := den3_sf M
  have h0 : ∀ t : ℝ, inten n3 ((fun q : ℝ × L => q.2.2) ⁻¹' {t}) = 0 := fun t => by
    have e : ((fun q : ℝ × L => q.2.2) ⁻¹' {t}) = univ ×ˢ (Prod.snd ⁻¹' {t} : Set L) := by ext; simp
    have h1 : den n3 (Prod.snd ⁻¹' {t}) = 0 := by
      refine withDensity_absolutelyContinuous _ _ ?_
      have h2 : (volume : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' {t}) = 0 :=
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).preimage_null (measure_singleton t)
      exact measure_mono_null (fun x hx => hx) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self h2)
    rw [e, Measure.prod_prod, h1, mul_zero]
  have mq : Measurable fun q : ℝ × L => q.2.2 := measurable_snd.snd
  filter_upwards [fin_upTo M u, S04J0.ae_label_injective (inten n3) mq h0,
    S04J0.ae_points (inten n3) (Measure.quasiMeasurePreserving_snd.ae (den_quad n3))] with r h1 h2 h3
  exact ⟨fun n p hp => (h3 n p (upTo_some.1 hp).1).2, h1.2, fun n m p q hp hq e => h2 n m p q (upTo_some.1 hp).1 (upTo_some.1 hq).1 (congrArg Prod.snd e)⟩

theorem free_good (M : Masses n1 n3 c) : ∀ᵐ r ∂freeChain n3, Good r := ae_free n3 measurableSet_good (good_upTo M)
theorem free_fin (M : Masses n1 n3 c) : ∀ᵐ r ∂freeChain n3, S42.outer r < ⊤ ∧ S42.trunk r < ⊤ :=
  ae_free n3 ((measurableSet_lt measurable_outer measurable_const).inter (measurableSet_lt measurable_trunk measurable_const)) (fin_upTo M)

/-! ## The law of the lengths -/

theorem int_exp {Φ : ℝ} (hΦ : 0 < Φ) : ∫⁻ u in Ioi (0 : ℝ), nexp (ENNReal.ofReal u * ENNReal.ofReal Φ) = ENNReal.ofReal Φ⁻¹ := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.2 hΦ) 0
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 hΦ) 0
  rw [show Φ⁻¹ = -Real.exp (-Φ * 0) / -Φ by rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div], ← h,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  try simp only
  rw [← ENNReal.ofReal_mul hu0.le, nexp_ofReal (by positivity)]
  congr 2; ring

theorem laplace_free (M : Masses n1 n3 c) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β) :
    ∫⁻ r, ex α β (S42.lens r) ∂freeChain n3 = ∫⁻ p, ex α β p ∂den n1 := by
  obtain ⟨Φ, h0, h1, h2⟩ := expo M hα hβ h
  have mF : Measurable fun r : S42.LChain => nexp (ENNReal.ofReal α * S42.outer r + ENNReal.ofReal β * S42.trunk r) :=
    measurable_nexp.comp ((measurable_outer.const_mul _).add (measurable_trunk.const_mul _))
  have e : ∫⁻ r, ex α β (S42.lens r) ∂freeChain n3 = ∫⁻ r, nexp (ENNReal.ofReal α * S42.outer r + ENNReal.ofReal β * S42.trunk r) ∂freeChain n3 := by
    refine lintegral_congr_ae ((free_fin M).mono fun r hr => ?_)
    have a1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := α)) hr.1.ne
    have a2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := β)) hr.2.ne
    show ex α β (S42.lens r) = nexp _
    rw [nexp_of_ne_top (ENNReal.add_ne_top.2 ⟨a1, a2⟩), ENNReal.toReal_add a1 a2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα,
      ENNReal.toReal_ofReal hβ]
    rfl
  rw [e, lint_free n3 mF, h2, ← int_exp h0]
  exact lintegral_congr fun u => laplace_upTo M hα hβ h1 u

theorem lens_law (M : Masses n1 n3 c) : (freeChain n3).map S42.lens = den n1 := by
  have mw := measurable_ex 1 1
  have hw : ∀ k l : ℕ, ∫⁻ p, ex k l p ∂((freeChain n3).map S42.lens).withDensity (ex 1 1) = ∫⁻ p, ex k l p ∂(den n1).withDensity (ex 1 1) := fun k l => by
    have mE := measurable_ex k l
    have m2 : Measurable (ex (1 + k) (1 + l)) := measurable_ex _ _
    have a1 : ∀ m : Measure (ℝ × ℝ), ∫⁻ p, ex k l p ∂m.withDensity (ex 1 1) = ∫⁻ p, ex (1 + k) (1 + l) p ∂m := fun m => by
      rw [lintegral_withDensity_eq_lintegral_mul _ mw mE]
      simp only [Pi.mul_apply, ex_mul]
    rw [a1, a1, lintegral_map m2 measurable_lens]
    exact laplace_free M (by positivity) (by positivity) (by positivity)
  have e0 : ∀ p, ex (0 : ℕ) (0 : ℕ) p = 1 := fun p => by simp [ex]
  have f2 : IsFiniteMeasure ((den n1).withDensity (ex 1 1)) := by
    obtain ⟨Φ, -, -, h⟩ := expo M zero_le_one zero_le_one (by norm_num)
    exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h]; exact ENNReal.ofReal_lt_top⟩
  have f1 : IsFiniteMeasure (((freeChain n3).map S42.lens).withDensity (ex 1 1)) := by
    have h := hw 0 0
    simp only [e0, lintegral_one] at h
    exact ⟨h ▸ measure_lt_top _ _⟩
  have mcq : MeasurableSet cq := (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
  have h := lap_ext ((withDensity_absolutelyContinuous _ _).ae_le ((ae_map_iff measurable_lens.aemeasurable mcq).2
    (ae_of_all _ fun r => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩)))
    ((withDensity_absolutelyContinuous _ _).ae_le ((den_quad n1).mono fun p hp => quad_cq hp)) hw
  have back : ∀ m : Measure (ℝ × ℝ), (m.withDensity (ex 1 1)).withDensity (ex 1 1)⁻¹ = m := fun m =>
    withDensity_inv_same mw (ae_of_all _ fun p => (ex_pos 1 1 p).ne') (ae_of_all _ fun p => ex_ne_top 1 1 p)
  rw [← back ((freeChain n3).map S42.lens), h, back]

/-! ## The scale of the labels -/

/-- **A factor of the intensity does not change the ordered chain**, it is a factor of the measure. -/
theorem free_scale (M : Masses n1 n3 c) {n3' : ℝ → ℝ → ℝ≥0∞} {k : ℝ} (hk : 0 < k)
    (h : ∀ᵐ p ∂volume.restrict S41.quadrant, n3' p.1 p.2 = ENNReal.ofReal k * n3 p.1 p.2) {F : S42.LChain → ℝ≥0∞} (hF : Measurable F)
    (hinv : ∀ r s, Chain.mk r = Chain.mk s → F r = F s) :
    ∫⁻ r, F r ∂freeChain n3' = ENNReal.ofReal k⁻¹ * ∫⁻ r, F r ∂freeChain n3 := by
  have sf := den3_sf M
  have e1 : den n3' = ENNReal.ofReal k • den n3 := by
    unfold den
    rw [withDensity_congr_ae h, ← withDensity_smul _ M.meas3]; rfl
  have sf' : SigmaFinite (den n3') := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    filter_upwards [h, n3_fin M] with p h1 h2
    rw [h1]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.ne
  have e2 : (inten n3').map (rel k) = inten n3 := by
    have e : (rel k : ℝ × L → ℝ × L) = Prod.map (fun x => k * x) id := rfl
    unfold inten
    rw [e, ← Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id, S04C2B.map_mul_vol hk, Measure.map_id, e1, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hk).le, inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one, one_smul]
  have h1 : ∀ u : ℝ, ∫⁻ r, F (S41.upTo u r) ∂PP n3' = ∫⁻ r, F (S41.upTo (k * u) r) ∂PP n3 := fun u => by
    have h2 := poisson_image (inten n3') (inten n3) (measurable_rel k) e2 (F := fun r => F (S41.upTo (k * u) r)) (hF.comp (measurable_upTo' (k * u)))
      fun r s hrs => hinv _ _ (mk_same (same_upTo _ hrs))
    exact (lintegral_congr fun r => (hinv _ _ (mk_rel hk u r)).symm).trans h2
  rw [lint_free n3' hF, lint_free n3 hF, lintegral_congr h1]
  have mG : Measurable fun u : ℝ => ∫⁻ r, F (S41.upTo u r) ∂PP n3 := (hF.comp measurable_upTo).lintegral_prod_right'
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← S04C2B.map_mul_vol hk, lintegral_map mG (measurable_const_mul k)]

end CriticalFK.P452
