import CriticalFK.P603Ins

/-! P603: the disk seen from the mark (`E1_below`): the two points on the circle are chosen by the length, so they may be forgotten. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.S04

attribute [local irreducible] chg

variable {γ : ℝ}

/-- An addition which vanishes on the circle does not change the length, for every field. -/
theorem ML_add_zero (γ : ℝ) (h : PField) {u : ℂ → ℝ} (hu : ContinuousOn u (Sc Jc)) (h0 : ∀ x ∈ Jc, u (E x) = 0) :
    ML γ (h + regular pWin u) = ML γ h := by
  have key : ∀ (k : PField) (v : ℂ → ℝ), ContinuousOn v (Sc Jc) → (∀ x ∈ Jc, v (E x) = 0) → GoodL γ k → ML γ (k + regular pWin v) = ML γ k := fun k v hv hv0 H => by
    rw [(good_add H hv).2]
    have hJ : ∀ᵐ x ∂ML γ k, x ∈ Jc := ae_iff.2 (ML_props γ k).1
    refine (withDensity_congr_ae (g := 1) (hJ.mono fun x hx => ?_)).trans withDensity_one
    show ex (γ / 2 * v (E x)) = 1
    rw [hv0 x hx, mul_zero, ex_zero]
  by_cases H : GoodL γ h
  · exact key h u hu h0 H
  · have H' : ¬GoodL γ (h + regular pWin u) := fun h1 => H (by
      have h2 := (good_add h1 (u := fun z => -u z) hu.neg).1
      have cu : ContinuousOn u (points pWin) := hu.mono subset_union_left
      have e : h + regular pWin u + regular pWin (fun z => -u z) = h := by
        have cn : ContinuousOn (fun z => -u z) (points pWin) := cu.neg
        have ca : ContinuousOn (fun z => u z + -u z) (points pWin) := cu.add cn
        have h3 : regular pWin (fun z => u z + -u z) = 0 := by
          refine S03S2.fext fun φ => ?_
          rw [S03S2.reg_apply (S03S2.loc_cont ca)]; simp
        have h4 := S03S2.reg_add (S03S2.loc_cont cu) (S03S2.loc_cont cn)
        rw [add_assoc, ← h4, h3, add_zero]
      rwa [e] at h2)
    rw [ML_zero H, ML_zero H']

theorem Pr_add_zero (hγ : γ ≠ 2) (h : PField) {u : ℂ → ℝ} (hu : ContinuousOn u (Sc Jc)) (h0 : ∀ x ∈ Jc, u (E x) = 0) :
    Pr γ (h + regular pWin u) = Pr γ h := by
  unfold Pr; rw [perim_ML hγ, perim_ML hγ, ML_add_zero γ h hu h0]

/-- The insertion at the mark. -/
def lg (γ : ℝ) (u : ℂ) : ℝ := -γ * Real.log ‖u‖

theorem cont_lg (γ : ℝ) : ContinuousOn (lg γ) (Sc Jc) :=
  continuousOn_const.mul (continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (Sc_nz hz))
theorem lg_E (γ x : ℝ) : lg γ (E x) = 0 := by unfold lg; rw [norm_Er, Real.log_one, mul_zero]

theorem radF_E {b : MoT.HalfPath} (hb : b 0 = 0) (x : ℝ) : radF b (E x) = 0 := by
  unfold radF; rw [norm_Er, Real.log_one, neg_zero, Real.toNNReal_zero, hb]
theorem cont_radF' (b : MoT.HalfPath) : ContinuousOn (radF b) (Sc Jc) := by
  unfold radF
  exact b.continuous.comp_continuousOn (continuous_real_toNNReal.comp_continuousOn
    (continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (Sc_nz hz)).neg)

theorem ae_wiener_zero : ∀ᵐ b ∂MoT.wiener, b 0 = 0 := MoT.S09C.ae_zero_wiener

/-- The perimeter is a function of the lateral part. -/
theorem Pr_glue (hγ : γ ≠ 2) : ∀ᵐ p ∂MoT.wiener.prod halfLat, Pr γ (glue p + regular pWin (lg γ)) = Pr γ p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_wiener_zero] with p hp
  rw [Pr_add_zero hγ _ (cont_lg γ) fun x _ => lg_E γ x]
  exact Pr_add_zero hγ p.2 (cont_radF' p.1) fun x _ => radF_E hp x

/-- `polarBelow` is the field with the insertion at the mark, with the perimeter `l`. -/
theorem polar_eq (γ l : ℝ) (p : MoT.HalfPath × PField) :
    polarBelow γ l p = IGBlueprint.shift (glue p + regular pWin (lg γ)) (2 / γ * Real.log (l / Pr γ p.2)) := by
  have c1 : ContinuousOn (radF p.1) (points pWin) := cont_radF p.1
  have c2 : ContinuousOn (lg γ) (points pWin) := (cont_lg γ).mono subset_union_left
  have c3 : ContinuousOn (fun _ : ℂ => 2 / γ * Real.log (l / Pr γ p.2)) (points pWin) := continuousOn_const
  unfold polarBelow glue IGBlueprint.shift radP
  rw [add_assoc, add_assoc, ← S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont c3),
    ← S03S2.reg_add (f := radF p.1) (g := fun z => lg γ z + 2 / γ * Real.log (l / Pr γ p.2)) (S03S2.loc_cont c1) (S03S2.loc_cont (c2.add c3))]
  congr 1
  refine S03S2.reg_congr fun z _ => ?_
  unfold radF lg Pr; ring

theorem measurable_polar (hγ : γ ≠ 2) (l : ℝ) : Measurable (polarBelow γ l) := by
  rw [show polarBelow γ l = _ from funext (polar_eq γ l)]
  exact measurable_shift2.comp (((Lib.N25_2.measurable_add_fld _).comp measurable_glue).prodMk
    ((measurable_const.div ((measurable_Pr hγ).comp measurable_snd)).log.const_mul _))

theorem ML_fin (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂freeP, ML γ h univ < ⊤ := by
  have hv : volume Jc ≠ ⊤ := by unfold Jc; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h := mean_free hγ (B := Jc) Subset.rfl measurableSet_Ioo
  have mJ : MeasurableSet Jc := measurableSet_Ioo
  have m1 : Measurable fun h : PField => ML γ h Jc := (Measure.measurable_coe mJ).comp (measurable_ML γ)
  filter_upwards [ae_lt_top m1 (by rw [h]; exact hv)] with k hk
  have : ML γ k univ ≤ ML γ k Jc + ML γ k Jcᶜ := by rw [← union_compl_self Jc]; exact measure_union_le _ _
  rw [(ML_props γ k).1, add_zero] at this
  exact this.trans_lt hk

/-- Two insertions on the circle and one at the mark. -/
theorem ins_three (γ x y : ℝ) (h : PField) :
    h + regular pWin (insL γ x) + regular pWin (insL γ y) + regular pWin (lg γ) = h + regular pWin (ins2 γ (E x, E y)) := by
  have c1 : ContinuousOn (insL γ x) (points pWin) := cont_ins γ x fun w hw => p_neE hw x
  have c2 : ContinuousOn (insL γ y) (points pWin) := cont_ins γ y fun w hw => p_neE hw y
  have c3 : ContinuousOn (lg γ) (points pWin) := (cont_lg γ).mono subset_union_left
  rw [add_assoc, add_assoc, ← S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont c3),
    ← S03S2.reg_add (f := insL γ x) (g := fun z => insL γ y z + lg γ z) (S03S2.loc_cont c1) (S03S2.loc_cont (c2.add c3))]
  congr 1
  exact S03S2.reg_congr fun z _ => by unfold insL lg ins2; ring

/-- The unit of length, as a real number. -/
def kr (γ : ℝ) : ℝ := boundaryScale γ / gap γ

theorem Pr_ML (hγ : γ ≠ 2) (hg : 0 < gap γ) (hb : 0 < boundaryScale γ) (h : PField) : Pr γ h = kr γ * (ML γ h univ).toReal := by
  unfold Pr kr
  rw [perim_ML hγ, ENNReal.toReal_mul]
  unfold kb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal hg.le]; rfl

/-- **The two points are forgotten.** -/
theorem forget (hγ : Subcritical γ) (l : ℝ) {F : PField → ℝ≥0∞} (hF : Measurable F) :
    (circ fun x => circ fun y => W2 γ l (fun q => F q.1) (x, y)) =
      ENNReal.ofReal (kr γ ^ 2)⁻¹ * ∫⁻ p, ENNReal.ofReal (Pr γ p.2 ^ (2 / γ * (Q γ - γ))) * F (polarBelow γ l p) ∂MoT.wiener.prod halfLat := by
  have hm := P90.sub_mem hγ
  have h2 := hγ.2.ne
  have h0 := hm.1.ne'
  have hg := P90.gap_pos hm
  have hb : 0 < boundaryScale γ := by
    have h := (P90.scale_spec hγ).1
    unfold boundaryScale; simpa [h2] using h
  have hk : 0 < kr γ := div_pos hb hg
  let K : PField → ℝ≥0∞ := fun k => ENNReal.ofReal (Pr γ k ^ ee γ) * F (withPerim γ l k)
  have mK : Measurable K := ((measurable_Pr h2).pow_const _).ennreal_ofReal.mul (hF.comp (measurable_withPerim h2 l))
  let G : PField × ℝ × ℝ → ℝ≥0∞ := fun q => K (q.1 + regular pWin (lg γ))
  have mG : Measurable G := mK.comp ((Lib.N25_2.measurable_add_fld _).comp measurable_fst)
  have e1 : (circ fun x => circ fun y => W2 γ l (fun q => F q.1) (x, y)) = ∫⁻ h, ∫⁻ x, ∫⁻ y, G (h, x, y) ∂ML γ h ∂ML γ h ∂freeP := by
    rw [two_point hm mG]
    unfold circ
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hyx
    have hn : 0 < ‖E x - E y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hyx (E_injr hx hy e).symm)
    unfold W2 N2
    simp only [G, K, ins_three]
    congr 1
    rw [Real.rpow_def_of_pos hn]
    unfold ex; congr 2; ring
  have e2 : ∀ᵐ h ∂freeP, ∫⁻ x, ∫⁻ y, G (h, x, y) ∂ML γ h ∂ML γ h = ENNReal.ofReal ((ML γ h univ).toReal ^ 2) * K (h + regular pWin (lg γ)) := by
    filter_upwards [ML_fin hm] with h hh
    simp only [G, lintegral_const]
    rw [mul_assoc, ← sq, mul_comm, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hh.ne]
  have mH : Measurable fun h : PField => ENNReal.ofReal ((ML γ h univ).toReal ^ 2) * K (h + regular pWin (lg γ)) :=
    ((((Measure.measurable_coe MeasurableSet.univ).comp (measurable_ML γ)).ennreal_toReal.pow_const 2).ennreal_ofReal).mul (mK.comp (Lib.N25_2.measurable_add_fld _))
  rw [e1, lintegral_congr_ae e2]
  unfold freeP
  rw [lintegral_map mH measurable_glue, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Pr_glue h2] with p hp
  have hp' : Pr γ (glue p) = Pr γ p.2 := by rw [← hp]; exact (Pr_add_zero h2 _ (cont_lg γ) fun x _ => lg_E γ x).symm
  have hM : (ML γ (glue p) univ).toReal = (kr γ)⁻¹ * Pr γ p.2 := by
    rw [← hp', Pr_ML h2 hg hb, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hw : withPerim γ l (glue p + regular pWin (lg γ)) = polarBelow γ l p := by
    rw [polar_eq]; unfold withPerim
    rw [show (perim γ (glue p + regular pWin (lg γ))).toReal = Pr γ p.2 from hp]
  simp only [K]
  rw [hw, hp, hM, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have he : 2 / γ * (Q γ - γ) = 2 + ee γ := by unfold ee; field_simp; ring
  have hep : 2 + ee γ ≠ 0 := by
    rw [← he]; exact (mul_pos (div_pos two_pos hm.1) (P90.drift_pos hm)).ne'
  rw [he, mul_pow, inv_pow, mul_assoc]
  congr 1
  rcases (Pr_nonneg (γ := γ) p.2).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hep]; simp
  · rw [Real.rpow_add h]; norm_num

/-- **`S49.E1_below`**, with no hypotheses. -/
theorem E1_below_of : CriticalFK.S49.E1_below := by
  intro γ hγ
  have h2 := hγ.2.ne
  have hm := P90.sub_mem hγ
  have hb : 0 < boundaryScale γ := by
    have h := (P90.scale_spec hγ).1
    unfold boundaryScale; simpa [h2] using h
  have hk : 0 < kr γ := div_pos hb (P90.gap_pos hm)
  obtain ⟨C, hC, h⟩ := spun_free hγ
  refine ⟨C * (kr γ ^ 2)⁻¹, by positivity, fun l hl => ⟨(measurable_polar h2 l).aemeasurable, ?_⟩⟩
  have := marked_sfin hγ l
  have hd := (P601.E1_chart_of γ (Or.inl hγ) l hl).1
  have : SFinite (discLaw γ l) := by unfold discLaw; infer_instance
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have m1 : Measurable fun p : ℝ × PField => F (turnBy γ p.1 p.2) := hF.comp (measurable_turn γ)
  have h1 := h l hl (fun q => F q.1) (hF.comp measurable_fst)
  have m2 : AEMeasurable (fun p : ℝ × (DiskState × ℂ) => F (turnBy γ p.1 (discOf γ p.2))) (angleLaw.prod (markedDisk γ l)) :=
    m1.comp_aemeasurable (measurable_fst.aemeasurable.prodMk (hd.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have e1 : ∫⁻ k, F k ∂spunLaw γ l = ∫⁻ p, F (turnBy γ p.1 (discOf γ p.2)) ∂angleLaw.prod (markedDisk γ l) := by
    unfold spunLaw
    rw [lintegral_map hF (measurable_turn γ), lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2]
    refine lintegral_congr fun θ => ?_
    unfold discLaw
    exact lintegral_map' (m1.comp measurable_prodMk_left).aemeasurable hd
  have mD : Measurable fun p : MoT.HalfPath × PField => ENNReal.ofReal (Pr γ p.2 ^ (2 / γ * (Q γ - γ))) :=
    (((measurable_Pr h2).comp measurable_snd).pow_const _).ennreal_ofReal
  rw [e1, h1, forget hγ l hF, lintegral_smul_measure, lintegral_map hF (measurable_polar h2 l)]
  show _ = _ • ∫⁻ p, F (polarBelow γ l p) ∂(MoT.wiener.prod halfLat).withDensity fun p => ENNReal.ofReal (Pr γ p.2 ^ (2 / γ * (Q γ - γ)))
  have mP : Measurable fun p : MoT.HalfPath × PField => F (polarBelow γ l p) := hF.comp (measurable_polar h2 l)
  rw [lintegral_withDensity_eq_lintegral_mul _ mD mP, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end CriticalFK.P603
