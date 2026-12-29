import CriticalFK.P201Rel
import CriticalFK.P201Stage

/-! P201: couplings in the sense of the text and solutions of the coded relation correspond. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
  IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Lwc
open scoped Classical

namespace CriticalFK.P201

variable {U : Window} {c a b : ℝ}

theorem meas_pre {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    {p : Y → Prop} (h : MeasurableSet {y | p y}) : MeasurableSet {x | p (f x)} := hf h

theorem meas_goodU (U : Window) (c a b : ℝ) : MeasurableSet {A : Layer | GoodL U c a b A} := by
  have hf : Measurable fun A : Layer => ((U, c, a, b), A) := measurable_const.prodMk measurable_id
  have h := meas_pre hf meas_goodL
  simpa only using h

theorem meas_goodUZ (U : Window) (c a b : ℝ) :
    MeasurableSet {z : ZP | GoodL U c a b (dl z.2) ∧ cl (dl z.2) = z.2} := by
  have h1 : Measurable fun z : ZP => dl z.2 := meas_dl.comp measurable_snd
  exact (meas_pre h1 (meas_goodU U c a b)).inter (measurableSet_eq_fun (meas_cl.comp h1) measurable_snd)

theorem meas_rchrU (U : Window) (e : Comb) : Measurable fun z : ZP => rchr U e (dl z.2) := by
  have h1 : Measurable fun z : ZP => (U, dl z.2) := measurable_const.prodMk (meas_dl.comp measurable_snd)
  exact (meas_rchr e).comp h1

theorem off_compl (U : Window) (A : Layer) : (off U A : Set ℂ)ᶜ = A.trace ∪ (points U)ᶜ := by
  ext z
  show ¬ (z ∈ points U ∧ z ∉ A.trace) ↔ z ∈ A.trace ∨ ¬ z ∈ points U
  tauto

theorem rchr_tst (e : Comb) (A : Layer) :
    rchr U e A = charGaussian (∫ z, layerMean U A z * tst e U z) (gv (off U A : Set ℂ) (tst e U)) := by
  rw [rchr_def, gv, coe_tst]; rfl

theorem norm_rchr (hU : LQGMetric.ZBAdmissible U) (e : Comb) (A : Layer) : ‖rchr U e A‖ ≤ 1 := by
  rw [rchr_tst]
  exact norm_charG (Lib.N26_1Fin.greenCov_nonneg hU (off_le U A) _)

theorem rchr_nrm (e : Comb) (A : Layer) : rchr U e (nrm U A) = rchr U e A := by
  simp only [rchr_def, nrm_mean, off_nrm]

/-- The pair of codes. -/
def enc2 (U : Window) (x : Fld U × Layer) : ZP := (code U x.1, cl (nrm U x.2))

theorem meas_nrmU (U : Window) : Measurable (nrm U) :=
  meas_nrm.comp (measurable_const.prodMk measurable_id)

theorem meas_enc2 (U : Window) : Measurable (enc2 U) :=
  ((measurable_code U).comp measurable_fst).prodMk ((meas_cl.comp (meas_nrmU U)).comp measurable_snd)

theorem goodL_nrm {A : Layer} (h1 : ValidLayer U A) (h2 : volume (A.trace ∩ points U) = 0)
    (h3 : Ring (off U A)) (h4 : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) :
    GoodL U c a b (nrm U A) := by
  refine goodL_iff.2 ⟨(validLayer_iff U A).1 h1, h2, h3, fun n hn => ?_, fun n hn => ite_eq_right hn⟩
  have hn' : CellIndex U A n := hn
  rw [nrm_label hn']; exact h4 n hn'

/-- A law seen through its code. -/
def codeLaw (U : Window) (P : Measure (Fld U × Layer)) (hP : IsProbabilityMeasure P) :
    ProbabilityMeasure ZP :=
  ⟨P.map (enc2 U), (Measure.isProbabilityMeasure_map_iff (meas_enc2 U).aemeasurable).2 hP⟩

/-- **Couplings solve the relation.** -/
theorem rel_of_coupling (hU : LQGMetric.ZBAdmissible U) {P : Measure (Fld U × Layer)}
    (hP : TwoValuedCoupling U c a b P) (hR : ∀ᵐ x ∂P, Ring (off U x.2)) :
    ((cw U, c, a, b), codeLaw U P hP.1) ∈ Rel := by
  have hPp := hP.1
  have hm := meas_enc2 U
  refine ⟨fun e => ?_, ?_, fun s e => ?_⟩
  · show ∫ z, chr e z.1 ∂(P.map (enc2 U)) = fchr (dw (cw U)) c e
    rw [dw_cw, integral_map (f := fun z : ZP => chr e z.1) hm.aemeasurable
      ((continuous_chr e).measurable.comp measurable_fst).aestronglyMeasurable]
    show ∫ x, chr e (code U x.1) ∂P = _
    have h1 := integral_map (μ := P) (f := fun h : Fld U => chr e (code U h)) measurable_fst.aemeasurable
      ((continuous_chr e).measurable.comp (measurable_code U)).aestronglyMeasurable
    rw [← h1, hP.2.1]
    have h2 := char_code hU (m := fun _ => c) (locallyIntegrableOn_const _) e
    rwa [integral_map (measurable_code U).aemeasurable (continuous_chr e).aestronglyMeasurable] at h2
  · have h2 : ∀ᵐ z ∂(P.map (enc2 U)), GoodL (dw (cw U)) c a b (dl z.2) ∧ cl (dl z.2) = z.2 := by
      rw [dw_cw]
      refine (ae_map_iff hm.aemeasurable (meas_goodUZ U c a b)).2 ?_
      filter_upwards [hP.2.2.1, hR] with x hx hr
      show GoodL U c a b (dl (cl (nrm U x.2))) ∧ cl (dl (cl (nrm U x.2))) = cl (nrm U x.2)
      rw [dl_cl]
      exact ⟨goodL_nrm hx.1 hx.2.1 hr hx.2.2.2, rfl⟩
    exact h2
  · show ∫ z in _, chr e z.1 ∂(P.map (enc2 U)) = ∫ z in _, rchr (dw (cw U)) e (dl z.2) ∂(P.map (enc2 U))
    have hB : MeasurableSet (Prod.snd ⁻¹' gset LCode s : Set ZP) := measurable_snd (meas_gset LCode s)
    have hr : Measurable fun z : ZP => rchr U e (dl z.2) := meas_rchrU U e
    rw [dw_cw, setIntegral_map (f := fun z : ZP => chr e z.1) hB
      ((continuous_chr e).measurable.comp measurable_fst).aestronglyMeasurable hm.aemeasurable,
      setIntegral_map (f := fun z : ZP => rchr U e (dl z.2)) hB hr.aestronglyMeasurable hm.aemeasurable]
    have h1 := hP.2.2.2 ((fun A => cl (nrm U A)) ⁻¹' gset LCode s)
      ((meas_cl.comp (meas_nrmU U)) (meas_gset LCode s)) (tst e U)
    have h2 : ∀ x : Fld U × Layer, chr e (enc2 U x).1 = cis (x.1 (tst e U)) := fun x => chr_code e U x.1
    have h3 : ∀ x : Fld U × Layer, rchr U e (dl (enc2 U x).2) =
        charGaussian (∫ z, layerMean U x.2 z * tst e U z)
          (greenCov (points U \ x.2.trace) (tst e U) (tst e U)) := fun x => by
      show rchr U e (dl (cl (nrm U x.2))) = _
      rw [dl_cl, rchr_nrm, rchr_tst]; rfl
    simp only [h2, h3]
    exact h1

theorem mean_locInt {A : Layer} (hA : GoodL U c a b A) :
    LocallyIntegrableOn (layerMean U A) (points U) := by
  have h1 : Measurable (layerMean U A) := meas_lm measurable_const measurable_const measurable_id
  have h2 : ∀ z, ‖layerMean U A z‖ ≤ |c - a| + |c + b| := fun z => by
    rw [layerMean_eq, Real.norm_eq_abs]
    by_cases hz : z ∈ off U A
    · rw [ite_eq_left hz]
      rcases (goodL_iff.1 hA).2.2.2.1 _ (ix_spec hz).1 with h | h <;> rw [h]
      · linarith [abs_nonneg (c + b)]
      · linarith [abs_nonneg (c - a)]
    · rw [ite_eq_right hz, abs_zero]; positivity
  refine LocallyIntegrable.locallyIntegrableOn ?_ _
  refine (locallyIntegrable_const (|c - a| + |c + b|)).mono h1.aestronglyMeasurable
    (Eventually.of_forall fun z => (h2 z).trans (le_abs_self _))

/-- The law of the pair (field, layer) read from the codes. -/
def dec2 (U : Window) (z : ZP) : Fld U × Layer := (decode U z.1, dl z.2)

theorem meas_dec2 (U : Window) : Measurable (dec2 U) :=
  ((measurable_decode U).comp measurable_fst).prodMk (meas_dl.comp measurable_snd)

/-- The marginal. -/
theorem rel_fst (hU : LQGMetric.ZBAdmissible U) {ν : ProbabilityMeasure ZP}
    (h : ((cw U, c, a, b), ν) ∈ Rel) :
    (ν : Measure ZP).map Prod.fst = (gffLaw U fun _ => c).map (code U) := by
  have hG := Lib.N25_2.gff_gffLaw hU (m := fun _ => c) (locallyIntegrableOn_const _)
  have hP : IsProbabilityMeasure (gffLaw U fun _ => c) := hG.1
  refine ext_of_chr fun e => ?_
  rw [char_code hU (locallyIntegrableOn_const _) e, integral_map measurable_fst.aemeasurable
    (continuous_chr e).aestronglyMeasurable]
  have := h.1 e
  rw [show dw ((cw U, c, a, b) : TP).1 = U from dw_cw U] at this
  exact this

theorem rel_code (hU : LQGMetric.ZBAdmissible U) {ν : ProbabilityMeasure ZP}
    (h : ((cw U, c, a, b), ν) ∈ Rel) : ∀ᵐ z ∂(ν : Measure ZP), code U (decode U z.1) = z.1 := by
  have h1 : ∀ᵐ x ∂(ν : Measure ZP).map Prod.fst, code U (decode U x) = x := by
    rw [rel_fst hU h]
    refine (ae_map_iff (measurable_code U).aemeasurable (measurableSet_eq_fun
      ((measurable_code U).comp (measurable_decode U)) measurable_id)).2 (Eventually.of_forall fun k => ?_)
    show code U (decode U (code U k)) = code U k
    rw [decode_code]
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- **Solutions of the relation are couplings.** -/
theorem coupling_of_rel (hU : LQGMetric.ZBAdmissible U) {ν : ProbabilityMeasure ZP}
    (h : ((cw U, c, a, b), ν) ∈ Rel) : TwoValuedCoupling U c a b ((ν : Measure ZP).map (dec2 U)) := by
  have hm := meas_dec2 U
  have hcode := rel_code hU h
  have hgood : ∀ᵐ z ∂(ν : Measure ZP), GoodL U c a b (dl z.2) := by
    filter_upwards [h.2.1] with z hz
    have := hz.1
    rwa [show dw ((cw U, c, a, b) : TP).1 = U from dw_cw U] at this
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    show (ν : Measure ZP).map (decode U ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_decode U) measurable_fst, rel_fst hU h, map_decode]
  · have h1 : MeasurableSet {x : Fld U × Layer | GoodL U c a b x.2} :=
      meas_pre measurable_snd (meas_goodU U c a b)
    have h2 : ∀ᵐ x ∂(ν : Measure ZP).map (dec2 U), GoodL U c a b x.2 :=
      (ae_map_iff hm.aemeasurable h1).2 hgood
    filter_upwards [h2] with x hx
    have hx := goodL_iff.1 hx
    refine ⟨(validLayer_iff U x.2).2 hx.1, hx.2.1, ?_, hx.2.2.2.1⟩
    rw [← off_compl]; exact hx.2.2.1.1
  · intro B hB φ
    obtain ⟨e, he⟩ := exists_tst φ
    have hB' : MeasurableSet (dl ⁻¹' B) := meas_dl hB
    have hS : MeasurableSet (Prod.snd ⁻¹' B : Set (Fld U × Layer)) := measurable_snd hB
    have hr : ∀ e, Measurable fun z : ZP => rchr U e (dl z.2) := meas_rchrU U
    have hc : ∀ e, Measurable fun z : ZP => chr e z.1 := fun e =>
      (continuous_chr e).measurable.comp measurable_fst
    have hn : ∀ e, ∀ z : ZP, ‖chr e z.1‖ ≤ 1 := fun e z => by
      unfold chr; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    -- the identity for the members of the family and all sets
    have h1 : ∀ n, ∫ z in Prod.snd ⁻¹' (dl ⁻¹' B), chr (e n) z.1 ∂(ν : Measure ZP) =
        ∫ z in Prod.snd ⁻¹' (dl ⁻¹' B), rchr U (e n) (dl z.2) ∂(ν : Measure ZP) := fun n => by
      refine set_ext measurable_snd
        ((integrable_const (1 : ℝ)).mono' (hc _).aestronglyMeasurable (Eventually.of_forall (hn _)))
        ((integrable_const (1 : ℝ)).mono' (hr _).aestronglyMeasurable
          (Eventually.of_forall fun z => norm_rchr hU _ _)) (fun s => ?_) hB'
      have := h.2.2 s (e n)
      rwa [show dw ((cw U, c, a, b) : TP).1 = U from dw_cw U] at this
    -- limits
    have hvm : Measurable fun A : Layer => greenCov (points (off U A)) (φ : ℂ → ℝ) φ :=
      measurable_green (meas_off.comp (measurable_const.prodMk measurable_id)) _ _
    have h2 : Tendsto (fun n => ∫ z in Prod.snd ⁻¹' (dl ⁻¹' B), chr (e n) z.1 ∂(ν : Measure ZP)) atTop
        (𝓝 (∫ z in Prod.snd ⁻¹' (dl ⁻¹' B), cis (decode U z.1 φ) ∂(ν : Measure ZP))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hc _).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hn _)) (ae_restrict_of_ae ?_)
      filter_upwards [hcode] with z hz
      have h3 := (cis_cont.tendsto _).comp (he (decode U z.1))
      refine h3.congr fun n => ?_
      show cis (decode U z.1 (tst (e n) U)) = _
      rw [← chr_code, hz]
    have h3 : Tendsto (fun n => ∫ z in Prod.snd ⁻¹' (dl ⁻¹' B), rchr U (e n) (dl z.2) ∂(ν : Measure ZP)) atTop
        (𝓝 (∫ z in Prod.snd ⁻¹' (dl ⁻¹' B), charGaussian (∫ w, layerMean U (dl z.2) w * φ w)
          (greenCov (points U \ (dl z.2).trace) φ φ) ∂(ν : Measure ZP))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hr _).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun z => norm_rchr hU _ _) (ae_restrict_of_ae ?_)
      filter_upwards [hgood] with z hz
      have h4 := he (regular U (layerMean U (dl z.2)))
      simp only [Lib.N25_2.regular_apply (mean_locInt hz)] at h4
      have h5 := gv_tst_lim hU (off_le U (dl z.2)) he
      have h6 := (charG_cont.tendsto (_, _)).comp (h4.prodMk_nhds h5)
      refine h6.congr fun n => ?_
      rw [rchr_tst]; rfl
    simp only [h1] at h2
    have h4 := tendsto_nhds_unique h2 h3
    have hvm2 : Measurable fun x : Fld U × Layer => charGaussian (∫ w, layerMean U x.2 w * φ w)
        (greenCov (points U \ x.2.trace) φ φ) := by
      have h5 : Measurable fun A : Layer => ∫ w, layerMean U A w * φ w := by
        have : Measurable fun q : Layer × ℂ => layerMean U q.1 q.2 * φ q.2 :=
          (meas_lm measurable_const measurable_fst measurable_snd).mul
            (φ.continuous.measurable.comp measurable_snd)
        exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      exact (charG_cont.measurable.comp (h5.prodMk hvm)).comp measurable_snd
    rw [setIntegral_map (f := fun x : Fld U × Layer => cis (x.1 φ)) hS
      (cis_meas.comp ((meas_ev φ).comp measurable_fst)).aestronglyMeasurable hm.aemeasurable,
      setIntegral_map (f := fun x : Fld U × Layer => charGaussian (∫ w, layerMean U x.2 w * φ w)
        (greenCov (points U \ x.2.trace) φ φ)) hS hvm2.aestronglyMeasurable hm.aemeasurable]
    exact h4

end CriticalFK.P201
