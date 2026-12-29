import CriticalFK.P1134Chars
import CriticalFK.P1156Defs

/-! P1234: a record which contains the readings of the field on ALL tests off a
selected part `W` of the open set `O`, also on tests which cross the complement of `O`.
Tests inside `W` keep their centred Gaussian characters. (Variant of P1134Half, where
the tests had to lie in `O`.) -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1234
open P201 (gv gv_congr gv_smul gv_union meas_gv)
open P801
open P1134 (Setup Split inW Xc pairM known_of wh vnn gv_zero_of meas_disjoint)
open IGBlueprint.Lib.N32_3FinSp (Wgt ev continuous_ev norm_ev ev_add char_ev cis_neg_mul wt_mem wt_not
  law_reads zeroC)
open IGBlueprint.Lib.N25_3Fin (wt)
open IGBlueprint.Lib.N25_1Fin (continuous_cis norm_cis cis_add measurable_cis)

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U : Window} {G : Set Ω} {h g : Ω → Fld U} {O W : Ω → Window}

theorem gv_split {O W : Window} (hU : Bornology.IsBounded (points U)) (hO : O ≤ U) (hs : Split O W)
    {a b : Test U} (ha : tsupport a ⊆ points W) (hb : Disjoint (tsupport b) (points W)) :
    gv (points O) (a + b) = gv (points W) a + gv (points O) b := by
  obtain ⟨R, hR, hd⟩ := hs
  have hWO : W ≤ O := fun z hz => hR.symm.subset (Or.inl hz)
  have hRO : R ≤ O := fun z hz => hR.symm.subset (Or.inr hz)
  have hbW : ∀ z ∈ points W, b z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hb h hz
  have haR : ∀ z ∈ points R, a z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hd (ha h) hz
  have e (φ : Test U) : gv (points O) φ = gv (points W) φ + gv (points R) φ := by
    rw [hR]; exact gv_union hU hd (hWO.trans hO) (hRO.trans hO) φ
  rw [e, e b, gv_zero_of hbW, zero_add]
  congr 1
  · exact gv_congr W fun z hz => by show a z + b z = a z; rw [hbW z hz, add_zero]
  · exact gv_congr R fun z hz => by show a z + b z = b z; rw [haR z hz, zero_add]

/-- The event on which a test lies off the selected part. -/
def offW (G : Set Ω) (W : Ω → Window) (b : Test U) : Set Ω :=
  {ω | ω ∈ G ∧ Disjoint (tsupport b) (points (W ω))}

/-- The reading of a test off the selected part. -/
def rd (G : Set Ω) (h : Ω → Fld U) (W : Ω → Window) (ω : Ω) (b : Test U) : ℝ :=
  if ω ∈ offW G W b then h ω b else 0

/-- The old record together with all readings off the selected part. -/
@[instance_reducible] def offRec (𝒢 : MeasurableSpace Ω) (G : Set Ω) (h : Ω → Fld U) (W : Ω → Window) :
    MeasurableSpace Ω :=
  observed (X := P206.ObservedSpace Ω 𝒢 × (Test U → ℝ)) fun ω => (P206.observe 𝒢 ω, rd G h W ω)

omit mΩ in
theorem le_offRec : 𝒢 ≤ offRec 𝒢 G h W := fun s hs =>
  ⟨Prod.fst ⁻¹' s, (measurable_fst : Measurable (Prod.fst :
    P206.ObservedSpace Ω 𝒢 × (Test U → ℝ) → _)) hs, rfl⟩

omit mΩ in
theorem rd_offRec (b : Test U) : Measurable[offRec 𝒢 G h W] fun ω => rd G h W ω b := by
  have h1 : Measurable[offRec 𝒢 G h W]
      fun ω => (P206.observe 𝒢 ω, rd G h W ω) := comap_measurable _
  exact ((measurable_pi_apply b).comp measurable_snd).comp h1

section
variable (S : Setup 𝒢 P U G h g O W)
include S

theorem offW_meas (b : Test U) : MeasurableSet[𝒢] (offW G W b) :=
  S.full.success.inter (S.mW (meas_disjoint (isClosed_tsupport b)))

theorem rd_meas (b : Test U) : Measurable fun ω => rd G h W ω b :=
  Measurable.ite (S.full.le _ (offW_meas S b)) (pairM S.full.hm b) measurable_const

theorem rds_meas : Measurable fun ω => rd G h W ω := measurable_pi_iff.2 (rd_meas S)

theorem offRec_le : offRec 𝒢 G h W ≤ mΩ :=
  ((P206.measurable_observe S.full.le).prodMk (rds_meas S)).comap_le

variable [IsProbabilityMeasure P]

/-- One test inside, one test off the selected part. -/
theorem half_two {a : Test U} {w : Ω → ℂ} (hw : Wgt P 𝒢 w)
    (ha : ∀ ω, w ω ≠ 0 → ω ∈ inW G W a) {ψ : Test U} (hψ : ∀ ω, w ω ≠ 0 → ω ∈ offW G W ψ) :
    ∫ ω, w ω * (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) * cis (h ω ψ) ∂P = 0 := by
  have hle := S.full.le
  have w1 : Wgt P 𝒢 fun ω => w ω * cis (-(g ω a)) := hw.mul
    (Wgt.char (pairM S.full.gm a).neg.stronglyMeasurable.aestronglyMeasurable)
  have w2 := hw.mul (S.wV a)
  have h0 : ∀ ω, ω ∉ G → w ω = 0 := fun ω hω => by
    by_contra h; exact hω (ha ω h).1
  have h1 := S.char_int w1 (fun ω hω => by rw [h0 ω hω, zero_mul]) (a + ψ)
  have h2 := S.char_int w2 (fun ω hω => by rw [h0 ω hω, zero_mul]) ψ
  have e : ∀ ω, w ω * (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) * cis (h ω ψ) =
      w ω * cis (-(g ω a)) * cis (h ω (a + ψ)) -
        w ω * ev (gv (points (W ω ⊓ U)) a) * cis (h ω ψ) := fun ω => by
    have : (h ω - g ω) a = -(g ω a) + h ω a := by show h ω a - g ω a = _; ring
    rw [this, cis_add, map_add, cis_add]; ring
  simp only [e]
  rw [integral_sub ((w1.mono hle).int_mul (wh S.full.hm _).int)
    ((w2.mono hle).int_mul (wh S.full.hm _).int), h1, h2, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [S.incl] with ω h3
  by_cases hω : w ω = 0
  · rw [hω]; ring
  obtain ⟨hG, haW⟩ := ha ω hω
  obtain ⟨hO, hW, hs⟩ := h3 hG
  rw [inf_eq_left.2 hO, inf_eq_left.2 hW, gv_split S.bdd hO hs haW (hψ ω hω).2,
    ev_add (vnn S.bdd hW a) (vnn S.bdd hO ψ), map_add, cis_add]
  linear_combination (w ω * cis (g ω ψ) * ev (gv (points (O ω)) ψ) * ev (gv (points (W ω)) a)) *
    cis_neg_mul (g ω a)

theorem half_many {a : Test U} (t : Test U → ℝ) (J : Finset (Test U)) :
    ∀ (w : Ω → ℂ) (ψ : Test U), Wgt P 𝒢 w → (∀ ω, w ω ≠ 0 → ω ∈ inW G W a) →
      (∀ ω, w ω ≠ 0 → ω ∈ offW G W ψ) →
        ∫ ω, w ω * (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) *
          (cis (h ω ψ) * cis (∑ i ∈ J, t i * rd G h W ω i)) ∂P = 0 := by
  have hle := S.full.le
  induction J using Finset.induction_on with
  | empty =>
    intro w ψ hw ha hψ
    rw [← half_two S hw ha hψ]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [cis]
  | insert i J hi ih =>
    intro w ψ hw ha hψ
    let E := offW G W i
    have hE : Wgt P 𝒢 (wt E) := Wgt.event (known_of (offW_meas S i))
    have hEc : Wgt P 𝒢 (wt Eᶜ) := Wgt.event (known_of (offW_meas S i).compl)
    have h1 := ih (fun ω => w ω * wt E ω) (ψ + t i • i) (hw.mul hE)
      (fun ω h => ha ω (left_ne_zero_of_mul h)) (by
      intro ω h
      have hE' : ω ∈ E := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      obtain ⟨hG, h3⟩ := hψ ω (left_ne_zero_of_mul h)
      have h4 : tsupport (ψ + t i • i : Test U) ⊆ tsupport ψ ∪ tsupport i :=
        (tsupport_add (f := (ψ : ℂ → ℝ)) (g := ((t i • i : Test U) : ℂ → ℝ))).trans
          (union_subset_union_right _ (tsupport_smul_subset_right (fun _ => t i) (i : ℂ → ℝ)))
      exact ⟨hG, (Set.disjoint_union_left.2 ⟨h3, hE'.2⟩).mono_left h4⟩)
    have h2 := ih (fun ω => w ω * wt Eᶜ ω) ψ (hw.mul hEc)
      (fun ω h => ha ω (left_ne_zero_of_mul h)) (fun ω h => hψ ω (left_ne_zero_of_mul h))
    have hD : Integrable (fun ω => cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) P := by
      refine Integrable.sub ?_ ((S.wV a).mono hle).int
      exact (Wgt.char (G := mΩ) (((pairM S.full.hm a).sub
        (pairM (S.full.gm.mono hle le_rfl) a)).aestronglyMeasurable)).int
    have hr : Wgt P mΩ fun ω => cis (∑ i ∈ J, t i * rd G h W ω i) :=
      Wgt.char (Finset.measurable_fun_sum _ fun i _ =>
        (rd_meas S i).const_mul _).aestronglyMeasurable
    have int : ∀ (v : Ω → ℂ) (χ : Test U), Wgt P 𝒢 v → Integrable (fun ω => v ω *
        (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) *
          (cis (h ω χ) * cis (∑ i ∈ J, t i * rd G h W ω i))) P := fun v χ hv => by
      refine (((hv.mono hle).mul ((wh S.full.hm χ).mul hr)).int_mul hD).congr
        (ae_of_all _ fun ω => ?_)
      show v ω * (_ * _) * _ = v ω * _ * (_ * _)
      ring
    have h3 := congrArg₂ (· + ·) h1 h2
    simp only [add_zero] at h3
    rw [← integral_add (int _ _ (hw.mul hE)) (int _ _ (hw.mul hEc))] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = _ + _
    simp only [Finset.sum_insert hi]
    by_cases hω : ω ∈ E
    · have e : rd G h W ω i = h ω i := ite_eq_left hω
      rw [wt_mem hω, wt_not (fun h : ω ∈ Eᶜ => h hω), e, cis_add, map_add, map_smul, cis_add,
        smul_eq_mul]
      ring
    · have e : rd G h W ω i = 0 := ite_eq_right hω
      rw [wt_not hω, wt_mem (show ω ∈ Eᶜ from hω), e, cis_add]
      simp [cis]

/-- **The centred character of a test inside `W`, given the record off `W`.** -/
theorem half (a : Test U) {D : Set Ω} (hD : MeasurableSet[offRec 𝒢 G h W] D) :
    ∫ ω in D, wt (inW G W a) ω *
      (cis ((h ω - g ω) a) - ev (gv (points (W ω ⊓ U)) a)) ∂P = 0 := by
  have hle := S.full.le
  have wa : Wgt P 𝒢 (wt (inW G W a)) := Wgt.event (known_of (S.inW_meas a))
  refine zeroC (P := P) (P206.measurable_observe hle) (rds_meas S)
    (fun (p : Finset (Test U) × (Test U → ℝ)) y => cis (∑ i ∈ p.1, p.2 i * y i))
    (fun p => continuous_cis.measurable.comp
      (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _))
    (fun p y => (norm_cis _).le) (fun p => ⟨(p.1, -p.2), fun y => ?_⟩)
    (fun μ ν _ _ hh => law_reads hh) ?_ (fun B hB p => ?_) hD
  · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  · exact (wa.mono hle).int_mul (Integrable.sub (Wgt.char (G := mΩ) (((pairM S.full.hm a).sub
      (pairM (S.full.gm.mono hle le_rfl) a)).aestronglyMeasurable)).int ((S.wV a).mono hle).int)
  · have hB' : MeasurableSet[𝒢] (P206.observe 𝒢 ⁻¹' B) := hB
    have h2 : tsupport ((0 : Test U) : ℂ → ℝ) = ∅ := tsupport_zero
    rw [← half_many S (a := a) p.2 p.1
      (fun ω => wt (P206.observe 𝒢 ⁻¹' B) ω * wt (inW G W a) ω) 0
      ((Wgt.event (known_of hB')).mul wa) (fun ω h => ?_) (fun ω h => ?_)]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [map_zero, show cis 0 = 1 by simp [cis]]
      ring
    · by_contra h'
      exact right_ne_zero_of_mul h (wt_not h')
    · have h1 : ω ∈ inW G W a := by
        by_contra h'
        exact right_ne_zero_of_mul h (wt_not h')
      exact ⟨h1.1, by rw [h2]; exact empty_disjoint _⟩

/-- On an event of the record a test inside `W` has the centred conditional characters. -/
theorem char_in (a : Test U) (t : ℝ) {D : Set Ω} (hD : MeasurableSet[offRec 𝒢 G h W] D)
    (hDa : D ⊆ inW G W a) : ∫ ω in D, cis (t * Xc G h g a ω) ∂P =
      ∫ ω in D, ev (t ^ 2 * gv (points (W ω ⊓ U)) a) ∂P := by
  have hD' := offRec_le S _ hD
  have hs : ∀ ω ∈ D, ω ∈ inW G W (t • a) := fun ω hω =>
    ⟨(hDa hω).1, (tsupport_smul_subset_right (fun _ => t) (a : ℂ → ℝ)).trans (hDa hω).2⟩
  have h1 := half S (t • a) hD
  have h2 : ∫ ω in D, wt (inW G W (t • a)) ω *
      (cis ((h ω - g ω) (t • a)) - ev (gv (points (W ω ⊓ U)) (t • a))) ∂P =
      ∫ ω in D, (cis (t * Xc G h g a ω) - ev (t ^ 2 * gv (points (W ω ⊓ U)) a)) ∂P := by
    refine setIntegral_congr_fun hD' fun ω hω => ?_
    simp only [wt_mem (hs ω hω), one_mul, gv_smul, Xc, ite_eq_left (hDa hω).1]
    rw [map_smul, smul_eq_mul]; rfl
  rw [h2, integral_sub] at h1
  · exact sub_eq_zero.1 h1
  · exact (Integrable.of_bound (measurable_cis.comp ((S.Xc_meas a).const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)).integrableOn
  · exact (Integrable.of_bound (continuous_ev.measurable.comp
      (((S.varW a).mono S.full.le le_rfl).const_mul _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_ev _)).integrableOn

/-- Such a reading has the conditional mean zero, by symmetry of its law. -/
theorem mean_in (a : Test U) {D : Set Ω} (hD : MeasurableSet[offRec 𝒢 G h W] D)
    (hDa : D ⊆ inW G W a) : ∫ ω in D, Xc G h g a ω ∂P = 0 := by
  let ν : Measure ℝ := (P.restrict D).map (Xc G h g a)
  have hm := S.Xc_meas a
  have hc : ∀ t : ℝ, charFun ν t = ∫ ω in D, cis (t * Xc G h g a ω) ∂P := fun t => by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [cis]
  have hsym : ν = ν.map (fun x => -x) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h1 : charFun (ν.map fun x => -x) t = charFun ν (-t) := by
      rw [charFun_apply_real, charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp
    rw [h1, hc, hc, char_in S a t hD hDa, char_in S a (-t) hD hDa, neg_sq]
  have h1 : ∫ x, x ∂ν = -∫ x, x ∂ν := by
    conv_lhs => rw [hsym]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop), integral_neg]
  have h2 : ∫ x, x ∂ν = ∫ ω in D, Xc G h g a ω ∂P :=
    integral_map hm.aemeasurable (by fun_prop)
  rw [← h2]; linarith

end
end CriticalFK.P1234
