import CriticalFK.P475Near
import CriticalFK.S44StatementsTexts

/-! P475, part 10: **the lengths of the children.** `exists_next`: for a finite law `ρ` of positive lengths there is a finite law `ρ'` of
positive lengths such that an invariant test which vanishes for `ρ'` vanishes at all children of the critical disks with length law `ρ`, a
uniform target and an independent critical exploration. From `S44.P5_3`, `S44.CritMap_exists`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (boundaryLabel diskState)
open S07 (freshMarked cutReadout)
open S44 (levelLaw critLaw signedSample cutLaw)

/-- The uniform law of the fractions. -/
abbrev un : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance un_prob : IsProbabilityMeasure un := ⟨by simp⟩

/-- Marked disks: a rooted disk with the law `μ` and a uniform target. -/
def mkd (μ : Measure S05.D) : Measure MarkedD := (μ.prod un).map fun w => freshMarked w.1 w.2

instance mkd_fin (μ : Measure S05.D) [IsFiniteMeasure μ] : IsFiniteMeasure (mkd μ) := by unfold mkd; infer_instance

instance mix_fin (ρ : Measure ℝ) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.bind (S05.K 2)) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ meas_K.aemeasurable]
  refine (lintegral_mono fun l => P101.K_le (Or.inr rfl) l).trans_lt ?_
  simp

theorem un_ae : ∀ᵐ u ∂un, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

theorem mkd_marks {μ : Measure S05.D} [SFinite μ] (h : ∀ᵐ d ∂μ, OK d) : ∀ᵐ d ∂mkd μ, P112.Marks d := by
  refine (ae_map_iff P229.measurable_fresh.aemeasurable measurableSet_marks).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae un_ae] with w a b using ok_marks a b

/-- Null sets of the mixture: null for every length and every fraction. -/
theorem mix_null {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ᵐ l ∂ρ, 0 < l) {N : Set Cs} (mN : MeasurableSet N)
    (h : ∀ l u : ℝ, 0 < l → 0 < u → u < 1 → cutLaw (l * u, l * (1 - u)) N = 0) : ((mkd (ρ.bind (S05.K 2))).prod critLaw) N = 0 := by
  have := S44.critLaw_prob
  have mf : Measurable fun d : MarkedD => critLaw (Prod.mk d ⁻¹' N) := measurable_measure_prodMk_left mN
  have mg : Measurable fun w : S05.D × ℝ => critLaw (Prod.mk (freshMarked w.1 w.2) ⁻¹' N) := mf.comp P229.measurable_fresh
  rw [Measure.prod_apply mN]
  unfold mkd
  rw [lintegral_map mf P229.measurable_fresh, lintegral_prod_symm _ mg.aemeasurable, lintegral_eq_zero_iff mg.lintegral_prod_left']
  filter_upwards [un_ae] with u hu
  have mu : Measurable fun d : S05.D => critLaw (Prod.mk (freshMarked d u) ⁻¹' N) := mg.comp (measurable_id.prodMk measurable_const)
  show ∫⁻ d, critLaw (Prod.mk (freshMarked d u) ⁻¹' N) ∂(ρ.bind (S05.K 2)) = 0
  have mq : Measurable fun l => ∫⁻ d, critLaw (Prod.mk (freshMarked d u) ⁻¹' N) ∂S05.K 2 l := (Measure.measurable_lintegral mu).comp meas_K
  rw [Measure.lintegral_bind meas_K.aemeasurable mu.aemeasurable, lintegral_eq_zero_iff mq]
  filter_upwards [hρ] with l hl
  have h1 := h l u hl hu.1 hu.2
  have mm : Measurable fun d : S05.D => freshMarked d u := P229.measurable_fresh.comp (measurable_id.prodMk measurable_const)
  have e : S05.J 2 (l * u, l * (1 - u)) = (S05.K 2 l).map fun d => freshMarked d u := by
    have e1 : S05.total (l * u, l * (1 - u)) = l := by show l * u + l * (1 - u) = l; ring
    show S04.prescribedTargetLaw 2 (S05.total (l * u, l * (1 - u))) (l * u / S05.total (l * u, l * (1 - u))) = _
    rw [e1, mul_div_cancel_left₀ _ hl.ne']; rfl
  unfold S44.cutLaw at h1
  rw [Measure.prod_apply mN, e, lintegral_map mf mm] at h1
  exact h1

/-- The length of a rooted disk. -/
def per (d : S05.D) : ℝ := ((d.1.2.2 : Measure ℂ) univ).toReal

theorem measurable_per : Measurable per :=
  (P91.measurable_mass.comp (measurable_snd.snd.comp measurable_fst)).ennreal_toReal

theorem child_per {p : Cs} {n : ℕ} {ch : PinchDisk S05.D} (h : (cutReadout 2 p).exploration.offspring n = some ch) :
    ∃ x, rawCut 2 p.1 p.2 n = some x ∧ ch = pinchChild 2 p.1 p.2 x ∧ ch.perimeter = per ch.disk := by
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 p.1 p.2 n).map (pinchChild 2 p.1 p.2) = some ch from h)
  refine ⟨x, hx, e.symm, ?_⟩
  subst e
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  rfl

/-- **The law of the lengths of the children.** -/
theorem exists_next (H : S44.CritMap_exists) (h5 : S44.P5_3) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ᵐ l ∂ρ, 0 < l) :
    ∃ ρ' : Measure ℝ, IsFiniteMeasure ρ' ∧ (∀ᵐ l ∂ρ', 0 < l) ∧ ∀ F, Tst F → (∀ᵐ d ∂ρ'.bind (S05.K 2), F d = 0) →
      ∀ᵐ p ∂(mkd (ρ.bind (S05.K 2))).prod critLaw, ∀ n ch, (cutReadout 2 p).exploration.offspring n = some ch → F ch.disk = 0 := by
  have := S44.critLaw_prob
  set M := (mkd (ρ.bind (S05.K 2))).prod critLaw with hM
  have hm := mkd_marks (ae_OK_bind hρ)
  have D : ∀ n, Data n M := fun n => (exists_data H hm n).some
  have ml : ∀ n, Measurable fun p => per ((D n).h p) := fun n => measurable_per.comp (D n).mh
  -- one test, on the data
  have key : ∀ F, Tst F → ∀ n, ∀ᵐ p ∂M, p ∈ (D n).V → 0 < per ((D n).h p) ∧
      (∫⁻ d, F d ∂S05.K 2 (per ((D n).h p)) = 0 → F ((D n).h p) = 0) := by
    intro F hF n
    have mg : Measurable fun l => ∫⁻ d, F d ∂S05.K 2 l := (Measure.measurable_lintegral hF.meas).comp meas_K
    set S := (toMeasurable M {p | ¬ ((Has n p ↔ p ∈ (D n).V) ∧ ∀ x, rawCut 2 p.1 p.2 n = some x → (∀ b, S44.cutConst b x = b + (D n).k p) ∧
      (pinchChild 2 p.1 p.2 x).disk = (D n).h p ∧ ∀ J, (D n).T (J, p) = pullAdd dWin x.chart (fun _ => 0) J)})ᶜ with hS
    have mS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
    have S0 : M Sᶜ = 0 := by rw [hS, compl_compl, measure_toMeasurable]; exact (D n).spec
    have S1 : ∀ p ∈ S, p ∈ (D n).V → ∃ ch, (cutReadout 2 p).exploration.offspring n = some ch ∧ ch.disk = (D n).h p := by
      intro p hp hV
      have h1 := not_not.1 fun h => hp (subset_toMeasurable M _ h)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h1.1.2 hV)
      refine ⟨pinchChild 2 p.1 p.2 x, ?_, (h1.2 x hx).2.1⟩
      show (rawCut 2 p.1 p.2 n).map _ = _
      rw [hx]; rfl
    set N : Set Cs := {p | p ∈ S ∧ p ∈ (D n).V ∧ ¬ (0 < per ((D n).h p) ∧
      (∫⁻ d, F d ∂S05.K 2 (per ((D n).h p)) = 0 → F ((D n).h p) = 0))} with hN
    have mG : MeasurableSet {p : Cs | 0 < per ((D n).h p) ∧ (∫⁻ d, F d ∂S05.K 2 (per ((D n).h p)) = 0 → F ((D n).h p) = 0)} := by
      have e : {p : Cs | 0 < per ((D n).h p) ∧ (∫⁻ d, F d ∂S05.K 2 (per ((D n).h p)) = 0 → F ((D n).h p) = 0)} =
          {p | 0 < per ((D n).h p)} ∩ ({p | ∫⁻ d, F d ∂S05.K 2 (per ((D n).h p)) = 0}ᶜ ∪ {p | F ((D n).h p) = 0}) := by
        ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [e]
      exact (measurableSet_lt measurable_const (ml n)).inter (((mg.comp (ml n)) (measurableSet_singleton 0)).compl.union
        ((hF.meas.comp (D n).mh) (measurableSet_singleton 0)))
    have mN : MeasurableSet N := mS.inter ((D n).mV.inter mG.compl)
    have N0 : M N = 0 := by
      refine mix_null hρ mN fun l u hl hu0 hu1 => ?_
      obtain ⟨h1, h2, h3⟩ := h5 l u hl hu0 hu1
      have h4 := ae_child_len h1.1 h2.2.2.2.1 (h3.mono fun p hp => hp.2.2.2.2.1) hF.meas hF.inv hF.le
      refine measure_mono_null (fun p hp => ?_) h4
      obtain ⟨hS, hV, hno⟩ := hp
      obtain ⟨ch, c1, c2⟩ := S1 p hS hV
      obtain ⟨-, -, -, c3⟩ := child_per c1
      intro h6
      have h7 := h6 n ch c1
      rw [c3, c2] at h7
      exact hno h7
    have a1 : ∀ᵐ p ∂M, p ∈ S := S0
    have a2 : ∀ᵐ p ∂M, p ∉ N := measure_eq_zero_iff_ae_notMem.1 N0
    filter_upwards [a1, a2] with p b1 b2 hV
    by_contra hno
    exact b2 ⟨b1, hV, hno⟩
  -- the law of all lengths
  let ν : ℕ → Measure ℝ := fun n => (M.restrict (D n).V).map fun p => per ((D n).h p)
  have fν : ∀ n, IsFiniteMeasure (ν n) := fun n => by show IsFiniteMeasure ((M.restrict (D n).V).map _); infer_instance
  have toN : ∀ {q : ℝ → Prop}, (∀ᵐ l ∂(Measure.sum ν).toFinite, q l) → ∀ n, ∀ᵐ p ∂M, p ∈ (D n).V → q (per ((D n).h p)) := by
    intro q hq n
    rw [ae_toFinite, Measure.ae_sum_iff] at hq
    exact (ae_restrict_iff' (D n).mV).1 (ae_of_ae_map (ml n).aemeasurable (hq n))
  refine ⟨(Measure.sum ν).toFinite, inferInstance, ?_, fun F hF hz => ?_⟩
  · rw [ae_toFinite]
    refine (Measure.ae_sum_iff' measurableSet_Ioi).2 fun n => ?_
    refine (ae_map_iff (ml n).aemeasurable measurableSet_Ioi).2 ((ae_restrict_iff' (D n).mV).2 ?_)
    have h0 : Tst fun _ => 0 := ⟨measurable_const, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ => zero_le_one, fun _ _ _ _ _ => rfl⟩
    filter_upwards [key _ h0 n] with p hp hV using (hp hV).1
  · have hz1 : ∀ᵐ l ∂(Measure.sum ν).toFinite, ∫⁻ d, F d ∂S05.K 2 l = 0 := by
      have h1 := (lintegral_eq_zero_iff hF.meas).2 hz
      have mq : Measurable fun l => ∫⁻ d, F d ∂S05.K 2 l := (Measure.measurable_lintegral hF.meas).comp meas_K
      rw [Measure.lintegral_bind meas_K.aemeasurable hF.meas.aemeasurable, lintegral_eq_zero_iff mq] at h1
      exact h1
    have h2 := toN hz1
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [h2 n, key F hF n, (D n).spec] with p b1 b2 b3 ch hc
    obtain ⟨x, hx, rfl, -⟩ := child_per hc
    have hV := b3.1.1 (show (rawCut 2 p.1 p.2 n).isSome by rw [hx]; rfl)
    rw [(b3.2 x hx).2.1]
    exact (b2 hV).2 (b1 hV)

end CriticalFK.P475
