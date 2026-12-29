import CriticalFK.P100Move
import CriticalFK.P100Outer
import CriticalFK.P100Transverse
import CriticalFK.P105Gauge
import CriticalFK.P105Slide

/-! A translation invariant Borel set of good strips and a Borel gauge window which every orbit in it
meets in length one. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open P88 (moved)
open P110 (tra)

variable {γ : ℝ}

theorem lift_tra (γ v : ℝ) (l : Lift) : liftField (translateLift v l) = tra γ v (liftField l) := P105.lift_slide v l

structure Zone (γ : ℝ) (B : Set HField) (T E : Set S04.StripField) : Prop where
  mT : MeasurableSet T
  mE : MeasurableSet E
  inv : ∀ h v, tra γ v h ∈ T ↔ h ∈ T
  good : ∀ h ∈ T, ofStrip γ h ∈ B
  one : ∀ h ∈ T, ∫⁻ v, E.indicator 1 (tra γ v h) = 1
  full : ∀ᵐ l ∂sigmaD γ, liftField l ∈ T
  quot : ∀ᵐ l ∂diskQuotient γ, liftField l ∈ T
  gauge : ∀ᵐ l ∂sigmaD γ, (liftField l ∈ E ↔ fieldGauge (liftField l) ∈ Ico (0 : ℝ) 1)

theorem good_tra {B : Set HField} (hB : Nice γ B) (h : S04.StripField) (v : ℝ) : ofStrip γ (tra γ v h) ∈ B ↔ ofStrip γ h ∈ B := by
  have key : ∀ (h : S04.StripField) v, ofStrip γ h ∈ B → ofStrip γ (tra γ v h) ∈ B := fun h v hh => by
    obtain ⟨A, e⟩ := moved_tra γ v h
    rw [e]; exact hB.inv _ _ hh
  refine ⟨fun h' => ?_, key h v⟩
  have := key _ (-v) h'
  rwa [P110.tra_tra, neg_add_cancel, P110.tra_zero] at this

theorem nice_back {h : S04.StripField} {v : ℝ} (H : P110.Nice (tra γ v h)) : P110.Nice h := by
  have := P110.nice_tra H γ (-v)
  rwa [P110.tra_tra, neg_add_cancel, P110.tra_zero] at this

theorem ae_strip_nice (h : Subcritical γ) : ∀ᵐ l ∂sigmaD γ, P110.Nice (liftField l) := by
  have hg : ∀ᵐ l ∂(P105.radD (drift γ)).prod P105.latLaw, l.1 ∈ MoT.Pf.S24_N7.goodR := P105.ae_fst (P105.ae_good_radD (P105.drift_pos h))
  rw [← P105.sigmaD_eq] at hg
  filter_upwards [hg, ae_transverse γ] with l hl ht
  obtain ⟨t, h1, h2⟩ := MoT.Pf.S24_N7.exists_first_max hl
  have hs : sSup (range (transverseAverage (liftField l))) = l.1 t := by
    refine IsGreatest.csSup_eq ⟨⟨t, ht t⟩, ?_⟩
    rintro _ ⟨u, rfl⟩; rw [ht]; exact h1 u
  refine ⟨⟨t, ?_⟩, t, fun u hu => ?_⟩
  · show transverseAverage _ t = _
    rw [hs, ht]
  · have hu' : transverseAverage (liftField l) u = _ := hu
    rw [hs, ht] at hu'
    exact not_lt.1 fun hlt => (h2 u hlt).ne hu'

/-- the measurable action on lifts -/
theorem measurable_act : Measurable fun p : Lift × ℝ => translateLift p.2 p.1 := by
  have h1 : Measurable fun q : Lift × ℝ => (q.2, q.1.2) := by fun_prop
  have h2 : Measurable fun q : Lift × ℝ => (q.1.1, q.2) := by fun_prop
  exact (P105.meas_shiftP.comp h2).prodMk ((S04L4.measurable_dil MoT.Anc.Lat.strip).comp h1)

theorem quot_full (h1 : U4_4_strip) (h : Subcritical γ) {p : S04.StripField → Prop} (hp : ∀ k v, p (tra γ v k) → p k)
    (ha : ∀ᵐ l ∂sigmaD γ, p (liftField l)) : ∀ᵐ l ∂diskQuotient γ, p (liftField l) := by
  obtain ⟨-, -, -, -, -, e, -⟩ := h1 γ h
  rw [← e] at ha
  have sf : SFinite (diskQuotient γ) := by
    rw [P105.diskQuotient_eq h]; infer_instance
  have h2 := (ae_map_any (μ := (diskQuotient γ).prod volume) measurable_act).1 ha
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with l hl
  obtain ⟨v, hv⟩ := hl.exists
  exact hp _ v (lift_tra γ v l ▸ hv)

theorem lift_full (h1 : U4_4_strip) (h : Subcritical γ) {N : Set S04.StripField} (hN : MeasurableSet N) (hp : ∀ k v, tra γ v k ∈ N → k ∈ N)
    (ha : ∀ᵐ l ∂diskQuotient γ, liftField l ∉ N) : ∀ᵐ l ∂sigmaD γ, liftField l ∉ N := by
  obtain ⟨-, -, ml, -, -, e, -⟩ := h1 γ h
  have sf : SFinite (diskQuotient γ) := by
    rw [P105.diskQuotient_eq h]; infer_instance
  rw [← e]
  refine (ae_map_iff measurable_act.aemeasurable (ml hN).compl).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with q hq hq'
  exact hq (hp _ q.2 (lift_tra γ q.2 q.1 ▸ hq'))

theorem ae_strip_good (h1 : U4_4_strip) (h : Subcritical γ) {B : Set HField} (hB : Nice γ B) :
    ∀ᵐ l ∂sigmaD γ, ofStrip γ (liftField l) ∈ B := by
  have mN : MeasurableSet {k : S04.StripField | ofStrip γ k ∉ B} := P91.measurable_ofStrip γ hB.meas.compl
  have := lift_full h1 h mN (fun k v hk hk' => hk ((good_tra hB k v).2 hk')) (quotient_null h mN fun s => by
    unfold P110.stripLaw
    rw [Measure.map_apply (P110.measurable_field γ s) mN]
    exact ae_iff.1 (hB.full s))
  filter_upwards [this] with l hl using not_not.1 hl

theorem exists_zone (h1 : U4_4_strip) (h : Subcritical γ) {B : Set HField} (hB : Nice γ B) : ∃ T E, Zone γ B T E := by
  obtain ⟨-, sD, ml, tr, -⟩ := h1 γ h
  set ν : Measure S04.StripField := (sigmaD γ).map liftField with hν
  -- a Borel gauge window
  obtain ⟨E, mE, hE⟩ : ∃ E : Set S04.StripField, MeasurableSet E ∧ E =ᵐ[ν] {h | fieldGauge h ∈ Ico 0 1} :=
    let ⟨T, _, m, e⟩ := NullMeasurableSet.exists_measurable_superset_ae_eq
      ((P101.aemeasurable_gauge ν).nullMeasurable measurableSet_Ico)
    ⟨T, m, e⟩
  have hE' : ∀ᵐ x ∂ν, x ∈ E ↔ fieldGauge x ∈ Ico (0 : ℝ) 1 := by filter_upwards [hE] with x hx using iff_of_eq hx
  have hg : ∀ᵐ l ∂sigmaD γ, (liftField l ∈ E ↔ fieldGauge (liftField l) ∈ Ico (0 : ℝ) 1) := (ae_map_any ml).1 hE'
  have all : ∀ᵐ x ∂ν, P110.Nice x ∧ ofStrip γ x ∈ B ∧ (x ∈ E ↔ fieldGauge x ∈ Ico (0 : ℝ) 1) :=
    (ae_map_any ml).2 ((ae_strip_nice h).and ((ae_strip_good h1 h hB).and hg))
  obtain ⟨S, hS, mS, hS1⟩ := ae_iff_exists_measurableSet_conull all
  have mJ : MeasurableSet {q : S04.StripField × ℝ | tra γ q.2 q.1 ∈ Sᶜ} := P110.measurable_tra γ mS.compl
  set f : S04.StripField → ℝ≥0∞ := fun x => volume (Prod.mk x ⁻¹' {q : S04.StripField × ℝ | tra γ q.2 q.1 ∈ Sᶜ}) with hf
  have mf : Measurable f := measurable_measure_prodMk_left mJ
  have hfae : ∀ x, f x = 0 ↔ ∀ᵐ v : ℝ, tra γ v x ∈ S := fun x => by
    rw [ae_iff]; rfl
  have finv : ∀ x v, f (tra γ v x) = f x := fun x v => by
    have e : Prod.mk (tra γ v x) ⁻¹' {q : S04.StripField × ℝ | tra γ q.2 q.1 ∈ Sᶜ} =
        (fun u => u + v) ⁻¹' (Prod.mk x ⁻¹' {q : S04.StripField × ℝ | tra γ q.2 q.1 ∈ Sᶜ}) := by
      ext u
      show tra γ u (tra γ v x) ∈ Sᶜ ↔ tra γ (u + v) x ∈ Sᶜ
      rw [P110.tra_tra]
    simp only [hf]
    rw [e, measure_preimage_add_right]
  have full : ∀ᵐ l ∂sigmaD γ, f (liftField l) = 0 := by
    have hSl : ∀ᵐ l ∂sigmaD γ, liftField l ∈ S := ae_of_ae_map ml.aemeasurable hS1
    have m0 : MeasurableSet {q : Lift × ℝ | liftField (translateLift q.2 q.1) ∈ S} := (ml.comp measurable_act) mS
    have h2 : ∀ᵐ v : ℝ, ∀ᵐ l ∂sigmaD γ, liftField (translateLift v l) ∈ S := ae_of_all _ fun v => by
      have mv : Measurable (translateLift v) := measurable_act.comp (measurable_id.prodMk measurable_const)
      refine ae_of_ae_map (p := fun l => liftField l ∈ S) mv.aemeasurable ?_
      rwa [(tr v).2]
    filter_upwards [(Measure.ae_ae_comm m0).2 h2] with l hl
    refine (hfae _).2 ?_
    filter_upwards [hl] with v hv
    exact lift_tra γ v l ▸ hv
  have ex : ∀ x ∈ {x | f x = 0}, ∃ v, tra γ v x ∈ S := fun x hx => ((hfae x).1 hx).exists
  refine ⟨{x | f x = 0}, E, mf (measurableSet_singleton 0), mE, fun x v => by simp only [mem_ofPred_eq, finv], fun x hx => ?_, fun x hx => ?_,
    full, quot_full h1 h (p := fun x => f x = 0) (fun x v hx => by rwa [finv] at hx) full, hg⟩
  · obtain ⟨v, hv⟩ := ex x hx
    exact (good_tra hB x v).1 (hS _ hv).2.1
  · obtain ⟨v, hv⟩ := ex x hx
    have hn : P110.Nice x := nice_back (hS _ hv).1
    have e : (fun v => E.indicator (1 : S04.StripField → ℝ≥0∞) (tra γ v x)) =ᵐ[volume] (Ioc (fieldGauge x - 1) (fieldGauge x)).indicator 1 := by
      filter_upwards [(hfae x).1 hx] with u hu
      have h3 := (hS _ hu).2.2
      rw [P110.gauge_tra hn] at h3
      have h4 : fieldGauge x - u ∈ Ico (0 : ℝ) 1 ↔ u ∈ Ioc (fieldGauge x - 1) (fieldGauge x) :=
        ⟨fun k => ⟨by linarith [k.2], by linarith [k.1]⟩, fun k => ⟨by linarith [k.2], by linarith [k.1]⟩⟩
      by_cases k : u ∈ Ioc (fieldGauge x - 1) (fieldGauge x)
      · rw [indicator_of_mem k, indicator_of_mem (h3.2 (h4.2 k))]; rfl
      · rw [indicator_of_notMem k, indicator_of_notMem fun k' => k (h4.1 (h3.1 k'))]
    rw [lintegral_congr_ae e, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
    simp

/-- **Invariant functions on the gauge window.** -/
theorem Zone.int (h1 : U4_4_strip) (h : Subcritical γ) {B : Set HField} {T E : Set S04.StripField} (Z : Zone γ B T E)
    {Φ : S04.StripField → ℝ≥0∞} (hΦ : Measurable Φ) (hi : ∀ k v, Φ (tra γ v k) = Φ k) :
    ∫⁻ l, E.indicator 1 (liftField l) * Φ (liftField l) ∂sigmaD γ = ∫⁻ l, Φ (liftField l) ∂diskQuotient γ := by
  obtain ⟨-, -, ml, -, -, e, -⟩ := h1 γ h
  have sf : SFinite (diskQuotient γ) := by rw [P105.diskQuotient_eq h]; infer_instance
  have m1 : Measurable fun x : S04.StripField => E.indicator (1 : S04.StripField → ℝ≥0∞) x := measurable_one.indicator Z.mE
  have m2 : Measurable fun l : Lift => E.indicator 1 (liftField l) * Φ (liftField l) := (m1.comp ml).mul (hΦ.comp ml)
  have m3 : Measurable fun p : Lift × ℝ => E.indicator 1 (liftField (translateLift p.2 p.1)) * Φ (liftField (translateLift p.2 p.1)) :=
    m2.comp measurable_act
  rw [← e, lintegral_map (f := fun l => E.indicator 1 (liftField l) * Φ (liftField l)) m2 measurable_act,
    lintegral_prod _ m3.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Z.quot] with l hl
  simp only [lift_tra γ, hi]
  have m4 : Measurable fun v => E.indicator (1 : S04.StripField → ℝ≥0∞) (tra γ v (liftField l)) :=
    m1.comp ((P110.measurable_tra γ).comp measurable_prodMk_left)
  rw [lintegral_mul_const _ m4, Z.one _ hl, one_mul]

end CriticalFK.P100
#print axioms CriticalFK.P100.exists_zone
#print axioms CriticalFK.P100.Zone.int
