import CriticalFK.P291Inv
import CriticalFK.P281Height
import CriticalFK.P87Critical
import CriticalFK.P90Units
import CriticalFK.P94Convergence
import MoT.S12NC

/-! P291, part 3: the critical area of a bead. The property `CriticalGood` of P47 passes through every chart, with the rule for the
measure. Total area of `D_2`. A random curve which hits no fixed point has no area, and its contacts have no length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41

variable {U V : Window}

/-- **The rule of the critical area for a chart.** -/
theorem ag_chart {f : ℂ → ℂ} (hf : Conf f V U) {h : Fld U} (H : P47.CriticalGood h) :
    P47.CriticalGood (chg 2 V f h) ∧
      ∀ B ⊆ points V, MeasurableSet B → S01.criticalChaos (chg 2 V f h) B = S01.criticalChaos h (f '' B) := by
  have hi := P87.source_inj hf
  have hq : ∀ q η : ℝ, S04.chargedField (V := V) q f (fun _ => 0) h =
      chg η V f h + regular V (fun z => (q - Q η) * Real.log ‖deriv f z‖ + 0) := fun q η => P87.charged_eq hf η q continuousOn_const h
  have q2 : Q 2 = 2 := by unfold Q QuantumZipper.Qc; norm_num
  have h2 : S04.chargedField (V := V) 2 f (fun _ => 0) h = chg 2 V f h := by
    have h0 : regular V (fun z => (2 - Q 2) * Real.log ‖deriv f z‖ + 0) = 0 := by
      rw [q2]; simp only [sub_self, zero_mul, add_zero]
      exact reg_zero V
    rw [hq 2 2, h0, add_zero]
  set a : ℕ → ℝ := fun n => S01.nearParameter (S01.chaosSubsequence n)
  have ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2 := fun n => P47.nearParameter_mem _
  have hb n : S01.normalizedChaos (a n) (chg 2 V f h) = (P87.pull (points V) f (S04.sourceInverse V f)
      (S01.normalizedChaos (a n) h)).withDensity (fun z => ENNReal.ofReal
        (Real.exp (a n * (2 - Q (a n)) * Real.log ‖deriv f z‖))) := by
    rw [← h2]; exact P87.bulk_step (ha n) (H.2.2 n) hf hi.left _
  have hloc n := (P47.normalizedChaos_local (ha n).2 h).2
  have hV := P87.vague_weight hi.openV (fun n => P87.pull_off hi.openV _) (fun n K hK hKI => hi.pull_finite (hloc n) hK hKI)
    (hi.vg ((P47.chaosSequenceLimit_iff_vague _ _ _).1 H.1)) (P87.residual_tendsto (P47.nearParameter_tendsto.comp
        P47.chaosSubsequence_strictMono.tendsto_atTop)) (P87.conf_log_cont hf)
  have hV' : S03A2.Vg (points V) (fun n => S01.normalizedChaos (a n) (chg 2 V f h))
      (P87.pull (points V) f (S04.sourceInverse V f) (S01.criticalChaos h)) := by
    simp only [hb]; exact hV
  have hS := (P47.chaosSequenceLimit_iff_vague S01.chaosSubsequence (chg 2 V f h) _).2 hV'
  have e := P47.criticalChaos_eq hS
  have hr : ∀ B ⊆ points V, MeasurableSet B → S01.criticalChaos (chg 2 V f h) B = S01.criticalChaos h (f '' B) := fun B hB hBm => by
    rw [e, hi.pull_apply _ hBm hB]
  have hloc' := P53.criticalChaos_localMeasure (chg 2 V f h)
  refine ⟨⟨by rw [e]; exact hS, ⟨hloc', fun z => ?_, fun W hW hWV hn => ?_⟩, fun n => ?_⟩, hr⟩
  · by_cases hz : z ∈ points V
    · rw [hr _ (singleton_subset_iff.2 hz) (measurableSet_singleton z), image_singleton]; exact H.2.1.2.1 _
    · exact measure_mono_null (singleton_subset_iff.2 hz) hloc'.1
  · rw [hr _ hWV hW.measurableSet]
    refine H.2.1.2.2 _ ?_ ((image_mono hWV).trans hi.maps.image_subset) (hn.image _)
    have e1 : f '' W = f '' points V ∩ S04.sourceInverse V f ⁻¹' W := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem f (hWV hx), by rw [mem_preimage, hi.left x (hWV hx)]; exact hx⟩
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [mem_preimage, hi.left x hx] at hy
        exact mem_image_of_mem f hy
    rw [e1]; exact hi.contI.isOpen_inter_preimage hi.openI hW
  · rw [← h2, hq 2 (a n)]
    exact (S03A2M.area_add (ha n) (S03A4.area_chart (ha n) (H.2.2 n) hf).1
      ((continuousOn_const.mul (P87.conf_log_cont hf)).add continuousOn_const)).1

theorem ag_dil {h : HField} {a : ℝ} (ha : 0 < a) : P47.CriticalGood (chg 2 hWin (mulChart a) h) ↔ P47.CriticalGood h := by
  refine ⟨fun H => ?_, fun H => (ag_chart (conf_mul_half ha) H).1⟩
  have := (ag_chart (conf_mul_half (inv_pos.2 ha)) H).1
  rwa [dil_inv ha] at this

theorem ag_shift {h : HField} {c : ℝ} : P47.CriticalGood (IGBlueprint.shift h c) ↔ P47.CriticalGood h := by
  have key : ∀ (h : HField) (c : ℝ), P47.CriticalGood h → P47.CriticalGood (IGBlueprint.shift h c) := fun h c H =>
    P47.criticalGood_add H (u := fun _ => c) continuousOn_const
  refine ⟨fun H => ?_, key h c⟩
  have := key _ (-c) H
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

theorem ag_shape (W : ℝ) : ∀ᵐ ω ∂noise, P47.CriticalGood (beadShape 2 W ω) := by
  have : IsProbabilityMeasure (noise.map (beadShape 2 W)) := (Measure.isProbabilityMeasure_map_iff (aem_shape W)).2 inferInstance
  have q' : Measure.QuasiMeasurePreserving (Prod.snd : TwoSided × HField → HField) noise (gaussField hWin latH) :=
    Measure.quasiMeasurePreserving_snd
  refine ae_of_ae_map (aem_shape W) (P47.criticalGood_locGFF P94.E2_1_proved ?_)
  refine (S03S2.half_rad 2 (P := noise) q'.measurable.aemeasurable q'.absolutelyContinuous
    (X := fun p x => 0 + hat 2 (wedgeDrift 2 W) p.1 x) (fun x => ?_) ?_).1
  · exact measurable_const.add ((measurable_hat 2 _).comp (measurable_fst.prodMk measurable_const))
  · filter_upwards [SRO3.ae_good_sample latH] with p hp
    exact continuous_const.add (SRO3.hat_good zero_le_two _ hp).1

theorem area_two (h : Fld U) : S41.area 2 h = S01.criticalChaos h := by unfold S41.area; rw [ite_eq_left rfl]

/-- All properties of one bead which are used, for the beads of every weight. -/
structure Fine (h : HField) : Prop where
  nice : Nice h
  ag : P47.CriticalGood h

theorem fine_shape (W : ℝ) : ∀ᵐ ω ∂noise, Fine (beadShape 2 W ω) := by
  filter_upwards [nice_shape W, ag_shape W] with ω h1 h2 using ⟨h1, h2⟩

/-- **The invariant Borel set** of fine beads of weight `W`. -/
theorem exists_fine (W : ℝ) : ∃ G : Set HField, MeasurableSet G ∧ (∀ h ∈ G, Fine h) ∧ (∀ᵐ h ∂beadLaw 2 W, h ∈ G) ∧
    (∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) ∧ ∀ c h, IGBlueprint.shift h c ∈ G ↔ h ∈ G :=
  exists_bead (fun _ ha _ => ⟨fun H => ⟨(nice_dil ha).1 H.1, (ag_dil ha).1 H.2⟩, fun H => ⟨(nice_dil ha).2 H.1, (ag_dil ha).2 H.2⟩⟩)
    (fun _ _ => ⟨fun H => ⟨nice_shift.1 H.1, ag_shift.1 H.2⟩, fun H => ⟨nice_shift.2 H.1, ag_shift.2 H.2⟩⟩) W (fine_shape W)

/-! ## Total area and total length of `D_2` -/

theorem chaos_shift {h : HField} (H : P47.CriticalGood h) (c : ℝ) :
    S01.criticalChaos (IGBlueprint.shift h c) univ = ENNReal.ofReal (Real.exp (2 * c)) * S01.criticalChaos h univ := by
  have e := P47.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2.2 (u := fun _ => c) continuousOn_const)
  show S01.criticalChaos (h + regular hWin fun _ => c) univ = _
  rw [e, withDensity_apply _ MeasurableSet.univ, lintegral_const, Measure.restrict_apply_univ]

/-- The total area of `D_2` is positive and finite. -/
theorem area_fin : ∀ᵐ h ∂D2, 0 < S41.area 2 h univ ∧ S41.area 2 h univ < ⊤ := by
  have hG : MeasurableSet {h : HField | 0 < S01.criticalChaos h univ ∧ S01.criticalChaos h univ < ⊤} := by
    have m : Measurable fun h : HField => S01.criticalChaos h univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos hWin)
    exact (measurableSet_lt measurable_const m).inter (measurableSet_lt m measurable_const)
  simp only [area_two]
  refine (ae_map_iff (aemeasurable_beadOf 2 2) hG).2 ?_
  have h1 : ∀ᵐ ω ∂noise, 0 < S01.criticalChaos (beadShape 2 2 ω) univ ∧ S01.criticalChaos (beadShape 2 2 ω) univ < ⊤ := by
    filter_upwards [((P281.lim_of P149.local_chaos).2.1 2 (Or.inr rfl)).2.2, P281.strip_shape_two, ag_shape 2] with ω h1 h2 h3
    have h4 : MoT.Anc6.toStrip 2 (beadShape 2 2 ω) = S04.stripShape 2 ω := by rw [← h2]; exact S06P9.toStrip_ofStrip 2 _
    have h5 : S01.criticalChaos (S04.stripShape 2 ω) univ = S01.criticalChaos (beadShape 2 2 ω) univ := by
      have key : ∀ {W : Window} (k : Fld W), S01.criticalChaos k univ = S01.criticalChaos k (points W) := fun {W} k => by
        refine le_antisymm ?_ (measure_mono (subset_univ _))
        rw [← union_compl_self (points W)]
        refine (measure_union_le _ _).trans ?_
        rw [(P53.criticalChaos_localMeasure k).1, add_zero]
      rw [key, key, ← h4, ← P90.image_exp]
      exact (ag_chart S06O2.conf_exp h3).2 _ Subset.rfl quantumStrip.isOpen.measurableSet
    have h6 : S04.shapeArea 2 ω = S01.criticalChaos (S04.stripShape 2 ω) univ := by
      unfold S04.shapeArea S04.stripArea; rw [ite_eq_left rfl]
    rw [← h5, ← h6]
    exact ⟨h1.1, h1.2.1⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := noise) (ν := S41.heightLaw (wedgeDrift 2 2))).ae
    (h1.and ((ae_shift 2).and (ag_shape 2)))] with q hq
  have h2 := hq.2.1 q.2
  show 0 < S01.criticalChaos (beadOf 2 (wedgeDrift 2 2) 2 (q.1, q.2)) univ ∧ S01.criticalChaos (beadOf 2 (wedgeDrift 2 2) 2 (q.1, q.2)) univ < ⊤
  rw [h2, chaos_shift hq.2.2]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hq.1.1.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq.1.2⟩

/-! ## The curve -/

/-- **A random curve which hits no fixed point** has no area, and its contacts with the line have no length. -/
theorem curve_null {M : Measure HField} [SFinite M] {ν : Measure Curve} [SFinite ν] (h1 : ∀ z ∈ H, ∀ᵐ c ∂ν, z ∉ c.finiteTrace)
    (h2 : ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂ν, x ∉ c.realTrace) :
    ∀ᵐ p ∂M.prod ν, S01.criticalChaos p.1 p.2.finiteTrace = 0 ∧ cr p.1 p.2.realTrace = 0 := by
  have l1 : ∀ h : HField, S12N.Loc (points hWin) (S01.criticalChaos h) := fun h => P53.criticalChaos_localMeasure h
  have l2 : ∀ h : HField, S12N.Loc ({0}ᶜ : Set ℝ) (cr h) := fun h => P88.critical_fin (U := hWin) {0}ᶜ h
  have m : MeasurableSet {p : HField × Curve | S01.criticalChaos p.1 p.2.finiteTrace = 0 ∧ cr p.1 p.2.realTrace = 0} :=
    (S12N.measurableSet_null hWin.isOpen (P47.measurable_criticalChaos hWin) l1 Lib.N35_4FinCho.measurableSet_finite).inter
      (S12N.measurableSet_null isOpen_compl_singleton (P88.measurable_boundaryCritical flat) l2 S12N.meas_real)
  refine (Measure.ae_prod_iff_ae_ae m).2 (Eventually.of_forall fun h => ?_)
  filter_upwards [S12N.null_of_points hWin.isOpen (l1 h) Lib.N35_4FinCho.measurableSet_finite h1,
    S12N.null_of_points isOpen_compl_singleton (l2 h) S12N.meas_real h2] with c h3 h4 using ⟨h3, h4⟩

/-- The lines at `κ = 4` hit no fixed point. -/
theorem line_miss {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    (∀ z ∈ H, ∀ᵐ c ∂adjLaw 4 l r, z ∉ c.finiteTrace) ∧ ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂adjLaw 4 l r, x ∉ c.realTrace := by
  have hw := Lib.N7_1.legal_adj hl hr
  refine ⟨fun z hz => ?_, fun x hx => Lib.N14_2.ordinary_polar ⟨by norm_num, le_rfl⟩ hw hx⟩
  exact Lib.N35_4FinCho.ae_notMem_chordal (by norm_num) (by norm_num) hw.1 (ne_of_gt (show 0 < z.im from hz))

end CriticalFK.P291
