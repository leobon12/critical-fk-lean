import CriticalFK.P475Nice
import CriticalFK.P475Past
import CriticalFK.P475OATest

/-! P475: **the remaining disk of a critical cut is regular** at almost every time, and at every time which is read from the length path and for
which the law of the remaining disk is known. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular)
open S44 (levelLaw critLaw signedSample cutLaw cutMix SplitLaw)
open P231 (mv gm)
open P463 (Smp)

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D} [IsFiniteMeasure μ]

theorem meas_quad : MeasurableSet F04.positiveQuadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)

/-- A record with a given length path. -/
def lenRec (z : LengthPath) : E := ⟨emptyGeometry, z, 0, fun _ => none, fun _ => none⟩

theorem meas_lenRec : Measurable lenRec := by
  refine measurable_comap_iff.2 ?_
  have h : Measurable fun z : LengthPath => (emptyGeometry, z, (0 : ℝ≥0∞), (fun _ => none : ℝ≥0 → Option (Component S05.D)), (fun _ => none : Offspring S05.D)) :=
    measurable_const.prodMk (measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))
  exact h

/-- Events of the lengths are measurable for a readout with measurable lengths. -/
theorem Pst.null {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → E}
    (hm : AEMeasurable (fun ω => (X ω).lengths) ν) {A : Set E} (hA : MeasurableSet[past] A) : NullMeasurableSet (X ⁻¹' A) ν := by
  have mA : MeasurableSet (lenRec ⁻¹' A) := meas_lenRec (H.le _ hA)
  have h := hm.nullMeasurableSet_preimage mA
  convert h using 1
  ext ω
  exact H.event _ hA _ _ rfl

/-- The value 0 for critical disks is the value 0 for the remaining disk. -/
theorem post_zero {ν : Measure Cs} (hm : AEMeasurable (fun p => (cutReadout 2 p).exploration.lengths) ν)
    (hc : ∀ᵐ p ∂ν, CornerRegular (branchPath (cutReadout 2 p))) {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past)
    (hf : MarkedFactorizationOn 2 ν (fun p => (cutReadout 2 p).exploration) τ past) {F : MarkedD → ℝ≥0∞} (mF : Measurable F) (hF : MarkInvariant 2 F)
    (h1 : ∀ d, F d ≤ 1) (h0 : ∀ z ∈ F04.positiveQuadrant, ∫⁻ d, F d ∂J 2 z = 0) :
    ∫⁻ p, postV F p.1 p.2 (τ (cutReadout 2 p).exploration) ∂ν = 0 := by
  let A : Set E := {e | e.lengths.val (τ e) ∈ F04.positiveQuadrant}
  have hs : ∀ᵐ p ∂ν, (cutReadout 2 p).exploration ∈ A ↔ Survives (cutReadout 2 p).exploration (τ (cutReadout 2 p).exploration) :=
    hc.mono fun ω h => P231.regular_iff h _
  have h := hf 0 (fun _ i => i.elim0) (@measurable_const _ _ _ past _) (fun _ i => i.elim0) F mF hF h1 (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) A (H.val _ meas_quad) (hs.mono fun ω hω hA => ⟨hω.1 hA, fun i => i.elim0⟩)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  have hA : NullMeasurableSet ((fun p => (cutReadout 2 p).exploration) ⁻¹' A) ν := H.null hm (H.val _ meas_quad)
  have e1 : ∫⁻ p in (fun p => (cutReadout 2 p).exploration) ⁻¹' A,
      (∫⁻ d, F d ∂J 2 ((cutReadout 2 p).exploration.lengths.val (τ (cutReadout 2 p).exploration))) ∂ν = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_iff'₀ hA).2 (ae_of_all _ fun ω hω => h0 _ hω)), lintegral_zero]
  rw [e1, ← lintegral_indicator₀ hA] at h
  rw [← h]
  refine lintegral_congr_ae (hs.mono fun p hp => ?_)
  show postV F p.1 p.2 (τ (cutReadout 2 p).exploration) = _
  by_cases hi : (cutReadout 2 p).exploration ∈ A
  · rw [indicator_of_mem (s := (fun p => (cutReadout 2 p).exploration) ⁻¹' A) hi]
    exact (postV_eq F p.1 p.2 _).symm
  · rw [indicator_of_notMem (s := (fun p => (cutReadout 2 p).exploration) ⁻¹' A) hi]
    exact ite_eq_right fun hl => hi (hp.2 hl)

/-- The first marginal of the critical disks with two marks. -/
theorem J_first {z : Split} {T : S05.D → ℝ≥0∞} (mT : Measurable T) :
    ∫⁻ d, T d.1 ∂J 2 z = ∫⁻ d, T d ∂K 2 (total z) :=
  lintegral_map (mT.comp measurable_fst) (P91.measurable_mark _)

/-- A test of the rooted disk is a test of the disk with two marks. -/
theorem mark_of_root {V : Type} {T : S05.D → V} (hT : RootInvariant 2 T) : MarkInvariant 2 fun D : MarkedD => T D.1 := by
  intro d d' f h1 h2 h3 h4 h5 h6 h7
  refine hT _ _ f h1 h2 h3 h4 ?_ h6 h7
  unfold markedSurface Srf.pull at h5
  unfold rootSurface Srf.pull
  rw [Srf.mk.injEq] at h5 ⊢
  refine ⟨h5.1, h5.2.1, funext fun _ => congrFun h5.2.2 0⟩

/-- Regularity of the path of a fixed cut. -/
theorem clock_at (hc : S44.Q17_clock) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂cutLaw z, CornerRegular (branchPath (cutReadout 2 p)) ∧ MatchedJumps (cutReadout 2 p) := by
  have h := hc (Measure.dirac z) ⟨inferInstance, (ae_dirac_iff meas_quad).2 hz⟩
  unfold S44.cutMix at h
  rw [Measure.dirac_bind S44.measurable_cutLaw] at h
  exact h.mono fun p hp => ⟨hp.1, hp.2.2.1⟩

/-- A time read from the length path is a measurable time of the samples. -/
theorem Pst.time_meas {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past) {Y : Type} [MeasurableSpace Y] (R : Smp Y) (h : R.Full 2) :
    Measurable fun y => τ (pinchRun 2 (R.D y) (R.G y)) := by
  have e : (fun y => τ (pinchRun 2 (R.D y) (R.G y))) = fun y => τ (P463.clE (pinchRun 2 (R.D y) (R.G y))) := funext fun y => H.time _ _ rfl
  rw [e]; exact H.meas.comp h.run

theorem Pst.post_ae (he : S44.CritMap_exists) {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past) {F : MarkedD → ℝ≥0∞} (mF : Measurable F)
    {ν : Measure MarkedD} [IsFiniteMeasure ν] (hν : ∀ᵐ d ∂ν, P112.Marks d) :
    AEMeasurable (fun p : Cs => postV F p.1 p.2 (τ (cutReadout 2 p).exploration)) (ν.prod critLaw) :=
  cs_ae he (fun d g => postV F d g (τ (pinchRun 2 d g))) (fun _ _ R h => (post_joint R h.cmp h.dur mF).comp (measurable_id.prodMk (H.time_meas R h))) hν

/-- **At a time of the length past** the remaining disk of a critical cut of random size is regular. -/
theorem mix_post (he : S44.CritMap_exists) (h5 : S44.P5_3) (hc : S44.Q17_clock) (hρ : ∀ᵐ l ∂ρ, 0 < l) {τ : E → ℝ≥0} {past : MeasurableSpace E}
    (H : Pst τ past) (hf : ∀ᵐ q ∂ρ.prod un, MarkedFactorizationOn 2 (cutLaw (sp q)) (fun p => (cutReadout 2 p).exploration) τ past)
    {T : S05.D → ℝ≥0∞} (hT : Tst T) (h0 : ∀ l : ℝ, 0 < l → ∀ᵐ d ∂S05.K 2 l, T d = 0) :
    ∀ᵐ p ∂(mkd (ρ.bind (S05.K 2))).prod critLaw, postV (fun D => T D.1) p.1 p.2 (τ (cutReadout 2 p).exploration) = 0 := by
  have mk0 := mkd_marks (ae_OK_bind hρ)
  have hm := H.post_ae he (F := fun D => T D.1) (hT.meas.comp measurable_fst) mk0
  refine (lintegral_eq_zero_iff' hm).1 ?_
  rw [mix_lint hρ hm]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hf, mix_ae hρ] with q hq hp
  obtain ⟨p1, p2, p3⟩ := hp
  have z0 : sp q ∈ F04.positiveQuadrant := ⟨mul_pos p1 p2, mul_pos p1 (by linarith)⟩
  have hM := (h5 q.1 q.2 p1 p2 p3).1.1
  refine post_zero ((P114.measurable_lengths.comp P231.measurable_explore).comp_aemeasurable hM) ((clock_at hc z0).mono fun _ h => h.1) H hq
    (hT.meas.comp measurable_fst) (mark_of_root hT.inv) (fun d => hT.le _) fun z hz => ?_
  rw [J_first hT.meas]
  exact (lintegral_congr_ae (h0 _ (add_pos hz.1 hz.2))).trans lintegral_zero

/-- The same at almost every time together. -/
theorem mix_rest (he : S44.CritMap_exists) (h5 : S44.P5_3) (hc : S44.Q17_clock) (hρ : ∀ᵐ l ∂ρ, 0 < l)
    {T : S05.D → ℝ≥0∞} (hT : Tst T) (h0 : ∀ l : ℝ, 0 < l → ∀ᵐ d ∂S05.K 2 l, T d = 0) :
    ∀ᵐ p ∂(mkd (ρ.bind (S05.K 2))).prod critLaw, ∀ᵐ t : ℝ, 0 < t → postV (fun D => T D.1) p.1 p.2 t.toNNReal = 0 := by
  have := S44.critLaw_prob
  let m : Measure ℝ≥0 := (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal
  have mk0 := mkd_marks (ae_OK_bind hρ)
  have hm := cs_joint he (fun d g t => postV (fun D => T D.1) d g t) (fun _ _ R a b => post_joint R a b (hT.meas.comp measurable_fst)) mk0 m
  have h1 : ∫⁻ q, postV (fun D => T D.1) q.1.1 q.1.2 q.2 ∂((mkd (ρ.bind (S05.K 2))).prod critLaw).prod m = 0 := by
    rw [lintegral_prod_symm _ hm]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    refine (lintegral_congr_ae (mix_post he h5 hc hρ (pst_const t) ?_ hT h0)).trans lintegral_zero
    filter_upwards [mix_ae hρ] with q hq
    exact (h5 q.1 q.2 hq.1 hq.2.1 hq.2.2).2.1.2.2.2.2.1 t
  have h2 := Measure.ae_ae_of_ae_prod ((lintegral_eq_zero_iff' hm).1 h1)
  filter_upwards [h2] with p hp
  exact (ae_restrict_iff' measurableSet_Ioi).1 (ae_of_ae_map measurable_real_toNNReal.aemeasurable hp)

end CriticalFK.P475
