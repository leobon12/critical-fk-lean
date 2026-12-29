import CriticalFK.P470Kern
import CriticalFK.P470Corr
import CriticalFK.P601RootGeometry

/-! P470, part 24: a test of a disk with source and target, read as a test of the disk with its source and the label of the target. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P470
open MoT.Anc6 (ofStrip)
open S04 (DiskAut autMap boundaryLabel CircleLength boundaryCircle initialArc turn DiskState)
open S05 (MarkedD Split positiveSplits total RootInvariant MarkInvariant K J)
open P104 (ctest testF GoodD canonD area jInt)
open LQGMetric (CoordJ)

/-- The disk has a source on the circle and a boundary measure with labels. -/
def RootG (S : S05.D) : Prop :=
  ‖S.2‖ = 1 ∧ 0 < ((S.1.2.2 : Measure ℂ) univ).toReal ∧ CircleLength S.1.2.2 ((S.1.2.2 : Measure ℂ) univ).toReal

theorem measurableSet_circ : MeasurableSet {ν : FiniteMeasure ℂ | CircleLength ν ((ν : Measure ℂ) univ).toReal} := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  have hm : ∀ B : Set ℂ, MeasurableSet B → Measurable fun ν : FiniteMeasure ℂ => (ν : Measure ℂ) B := fun B hB =>
    (Measure.measurable_coe hB).comp measurable_subtype_coe
  have e : {ν : FiniteMeasure ℂ | CircleLength ν ((ν : Measure ℂ) univ).toReal} = {ν : FiniteMeasure ℂ | (ν : Measure ℂ) boundaryCircleᶜ = 0} ∩
      ({ν : FiniteMeasure ℂ | ∫⁻ z, (ν : Measure ℂ) {z} ∂P91.lenKer ν = 0} ∩
        ⋂ b ∈ {b ∈ TopologicalSpace.countableBasis ℂ | (b ∩ boundaryCircle).Nonempty}, {ν : FiniteMeasure ℂ | 0 < (ν : Measure ℂ) b}) := by
    ext ν
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, CircleLength, P91.noAtom_iff]
    refine and_congr_right fun _ => ⟨fun h => ⟨h.2.1, fun b hbb => h.2.2 b (hb.isOpen hbb.1) hbb.2⟩, fun h =>
      ⟨(ENNReal.ofReal_toReal (measure_ne_top _ _)).symm, h.1, fun O hO ⟨z, hz, hzc⟩ => ?_⟩⟩
    obtain ⟨b, hbb, hzb, hbO⟩ := hb.exists_subset_of_mem_open hz hO
    exact (h.2 b ⟨hbb, z, hzb, hzc⟩).trans_le (measure_mono hbO)
  rw [e]
  refine (measurableSet_eq_fun (hm _ P91.measurableSet_circle.compl) measurable_const).inter
      ((measurableSet_eq_fun (Measurable.lintegral_kernel_prod_right' P91.measurable_atom) measurable_const).inter
        (MeasurableSet.biInter ((TopologicalSpace.countable_countableBasis ℂ).mono fun b hb => hb.1) fun b hb' =>
          measurableSet_lt measurable_const (hm _ (hb.isOpen hb'.1).measurableSet)))

theorem measurableSet_rootG : MeasurableSet {S : S05.D | RootG S} := by
  have h1 : Measurable fun S : S05.D => S.1.2.2 := measurable_fst.snd.snd
  refine (measurableSet_eq_fun measurable_snd.norm measurable_const).inter (MeasurableSet.inter ?_ (h1 measurableSet_circ))
  exact measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp h1)).ennreal_toReal

open Classical in
/-- The test of the disk with the target at the label `ρ`. -/
def rootTest (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (ρ : ℝ) (S : S05.D) : ℝ≥0∞ :=
  if RootG S then ctest 2 Φ (S, boundaryLabel S.1.2.2 S.2 ρ) else 0

theorem measurable_rootTest (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (ρ : ℝ) : Measurable (rootTest Φ ρ) := by
  classical
  refine Measurable.ite measurableSet_rootG ((P104.measurable_ctest 2 Φ).comp ?_) measurable_const
  exact measurable_id.prodMk (P91.measurable_label.comp (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk measurable_const)))

theorem rootTest_le (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (ρ : ℝ) (S : S05.D) : rootTest Φ ρ S ≤ nndist Φ 0 := by
  unfold rootTest; split_ifs
  · exact P104.ctest_le 2 Φ _
  · exact zero_le

theorem comap_congr_on {f f' : ℂ → ℂ} {s : Set ℂ} (h : EqOn f f' s) (l : Filter ℂ) : l.comap f ⊓ 𝓟 s = l.comap f' ⊓ 𝓟 s := by
  ext U
  simp only [mem_inf_principal, mem_comap]
  constructor
  · rintro ⟨V, hV, k⟩; exact ⟨V, hV, fun z hz hs => k (show f z ∈ V by rw [h hs]; exact hz) hs⟩
  · rintro ⟨V, hV, k⟩; exact ⟨V, hV, fun z hz hs => k (show f' z ∈ V by rw [← h hs]; exact hz) hs⟩

theorem rootTest_inv (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) {ρ : ℝ} : RootInvariant 2 (rootTest Φ ρ) := by
  intro d d' f s1 s2 hf hc hs ha hl
  obtain ⟨g, hg⟩ := P104.exists_aut hf hc
  have hgm := P88.measurable_autMap g
  have hsup : ∀ᵐ z ∂(d'.1.2.2 : Measure ℂ), z ∈ boundaryCircle := by rw [ae_iff]; exact s2.2
  have hl' : (d'.1.2.2 : Measure ℂ).map (autMap g) = (d.1.2.2 : Measure ℂ) := by
    rw [hl]; exact Measure.map_congr (hsup.mono fun z hz => (hg (mem_closedBall_zero_iff.2 (le_of_eq hz))).symm)
  have hmass : (d.1.2.2 : Measure ℂ) univ = (d'.1.2.2 : Measure ℂ) univ := by
    rw [← hl', Measure.map_apply hgm MeasurableSet.univ, preimage_univ]
  unfold S05.rootSurface Srf.pull at hs
  injection hs with _ e2 e3
  have e3 := congrFun e3 0
  dsimp only at e3
  have hpts : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  have hEq : EqOn f (autMap g) (points dWin) := fun z hz => hg (Metric.ball_subset_closedBall (hpts ▸ hz))
  have hiff : RootG d ↔ RootG d' := by
    have k1 : ‖d.2‖ = 1 ↔ ‖d'.2‖ = 1 := by
      constructor
      · intro h
        obtain ⟨h2, h3⟩ := P104.mark_map hf hc e3 (Or.inl h.le)
        refine le_antisymm h2 (not_lt.1 fun h4 => ?_)
        rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
        have := P88.autMap_lt g h4; rw [← h3, h] at this; exact lt_irrefl _ this
      · intro h
        obtain ⟨h2, h3⟩ := P104.mark_map hf hc e3 (Or.inr h.le)
        rw [h3, hg (mem_closedBall_zero_iff.2 h2)]; exact P88.autMap_circle g h
    unfold RootG
    rw [k1, hmass]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have := circle_map h (P88.autI g)
      rwa [← hl', Measure.map_map (P88.measurable_autMap _) hgm, Measure.map_congr (g := id), Measure.map_id] at this
      exact hsup.mono fun z hz => P88.autI_autMap g (le_of_eq hz)
    · rw [← hl']; exact circle_map h g
  unfold rootTest
  by_cases h : RootG d'
  · have h' := hiff.2 h
    rw [ite_eq_left h, ite_eq_left h']
    obtain ⟨h2, h3⟩ := P104.mark_map hf hc e3 (Or.inr h.1.le)
    rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
    have hlab := P601.label_covariance h.2.1 h.2.2 (by have := h'.2.2; rwa [hmass] at this) g hl' h.1 ρ
    have hn : ‖boundaryLabel (d'.1.2.2 : Measure ℂ) d'.2 ρ‖ = 1 := P91.label_mem _ h.1 _
    refine P104.testF_inv 2 _ _ _ f s1 s2 hf hc ?_ ha hl
    unfold S05.markedSurface Srf.pull
    simp only
    congr 1
    funext i; fin_cases i
    · exact e3
    · show bdryMark dWin (boundaryLabel (d'.1.2.2 : Measure ℂ) d'.2 ρ) = (bdryMark dWin (boundaryLabel (d.1.2.2 : Measure ℂ) d.2 ρ)).comap f ⊓ 𝓟 (points dWin)
      rw [comap_congr_on hEq, h3, ← hlab]
      exact P107.mark_aut g hn.le
  · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h)]

theorem ctest_eq (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) {d : MarkedD} (h : GoodD d) : ctest 2 Φ d = Φ (LQGMetric.pairJ hWin (canonD 2 d)) := by
  unfold ctest testF; rw [ite_eq_left h]

theorem rootTest_eq (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) {S : S05.D} (hS : RootG S) (ρ : ℝ) :
    rootTest Φ ρ S = ctest 2 Φ (S, boundaryLabel S.1.2.2 S.2 ρ) := by unfold rootTest; rw [ite_eq_left hS]

/-- The label moves continuously. -/
theorem rootTest_cont (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) {S : S05.D} (hS : RootG S) (h0 : (S.1.2.1 : Measure ℂ) ≠ 0)
    (h1 : (S.1.2.1 : Measure ℂ) (Metric.ball 0 1)ᶜ = 0) : Continuous fun ρ => rootTest Φ ρ S := by
  have hgd : ∀ ρ, GoodD (S, boundaryLabel S.1.2.2 S.2 ρ) := fun ρ => by
    refine ⟨P91.label_mem _ hS.1 _, ?_, ?_⟩
    · unfold P104.area; exact h1
    · unfold P104.area; exact h0
  refine continuous_iff_continuousAt.2 fun ρ => tendsto_of_seq_tendsto fun u hu => ?_
  have hl : Tendsto (fun n => boundaryLabel (S.1.2.2 : Measure ℂ) S.2 (u n)) atTop (𝓝 (boundaryLabel (S.1.2.2 : Measure ℂ) S.2 ρ)) :=
    ((P91.label_cont hS.2.1 hS.2.2 hS.1).tendsto ρ).comp hu
  have hc : ∀ y : ℂ, canonD 2 (S, y) = P104.canon 2 (S05.unitField 2 S.1) (S.1.2.1 : Measure ℂ) y := fun y => rfl
  have hφ : ∀ φ : HTest, Tendsto (fun n => canonD 2 (S, boundaryLabel S.1.2.2 S.2 (u n)) φ) atTop (𝓝 (canonD 2 (S, boundaryLabel S.1.2.2 S.2 ρ) φ)) := fun φ => by
    simp only [hc]
    exact P104.canon_mark 2 (S05.unitField 2 S.1) h0 h1 (yn := fun n => boundaryLabel (S.1.2.2 : Measure ℂ) S.2 (u n))
      (fun n => P91.label_mem _ hS.1 _) (P91.label_mem _ hS.1 _) hl φ
  have h2 := ENNReal.tendsto_coe.2 ((Φ.continuous.tendsto _).comp (P104.pairJ_tendsto hφ))
  show Tendsto (fun n => rootTest Φ (u n) S) atTop (𝓝 (rootTest Φ ρ S))
  rw [rootTest_eq Φ hS, ctest_eq Φ (hgd ρ)]
  refine h2.congr fun n => ?_
  rw [rootTest_eq Φ hS, ctest_eq Φ (hgd _)]; rfl

/-- A disk with a fine field and a source on the circle. -/
theorem rootG_of {S : S05.D} (h1 : S.1 = S04.diskState 2 S.1.1) (h2 : FineD S.1) (h3 : ‖S.2‖ = 1) :
    RootG S ∧ (S.1.2.1 : Measure ℂ) ≠ 0 ∧ (S.1.2.1 : Measure ℂ) (Metric.ball 0 1)ᶜ = 0 := by
  have hl : (S.1.2.2 : Measure ℂ) = LM (ofStrip 2 S.1.1) := by rw [h1]; exact state_len h2
  have ha : (S.1.2.1 : Measure ℂ) = AM (ofStrip 2 S.1.1) := by rw [h1]; exact state_area h2
  refine ⟨⟨h3, ?_, ?_⟩, ?_, ?_⟩
  · rw [hl]; exact h2.circ.1
  · rw [hl]; exact h2.circ.2
  · rw [ha]; exact AM_ne h2
  · rw [ha]; exact AM_ball _

theorem K_good {s : ℝ} (hs : 0 < s) : ∀ᵐ S ∂K 2 s, S.1 = S04.diskState 2 S.1.1 ∧ FineD S.1 ∧ ‖S.2‖ = 1 := by
  obtain ⟨A, hAm, hAF, -, hA⟩ := exists_fine
  have hz : ((s / 2, s / 2) : Split) ∈ positiveSplits := ⟨half_pos hs, half_pos hs⟩
  have ht : total ((s / 2, s / 2) : Split) = s := add_halves s
  have h := parent_ae hAm hAF hA hz
  have e : (J 2 ((s / 2, s / 2) : Split)).map Prod.fst = K 2 s := by
    show (S04.prescribedTargetLaw 2 (total ((s / 2, s / 2) : Split)) _).map Prod.fst = _
    rw [P91.prescribed_fst, ht]
  rw [← e]
  have hm : Measurable fun d : MarkedD => d.1 := measurable_fst
  -- the statement holds on a measurable set of root disks
  have hB : MeasurableSet {S : S05.D | S.1.2 = (S04.diskState 2 S.1.1).2 ∧ ofStrip 2 S.1.1 ∈ A ∧ ‖S.2‖ = 1} := by
    have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
    have h1 : Measurable fun S : S05.D => S.1.1 := measurable_fst.fst
    refine (measurableSet_eq_fun measurable_fst.snd ((P130.measurable_state 2).comp h1).snd).inter
      (MeasurableSet.inter (((P91.measurable_ofStrip 2).comp h1) hAm) (measurableSet_eq_fun measurable_snd.norm measurable_const))
  have h2 : ∀ᵐ S ∂(J 2 ((s / 2, s / 2) : Split)).map Prod.fst, S ∈ {S : S05.D | S.1.2 = (S04.diskState 2 S.1.1).2 ∧ ofStrip 2 S.1.1 ∈ A ∧ ‖S.2‖ = 1} := by
    refine (ae_map_iff hm.aemeasurable hB).2 (h.mono fun d H => ⟨congrArg Prod.snd H.state, H.mem, H.src⟩)
  exact h2.mono fun S H => ⟨Prod.ext rfl H.1, hAF _ H.2.1, H.2.2⟩

/-- **The law of a cut disk with a label is the law of a parent disk.** -/
theorem K_test (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) {z : Split} (hz : z ∈ positiveSplits) :
    ∫⁻ S, rootTest Φ (z.1 / total z) S ∂K 2 (total z) = jInt 2 (ctest 2 Φ) z := by
  have e : jInt 2 (ctest 2 Φ) z = ∫⁻ S, ctest 2 Φ (S, boundaryLabel S.1.2.2 S.2 (z.1 / total z)) ∂K 2 (total z) :=
    lintegral_map (P104.measurable_ctest 2 Φ) (P91.measurable_mark _)
  rw [e]
  refine lintegral_congr_ae ?_
  filter_upwards [K_good (s := total z) (add_pos hz.1 hz.2)] with S H
  exact rootTest_eq Φ (rootG_of H.1 H.2.1 H.2.2).1 _

end CriticalFK.P470
