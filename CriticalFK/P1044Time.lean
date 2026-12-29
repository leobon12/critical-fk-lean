import CriticalFK.P229Joint
import CriticalFK.P229Laws
import CriticalFK.P470Kern
import CriticalFK.P474Families
import CriticalFK.P933ForkData

/-! P1044, part 2: almost surely, at almost every quantum time before the end, the field of the remaining disk is fine. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1044
open S05 S07 P933
open S04 (DiskAut autMap)
open MoT.Anc6 (ofStrip)
open LQGMetric (pairJ)
open P100 (state)

/-- The test "the field lies in `A`". -/
def fieldTest (A : Set HField) (d : MarkedD) : ℝ≥0∞ := if ofStrip 2 d.1.1.1 ∈ A then 0 else 1

theorem measurable_fieldTest {A : Set HField} (hA : MeasurableSet A) : Measurable (fieldTest A) := by
  have hm : Measurable fun d : MarkedD => d.1.1.1 := measurable_fst.fst.fst
  exact Measurable.ite (((P91.measurable_ofStrip 2).comp hm) hA) measurable_const measurable_const

theorem fieldTest_zero {A : Set HField} {d : MarkedD} : fieldTest A d = 0 ↔ ofStrip 2 d.1.1.1 ∈ A := by
  unfold fieldTest; split_ifs with h <;> simp [h]

theorem fieldTest_le (A : Set HField) (d : MarkedD) : fieldTest A d ≤ 1 := by
  unfold fieldTest; split_ifs <;> simp

theorem fieldTest_invariant {A : Set HField} (hAi : ∀ g : DiskAut, ∀ k ∈ A, P88.moved 2 g k ∈ A) :
    MarkInvariant 2 (fieldTest A) := by
  intro d d' f _ _ hf hc hs _ _
  obtain ⟨g, hg⟩ := P104.exists_aut hf hc
  have hEq : EqOn f (autMap g) (points dWin) := fun z hz => hg (Metric.ball_subset_closedBall (P104.ptsD ▸ hz))
  unfold markedSurface Srf.pull at hs
  injection hs with _ e2 e3
  have h1 : unitField 2 d'.1.1 = chg 2 dWin (autMap g) (unitField 2 d.1.1) := by
    rw [e2]; exact S03S2.chg_congr' 2 hEq _
  have h2 := P100.moved_unit 2 g h1
  have h3 : ofStrip 2 d'.1.1.1 ∈ A ↔ ofStrip 2 d.1.1.1 ∈ A := by
    rw [h2]
    refine ⟨fun h => ?_, fun h => hAi g _ h⟩
    rw [← P104.moved_one (ofStrip 2 d.1.1.1) g]; exact hAi _ _ h
  unfold fieldTest
  simp only [h3]

theorem half_eq (D : S04.DiskState) : P229.halfField D = ofStrip 2 D.1 := (P100.read_unit 2 D).symm

/-- On the law of the cut. -/
theorem cut_rest (h : S44.P5_3) {z : Split} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂S44.cutLaw z, ∀ᵐ s : ℝ, (s.toNNReal : ℝ≥0∞) < duration 2 p.1 p.2 →
      P470.Fine (ofStrip 2 (state 2 p.1 p.2 (completeAt 2 p.1 p.2 s.toNNReal)).1.1.1) := by
  obtain ⟨A, hAm, hAF, hAi, hA⟩ := P470.exists_fine
  obtain ⟨hr, hl, -⟩ := P474.cuttingLaw h hz
  have := P474.cut_prob hz
  have := P474.marked_prob hz
  have := S44.critLaw_prob
  have hb : AEMeasurable (fun p => branchPath (cutReadout 2 p)) (S44.cutLaw z) := hr.2.1.comp_aemeasurable hr.1
  have hX : AEMeasurable (fun p => (cutReadout 2 p).exploration) (S44.cutLaw z) :=
    P231.measurable_explore.comp_aemeasurable hr.1
  have hc := (P229.cornerLaw_spec hz).2.2.1
  rw [← hl.2.1] at hc
  have hpos : ∀ t : ℝ≥0, ∀ᵐ p ∂S44.cutLaw z,
      (Survives (cutReadout 2 p).exploration t → (cutReadout 2 p).exploration.lengths.val t ∈ F04.positiveQuadrant) ∧
      ((cutReadout 2 p).exploration.lengths.val t ∈ F04.positiveQuadrant → Survives (cutReadout 2 p).exploration t) := by
    intro t
    filter_upwards [ae_of_ae_map hb hc] with p h1
    refine ⟨h1.2.2.2.1 t, fun h => ?_⟩
    by_contra hn
    have h2 := h1.2.2.2.2 t (not_lt.1 hn)
    change (cutReadout 2 p).exploration.lengths.val t = 0 at h2
    rw [h2] at h
    exact lt_irrefl _ h.1
  have hfix : ∀ t : ℝ≥0, ∀ᵐ p ∂S44.cutLaw z, Survives (cutReadout 2 p).exploration t →
      P229.tail (cutReadout 2 p).exploration t ∈ pairJ hWin '' A := by
    intro t
    have h1 := P231.ae_post_test hr.1 hl.2.2.2.2 t ((hpos t).mono fun p hp => hp.2)
      (measurable_fieldTest hAm) (fieldTest_invariant hAi) (fieldTest_le A) fun y hy => by
        rw [lintegral_congr_ae ((P470.parent_ae hAm hAF hA hy).mono fun d hd => fieldTest_zero.2 hd.mem), lintegral_zero]
    filter_upwards [h1, hpos t] with p a b hs
    have h2 := a (b.1 hs)
    have hs' : (t : ℝ≥0∞) < duration 2 p.1 p.2 := hs
    change postValue (pinchRun 2 p.1 p.2) t _ = 0 at h2
    rw [P104.post_elim, P229.remaining_eq t hs'] at h2
    have h3 : ofStrip 2 (state 2 p.1 p.2 (completeAt 2 p.1 p.2 t)).1.1.1 ∈ A := fieldTest_zero.1 h2
    change P229.tail (pinchRun 2 p.1 p.2) t ∈ _
    rw [P229.tail_eq hs', half_eq]
    exact mem_image_of_mem _ h3
  have hfst : ∀ᵐ p ∂S44.cutLaw z, P112.Marks p.1 ∧ P106.Gen p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (P474.ae_marked hz)).and
      (Measure.quasiMeasurePreserving_snd.ae (S44.critLaw_gen (P474.critMap_exists_of h)))
  have hae := P229.ae_times hX ((LQGMetric.measurableEmbedding_pairJ hWin).measurableSet_image.2 hAm)
    (hfst.mono fun p hp t hs => P229.tail_tendsto hp.1 hp.2 hs) hfix
  filter_upwards [hae] with p hp
  filter_upwards [hp] with s h1 hs
  have h2 := h1 hs
  change P229.tail (pinchRun 2 p.1 p.2) s.toNNReal ∈ _ at h2
  rw [P229.tail_eq hs, half_eq] at h2
  obtain ⟨k, hk, e⟩ := h2
  rw [← (LQGMetric.measurableEmbedding_pairJ hWin).injective e]
  exact hAF k hk

/-- The remaining disk is fine at almost every time before the end. -/
def FineRest (d : MarkedD) (g : Geometry) : Prop :=
  ∀ᵐ s : ℝ, (s.toNNReal : ℝ≥0∞) < duration 2 d g → P470.Fine (ofStrip 2 (state 2 d g (completeAt 2 d g s.toNNReal)).1.1.1)

theorem signed_rest (H : S44.Q13_transport) (h : S44.P5_3) {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, FineRest w.1 (inputGeometry c w) := by
  have h1 := cut_rest h hz
  rw [← (H.2.2 z hz c).2] at h1
  exact ae_of_ae_map (H.2.2 z hz c).1 h1

theorem redirect_rest (H : S44.Q13_transport) (h : S44.P5_3) {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) (u : ℝ) (hu : 0 < u) (huz : u < coordinate a z) :
    ∀ᵐ w ∂signedInputLaw z c, FineRest (redirectDisk z a u w) (redirectGeometry z c a u w) := by
  have hv := sideLabel_mem hz hu huz
  have hs := add_pos hz.1 hz.2
  have K := signed_rest H h (z := ((z.1 + z.2) * S44.sideLabel z a u, (z.1 + z.2) * (1 - S44.sideLabel z a u)))
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩ c
  rw [← P474.remark_split hz c] at K
  exact ae_of_ae_map (P474.measurable_remark _).aemeasurable K

end CriticalFK.P1044
