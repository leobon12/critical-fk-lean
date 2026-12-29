import CriticalFK.P1030Child
import CriticalFK.P155Right
import CriticalFK.P467Num
import CriticalFK.P165Path

/-! P1030, part 3: almost surely the exploration of every negative child is regular. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1030
open S05 S07 P933
open S44 (levelLaw geo critLaw GoodMarks chordField)

theorem measurable_kid (a : S07.Side) (u : ℝ) (n : ℕ) : Measurable (kid a u n) := by
  have hb : Measurable (branchPath : CriticalBranch → CornerPath) := measurable_branchPath
  have mt : Measurable fun q : PinchDisk S05.D × CriticalBranch => q.1.time :=
    ((measurable_fst.comp measurable_snd).comp (comap_measurable (fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
      c.perimeter, c.root, c.chart, c.prime, c.boundary)))).comp measurable_fst
  have md : Measurable fun q : PinchDisk S05.D × CriticalBranch => q.1.disk :=
    (measurable_fst.comp (comap_measurable (fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
      c.perimeter, c.root, c.chart, c.prime, c.boundary)))).comp measurable_fst
  have mp : Measurable fun q : PinchDisk S05.D × CriticalBranch => (branchPath q.2, q.1.time) :=
    (hb.comp measurable_snd).prodMk mt
  have ml : Measurable fun q : PinchDisk S05.D × CriticalBranch =>
      S44.cutLabel a (sideLeft (branchPath q.2) a q.1.time) (sidePath (branchPath q.2) a q.1.time) u :=
    (measurable_cutLabel a u).comp (((P165.measurable_sideLeft a).comp mp).prodMk ((P165.measurable_sidePath a).comp mp))
  have mf : Measurable fun q : PinchDisk S05.D × CriticalBranch => freshMarked q.1.disk
      (S44.cutLabel a (sideLeft (branchPath q.2) a q.1.time) (sidePath (branchPath q.2) a q.1.time) u) :=
    md.prodMk (P91.measurable_label.comp (md.fst.snd.snd.prodMk (md.snd.prodMk ml)))
  exact P467.meas_elim (P155.meas_offspring n) measurable_const mf

/-- **The exploration of a negative child is regular.** -/
theorem ae_child (H : S44.Q13_transport) (hf : S44.Q13_fresh) (h : S44.P5_3) {z : Split} (hz : z ∈ F04.positiveQuadrant)
    (c : ℝ) (a : S07.Side) (u : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, ∀ n raw, rawCut 2 w.1 (inputGeometry c w) n = some raw → raw.positive = false →
      let ch := pinchChild 2 w.1 (inputGeometry c w) raw
      P112.Marks (childDisk c a u w ch.time ch) → Reg (childGeometry c a u w ch.time ch) := by
  refine ae_all_iff.2 fun n => ?_
  have := P474.marked_prob hz
  have := P475.level_prob c
  have := S44.critLaw_prob
  have hκ := P474.ae_marked hz
  obtain ⟨D⟩ := P475.exists_data (P474.critMap_exists_of h) hκ n
  have ms := P475.sample_meas H c
  have hσ : (signedInputLaw z c).map (S44.signedSample c) = S44.cutLaw z := (H.2.2 z hz c).2
  let K := D.E c c
  have mK : MeasurableSet K := D.mE c c
  let μ := (signedInputLaw z c).restrict (S44.signedSample c ⁻¹' K)
  -- the joint law of the parent and of the field in the child
  have hL : μ.map (fun w => (S44.signedSample c w, D.fld c w)) = (μ.map (S44.signedSample c)).prod (levelLaw c) :=
    P475.past_law H hf (κ := J 2 z) (m := id) measurable_id hκ (by rw [Measure.map_id]) D c c mK (fun q hq => hq)
  -- the marks
  have hR : AEMeasurable (cutReadout 2) (S44.cutLaw z) := (P474.cuttingLaw h hz).1.1
  have hle : μ.map (S44.signedSample c) ≤ S44.cutLaw z := by
    rw [← hσ]; exact Measure.map_mono Measure.restrict_le_self ms
  have hM : AEMeasurable (fun p => kid a u n (cutReadout 2 p)) (μ.map (S44.signedSample c)) :=
    ((measurable_kid a u n).comp_aemeasurable hR).mono_measure hle
  have hfin : IsFiniteMeasure (μ.map (S44.signedSample c)) := by
    have : IsProbabilityMeasure (signedInputLaw z c) := P474.signed_prob hz c
    infer_instance
  have h1 := ae_geo H h c (ν := μ.map (S44.signedSample c)) (x := fun p => (hM.mk _ p).1.2) (y := fun p => (hM.mk _ p).2)
    hM.measurable_mk.fst.snd hM.measurable_mk.snd
  have h2 : ∀ᵐ q ∂(μ.map (S44.signedSample c)).prod (levelLaw c), kid a u n (cutReadout 2 q.1) = hM.mk _ q.1 :=
    Measure.quasiMeasurePreserving_fst.ae hM.ae_eq_mk
  have h3 : ∀ᵐ q ∂(μ.map (S44.signedSample c)).prod (levelLaw c), P112.Marks (kid a u n (cutReadout 2 q.1)) →
      Reg (geo c (kid a u n (cutReadout 2 q.1)).1.2 (kid a u n (cutReadout 2 q.1)).2 q.2) := by
    filter_upwards [h1, h2] with q a1 a2 a3
    rw [a2] at a3 ⊢
    exact a1 a3
  rw [← hL] at h3
  have h4 := (ae_restrict_iff' (ms mK)).1 (ae_of_ae_map (ms.prodMk (D.mfld H c)).aemeasurable h3)
  have h5 : ∀ᵐ p ∂S44.cutLaw z, _ := D.spec
  rw [← hσ] at h5
  filter_upwards [h4, ae_of_ae_map ms.aemeasurable h5] with w a1 a2 raw hx hneg
  obtain ⟨b1, b2⟩ := a2
  obtain ⟨b3, -, b4⟩ := b2 raw hx
  have hE : S44.signedSample c w ∈ K := by
    refine ⟨b1.1 (Option.isSome_iff_exists.2 ⟨raw, hx⟩), ?_⟩
    rw [← b3 c]
    unfold S44.cutConst
    rw [hneg]; rfl
  have hoff : (cutReadout 2 (S44.signedSample c w)).exploration.offspring n = some (pinchChild 2 w.1 (inputGeometry c w) raw) := by
    show (rawCut 2 w.1 (inputGeometry c w) n).map (pinchChild 2 w.1 (inputGeometry c w)) = _
    rw [hx]; rfl
  have hkid : kid a u n (cutReadout 2 (S44.signedSample c w)) =
      childDisk c a u w (pinchChild 2 w.1 (inputGeometry c w) raw).time (pinchChild 2 w.1 (inputGeometry c w) raw) := by
    unfold kid
    rw [hoff]; rfl
  have hfld : D.fld c w = childField w (pinchChild 2 w.1 (inputGeometry c w) raw) := b4 w.2
  intro ch hm
  have h6 := a1 hE
  rw [hkid, hfld] at h6
  exact h6 hm

end CriticalFK.P1030
