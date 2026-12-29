import CriticalFK.P979Plan
import CriticalFK.P1037Select
import CriticalFK.P1037Tuple

/-! Measurable selection of the children of a signed branch (P979.Gap1). -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1037
open S07 P931 P979

/-- One Borel function on marked disk and geometry gives the branch almost surely. -/
theorem branch_version (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∃ G : CutSample → CriticalBranch, Measurable G ∧
      ∀ᵐ w ∂signedInputLaw z c, S44.branchInField w.1 c w.2 = G (S44.signedSample c w) := by
  obtain ⟨G, hG, he⟩ := (P474.cuttingLaw h hz).1.1
  refine ⟨G, hG, ?_⟩
  rw [← (ht.2.2 z hz c).2] at he
  exact ae_of_ae_map (ht.2.2 z hz c).1 he

theorem Gap1_of : CriticalFK.P979.Gap1 := by
  intro ht h z hz c ι _ m pick lab hp hl hi _ A hA hn
  obtain ⟨G, hG, he⟩ := branch_version ht h hz c
  have hs := measurable_sample ht c
  have hv : Measurable fun p => branchPath (G p) := measurable_branchPath.comp hG
  have hj : Measurable fun p => pick (branchPath (G p)) := hp.comp hv
  have he' : ∀ᵐ w ∂P474.forkInput z c A,
      S44.branchInField w.1 c w.2 = G (S44.signedSample c w) := ae_restrict_of_ae he
  have hmarks : ∀ᵐ w ∂P474.forkInput z c A, P112.Marks w.1 :=
    ae_restrict_of_ae ((P474.signed_good ht h hz c).mono fun _ hw => hw.1)
  have hc := selected_children ht h hz c pick hA hn
  have hkm : Measurable fun p => tuple (G p) (pick (branchPath (G p))) := tuple_meas hG hj
  have hbm : Measurable fun p : CutSample => ((branchPath (G p),
      (fun i => (jumpComponent (G p) (pick (branchPath (G p)) i).1
        (pick (branchPath (G p)) i).2).elim p.1.1 (·.disk)),
      lab (branchPath (G p))) : ForkBase ι m) :=
    hv.prodMk ((measurable_pi_iff.2 fun i => disk_selected_meas hG
      ((measurable_pi_apply i).comp hj) measurable_fst.fst).prodMk (hl.comp hv))
  have hb : ∀ᵐ w ∂P474.forkInput z c A, forkBase c pick lab w =
      (fun p : CutSample => ((branchPath (G p),
        (fun i => (jumpComponent (G p) (pick (branchPath (G p)) i).1
          (pick (branchPath (G p)) i).2).elim p.1.1 (·.disk)),
        lab (branchPath (G p))) : ForkBase ι m)) (S44.signedSample c w) := by
    filter_upwards [he'] with w hw
    simp only [forkBase, chosenDisk, P474.inputPath, hw]
    rfl
  have hk : ∀ᵐ w ∂P474.forkInput z c A, ∀ i,
      let k := tuple (G (S44.signedSample c w)) (pick (branchPath (G (S44.signedSample c w))))
      (∃ raw, S05.rawCut 2 (geometricMarks w.1.1.2 w.1.2)
        (S44.geo c w.1.1.2 w.1.2 w.2) (k.1 i) = some raw ∧ raw.positive = false) ∧
      chosenField c w (pick (P474.inputPath c w) i) =
        rawField c w.1.1.2 w.1.2 (k.1 i) w.2 := by
    filter_upwards [he', hc] with w hw hch
    intro i k
    have hex : ∀ i, ∃ n, Hit (S44.branchInField w.1 c w.2) (pick (P474.inputPath c w) i) n :=
      fun i => by
        obtain ⟨ch, h1, -⟩ := hch i
        obtain ⟨n, h2⟩ := P229.component_mem h1
        exact ⟨n, ch, h2⟩
    have hki : k.1 i = idx (S44.branchInField w.1 c w.2) (pick (P474.inputPath c w) i) := by
      change (tuple (G _) (pick (branchPath (G _)))).1 i = _
      rw [← hw]
      exact tuple_eq (hi _) hex i
    obtain ⟨ch, h1, hneg⟩ := hch i
    have h2 := h1
    rw [component_idx (hex i), ← hki] at h2
    obtain ⟨raw, hr, hchart, hpos⟩ := offspring_raw h2
    change S05.rawCut 2 (geometricMarks w.1.1.2 w.1.2)
      (S44.geo c w.1.1.2 w.1.2 w.2) (k.1 i) = some raw at hr
    refine ⟨⟨raw, hr, hpos.trans hneg⟩, ?_⟩
    simp only [chosenField, h1, rawField, hr, Option.elim_some, S44.cutField, hchart]
  have hf : ∀ᵐ w ∂P474.forkInput z c A, (forkSeed c pick lab w).2 =
      tupleFields c (tuple (G (S44.signedSample c w))
        (pick (branchPath (G (S44.signedSample c w))))) w :=
    hk.mono fun w hw => funext fun i => (hw i).2
  refine ⟨{
    event := (fun p => branchPath (G p)) ⁻¹' A
    event_meas := hv hA
    base := _
    base_meas := hbm
    index := _
    index_meas := hkm
    input_eq := ?_
    seed_meas := ?_
    base_eq := hb
    fields_eq := hf
    negative := hk.mono fun w hw i => (hw i).1 }⟩
  · apply Measure.restrict_congr_set
    filter_upwards [he] with w hw
    apply propext
    change branchPath (S44.branchInField w.1 c w.2) ∈ A ↔
      branchPath (G (S44.signedSample c w)) ∈ A
    rw [hw]
  · exact AEMeasurable.prodMk ((hbm.comp hs).aemeasurable.congr (EventuallyEq.symm hb))
      ((tupleFields_aemeasurable ht c hmarks (hkm.comp hs)).congr (EventuallyEq.symm hf))

end CriticalFK.P1037
