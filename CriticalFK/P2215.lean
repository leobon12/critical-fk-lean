import CriticalFK.P2215Chart
import CriticalFK.P2023Plan
import CriticalFK.P1992
import CriticalFK.P1889
import CriticalFK.P2081

/-! P2215: **`P2023.Gap2`**: for almost every sample there is an exploration with its visits such that every fresh caller has a partner chart on the other side of its loop, with the same real field and the same length on the loop.
Laws in `P2215Pair`, charts in `P2215Chart`; here one sample (`two_sided`) and the end. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2215
open I01 P701 P1827 P1855 P1864
open S11 (QuantumChart)
open K13 (Data Visit)
open P2067 (Toured)
open P1992 (Rimmed)

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

/-- **One sample.** -/
theorem two_sided (hR : Rimmed (surfaceInput x ω,D)) (hG : P705.GoodMarked (x.sphere ω)) (hP : ∀ i : ST3.Occurrence (x.sphere ω).1.1.2, Paired ((x.sphere ω).1.1.1, ST3.occurrenceLoop i))
    (T : Toured (surfaceInput x ω) D V) {d : S12.Address} (hd : P2137.Own (x.primary.limit ω).tree d) :
    ∃ q' : QuantumChart, P2023.TwoSided (realMarks x ω) fun s => if s then q' else K13.quantum D.1 (V d).caller := by
  obtain ⟨m, -, ⟨p, hp, h1⟩, -⟩ := P2081.own_disk T hd
  obtain ⟨⟨p', hp', S⟩, -⟩ := T.nodes d
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  have hs := hR.sound.fine.seen
  have k0 := (P1551.whole (r := (surfaceInput x ω,D)) T.tour d ((congrArg Prod.fst S.sign).symm.trans h1)).1
  obtain ⟨-, W, t, -, -, w1, w2, w3, -⟩ := region_side hs m k0
  -- the wall is a loop of the sphere in the frame of the marks
  obtain ⟨w, e, hw⟩ := hR.sound.fine.painted
  have hw : Painted .marks (x.sphere ω) w := hw
  obtain ⟨i, hi⟩ := loop_of_wall hw (W := W) (by rw [e]; exact w1)
  have hF : gaugeMap .marks (x.sphere ω).1 = (ST2.normalizingMap (x.sphere ω).1.2).symm := ite_eq_left rfl
  have hr : realMarks x ω = shift (ST2.localField 2 (ST2.resampledState (x.sphere ω).1.1.1 (x.sphere ω).1.2).1) (x.height ω) := by
    unfold realMarks gaugeTarget; rw [ite_eq_left rfl]
  obtain ⟨q, H⟩ := halves_of hG.1.1 (x.height ω) (hP i) (hG.1.2 i).2.1 (η' := W.loop) w2.1 (hs.nice.noPole false W w1) (by
    rw [hi, hF, P38.loop_map_trace]; exact ((ST2.normalizingMap (x.sphere ω).1.2).toEquiv.image_symm_image _).symm)
  rw [← hr] at H
  -- the chart of the caller
  have v := hR.tour.charts.charts _ m
  have f : P223.Fits (K13.quantum D.1 (V d).caller) _ := P231.fits_slot v
  have pull : (K13.quantum D.1 (V d).caller).Pulls 2 (realMarks x ω) (S05.unitField 2 (K13.quantum D.1 (V d).caller).disk) := by
    have h := v.2.2
    rw [show ((K13.alone D.1).1.liouville 0) = realMarks x ω from hR.tour.shows.real.trans (by unfold realMarks; rfl)] at h
    exact h
  have g := hR.disks _ m
  have side : (K13.quantum D.1 (V d).caller).embed '' IGBlueprint.D = W.side t := w3
  have T1 := P209.sides w2 t
  -- the side of the caller is one of the two
  obtain ⟨u, hu, Tu⟩ : ∃ u : Bool, W.side t = (q u).embed '' IGBlueprint.D ∧
      P209.TwoSides W.loop.trace ((q u).embed '' IGBlueprint.D) ((q !u).embed '' IGBlueprint.D) := by
    rcases P2081.sides_only T1 H.sides with k | k
    exacts [⟨false, k, H.sides⟩, ⟨true, k, H.sides.symm⟩]
  obtain ⟨D₁, f₁⟩ := H.fits u
  obtain ⟨D₂, f₂⟩ := H.fits !u
  have r1 := rim_side f T1 side
  have r2 := rim_side f₂ Tu.symm rfl
  have l1 := length_same f f₁ (side.trans hu) pull (H.pulls u) g (H.good u)
  have l2 : ((q !u).disk.2.2 : Measure ℂ).map (q !u).embed = ((q u).disk.2.2 : Measure ℂ).map (q u).embed := by
    cases u
    exacts [H.length, H.length.symm]
  refine ⟨q !u, fun s => ?_, fun s => ?_, fun s => ?_, r2.trans r1.symm, ?_, ?_, l2.trans l1.symm⟩
  · cases s; exacts [⟨_, f⟩, ⟨_, f₂⟩]
  · cases s; exacts [pull, H.pulls _]
  · cases s; exacts [g, H.good _]
  · show (K13.quantum D.1 (V d).caller).embed '' _ ∪ (q !u).embed '' _ ∪ (K13.quantum D.1 (V d).caller).embed '' _ = univ
    rw [r1, side, hu, Tu.union]; exact compl_union_self _
  · show Disjoint ((K13.quantum D.1 (V d).caller).embed '' _) ((q !u).embed '' _)
    rw [side, hu]; exact Tu.disj

/-- **`P2023.Gap2`.** All hypotheses are named statements of Sections 2, 5 to 10. -/
theorem Gap2_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2023.Gap2 := by
  intro κ Ω _ x hx
  obtain ⟨q, hq⟩ := P589.surface_explored hx
  have := hq.markov
  have : IsProbabilityMeasure (x.primary.law.map (surfaceInput x)) := K13.surface_finite hx
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have a := (P1992.sound_ae hT hC h9 h6 hs h1 h3 h53' hl hm dense clock hx hq).and (hq.shown.and (P1860.nice_ae ⟨h53, h53', h57, mixed, dense, clock⟩ hq))
  have b := ae_of_ae_map (P589.SurfaceInputMeasurable_of κ Ω x hx).2 (Measure.ae_ae_of_ae_compProd a)
  filter_upwards [b, sphere_ae hx ((P705.good_marked hC h9).mono fun _ h _ => h), sphere_ae hx ((paired_ae h9).mono fun _ h _ => h)] with ω b c d
  obtain ⟨D, ⟨b1, -⟩, b2, b3⟩ := b.exists
  obtain ⟨V, hV⟩ := P2067.toured b2 b3
  exact ⟨D, V, hV, fun _ hd => two_sided b1 c d hV hd⟩

end CriticalFK.P2215
#print axioms CriticalFK.P2215.Gap2_of
#check (CriticalFK.P2215.Gap2_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs →
  CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed →
  CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2023.Gap2)
