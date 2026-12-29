import CriticalFK.P766KCut
import CriticalFK.P766KCell
import CriticalFK.P766JMarked
import CriticalFK.P766JPath
import CriticalFK.P766JAe
import CriticalFK.P764
import CriticalFK.P470Side

/-! P766: **`J.SepCut` is proved**: the value of the path of the jumps when a piece of the old boundary is cut off, on every good sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.K
open S44 P469 J
open S05 (MarkedD Geometry PinchDisk rawCut parentChart parentTrace)
open S04 (DiskAut autMap)
open P230 (qT)
open P468 P25
open P733 (cellDisk)

theorem parent_pole {d : MarkedD} (hd : P112.Marks d) : parentChart d pole = IGBlueprint.pt d.2 := by
  rw [P733.parent_moS hd S26B.ends_frontier.2.1, P110.moS_pole, P101.mid_sq hd.1 hd.2.1]

/-- A point of the circle on the boundary of a cut region, not yet visited: the region contains a half ball there. -/
theorem half_ball {d : MarkedD} {g : Geometry} (hd : P112.Marks d) (hg : P106.Gen g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x)
    {R : Set ℂ} (hR : R ⊆ H) (he : x.chart '' IGBlueprint.D = P114.Ma d '' R) {p : ℂ} (hp : p ∈ closure (S05.bornRegion d g (S05.rationalPoint n)))
    (hoff : ∀ r ≤ x.time, parentTrace d g r ≠ p) {P0 : ℝ} (e : P114.Ma d P0 = p) : ∃ ε > 0, hb P0 ε ⊆ R := by
  have hreg := rawCut_image hd ⟨hg.tame, hg.full0⟩ hx
  obtain ⟨B, -⟩ := raw_born hd hg hx
  have hcomp := B.comp
  rw [hreg] at hcomp
  have ht : x.time = (S05.birthTime d g (S05.rationalPoint n)).toNNReal := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  obtain ⟨ε, hε, h1⟩ := P470.near_comp hg.tame hcomp hp (fun t h => hoff t (by rw [ht]; exact h))
  have hcont : ContinuousAt (P114.Ma d) (P0 : ℂ) := (P114.ma_diff hd (z := (P0 : ℂ)) (by simp)).continuousAt
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have h3 : P114.Ma d z ∈ S05.bornRegion d g (S05.rationalPoint n) := by
    refine h1 ⟨?_, (P114.ma_bij hd).mapsTo hz.1⟩
    have := h2 (show dist z (P0 : ℂ) < δ by rw [dist_eq_norm]; exact hz.2)
    rwa [e] at this
  rw [← hreg, he] at h3
  obtain ⟨y, hy, ey⟩ := h3
  have hy' : (0 : ℝ) ≤ y.im := le_of_lt (hR hy)
  have hz' : (0 : ℝ) ≤ z.im := le_of_lt hz.1
  rwa [← P114.ma_inj hd hy' hz' ey]

/-- **One sample.** -/
theorem cutVal_sample {w : DiskInput} {ω : Om} (H : GeometryData w.1 (duoOf 0 w) (signedSample 0 w).2) (T : TreeData (duoOf 0 w) ω)
    (N : NodesGood (duoOf 0 w)) (D : P766.J.DOK w.1) (hF : P470.FineCuts w.1 (signedSample 0 w).2)
    (hC : ∀ j, ((branchInField w.1 0 w.2).exploration.offspring j).isSome → ∃! p : Side × List ℕ, IsChildOf w.1 (branchInField w.1 0 w.2) p.1 (duoOf 0 w) p.2 j)
    (hT : ∀ s, S42.Traces (nestLens s (duoOf 0 w)) (S42.trunkPath (jumpPath 0 w) (side7 s)))
    (hq : ∀ s σ j ch, IsChildOf w.1 (branchInField w.1 0 w.2) s (duoOf 0 w) σ j → (branchInField w.1 0 w.2).exploration.offspring j = some ch →
      (ch.time : ℝ) = 2 / Real.pi * foundAt (nestLens s (duoOf 0 w)) σ) :
    CutVal w.1 (signedSample 0 w).2 := by
  intro n x hx hpos p h1 h2 h3 h4 h5
  have hd := H.marks
  set d := w.1 with hdw
  set g := (signedSample 0 w).2 with hg
  have hch : (branchInField w.1 0 w.2).exploration.offspring n = some (S05.pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _
    rw [hx]; rfl
  obtain ⟨⟨s, σ⟩, hs, -⟩ := hC n (by rw [hch]; rfl)
  have hs' := hs
  obtain ⟨v, ch, hv, hch', he, hside, hsgn⟩ := hs'
  obtain rfl : S05.pinchChild 2 d g x = ch := Option.some.inj (hch.symm.trans hch')
  have hsd : x.side = sideNo s := hside
  have hodd : ¬ Even σ.length := fun h => by
    have : x.positive = true := hsgn.2 h
    rw [hpos] at this; exact Bool.false_ne_true this
  have he' : x.chart '' IGBlueprint.D = P114.Ma d '' v.region := by
    rw [← cell_parent_image hd hv]; exact he
  have hroot : RootAt d v false x := P731.Gap5_of d _ _ ω H T N s σ v hv hodd n x hx he'
  obtain ⟨P0, hP0, eP0, -⟩ := P470.mark_line hd h1 h3 h2
  obtain ⟨ε, hε, hball⟩ := half_ball hd H.gen hx (cell_charted hv).region_subset he' h4 h5 eP0
  obtain ⟨k, b, j, P, P', u, rfl, hb, hk, hj, hbc, hfld, hP, hP', hu, rfl, e0, e1⟩ := level_one N hv hodd hP0 hε hball
  have hvc : v.chart = b.chart ∘ ((nodeLists s 1 b s).piece j).F := by
    have hj' := hj
    unfold Node.piece at hj'
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hj'
    rfl
  -- the closing point
  have hG : GoodNode s 1 b := N s [k] b hb
  have hend : v.chart pole = ((initialList s (duoOf 0 w)).piece k).F pole := by
    rw [← hbc]; exact (cell_chart_marks (List.cons_ne_nil _ _) hb hv hG).2
  have hp0 := (initialList_lst (fun t => N t [] _ rfl) s).piece k hk
  obtain ⟨V, hV⟩ : ∃ V : ℝ, ((initialList s (duoOf 0 w)).piece k).F pole = realPt (s.sign * V) := by
    set S := (S05.birthTime d g (S05.rationalPoint n)).toNNReal
    refine pole_real hp0 (z := g.full S) ?_
    rw [← hend]
    have hv0 := P733.cell_gd T N hv
    refine P733.parent_inj hd (hv0.maps_cl S26B.ends_frontier.2.1) (mem_closure_half (H.gen.tame.2 S)) ?_
    rw [← show IGBlueprint.pt x.root = parentChart d (v.chart pole) from hroot]
    have hr : x.root = parentTrace d g S := by obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
    rw [hr, P114.ma_trace hd H.gen.tame]
    exact (P100.parent_pt hd (H.gen.tame.2 S)).symm
  -- the two disks
  obtain ⟨θ, hθ, Sd⟩ := parent_seen hd D.state D.fineD
  have hx0 : (duoOf 0 w).1 = chg 2 hWin (localCoord (parentChart d)) (S05.unitField 2 d.1.1) := rfl
  rw [← hx0] at Sd
  obtain ⟨φ, Sx, ein, ert, epr⟩ := cut_seen H hx0 (P733.cell_gd T N hv) (cell_charted hv) hx (hF n x hx) he' hroot
  obtain ⟨-, hPV, L1, L2⟩ := cut_lengths N hv hb hk hj hfld Sd.fine hP' hu e0 e1 hV
  have hV0 : 0 < V := hP.trans hPV
  -- the points
  have m1 : p = autMap θ (S04.cayley ((s.sign * P : ℝ) : ℂ)) := by
    rw [hθ _ (P88.cayley_real _).le, cellDisk_line, ← eP0]
    exact (P114.ma_chart hd (by simp)).symm
  have m2 : x.root = autMap θ (S04.cayley ((s.sign * V : ℝ) : ℂ)) := by
    rw [hθ _ (P88.cayley_real _).le, cellDisk_line, ert, cellDisk_one, hend, hV]; rfl
  have m3 : d.2 = autMap θ 1 := by
    rw [hθ 1 (by simp), cellDisk_one]
    show d.2 = value (parentChart d pole)
    rw [parent_pole hd]; rfl
  have m4 : S05.primePreimage x.chart p = autMap φ (S04.cayley ((s.sign * u : ℝ) : ℂ)) := by
    rw [← epr, cellDisk_line, hvc]
    congr 1
    rw [m1, hθ _ (P88.cayley_real _).le, cellDisk_line]
    show value (parentChart d (realPt _)) = value (parentChart d (b.chart (((nodeLists s 1 b s).piece j).F _)))
    rw [e1, hbc, e0]
  -- the value of the path
  have hval : S42.trunkPath (jumpPath 0 w) (side7 s) (foundAt (nestLens s (duoOf 0 w)) [k]) = out (duoOf 0 w).1 s V := by
    rw [trace_value N hb (hT s), L2]
  have hqT : (2 / Real.pi * foundAt (nestLens s (duoOf 0 w)) [k]).toNNReal = qT d g n := by
    rw [← hq s [k] n _ hs hch, Real.toNNReal_coe]
    show (S05.quantumClock 2 d g x.time).toNNReal = _
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  have hval' : S07.coordinate (side7 s) ((J.pinchRun 2 d g).lengths.val (qT d g n)) = out (duoOf 0 w).1 s V := by
    rw [← hval, ← hqT]; rfl
  have hper : x.perimeter = mL v.duo.1 univ := by
    rw [← Sx.total]
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  have fx := fin_lenM Sd.fine
  have fv := fin_lenM Sx.fine
  have compl : ∀ (h : HField) [IsFiniteMeasure (S41.lenM 2 h)] (a : ℝ), mL h univ - mL h (Iio a) = mL h (Ici a) := fun h _ a => by
    unfold mL
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top _ _)]
  cases s
  · refine ⟨fun h => by rw [hsd] at h; simp [sideNo, Side.select] at h, fun _ => ?_⟩
    have hlt : Side.left.sign * V < Side.left.sign * P := by simp only [Side.sign]; linarith
    rw [out_left hu, out_left hP, out_left hV0] at L1
    refine ⟨?_, ?_, ?_⟩
    · rw [m3, m2, Sd.from, ← out_left hV0]; exact hval'
    · rw [ein, m4, m2, m1, Sx.from, Sd.mid hlt]; exact L1
    · rw [m3, m1, m2, Sd.from, Sd.from, Sd.mid hlt]; ring
  · refine ⟨fun _ => ?_, fun h => by rw [hsd] at h; simp [sideNo, Side.select] at h⟩
    have hlt : Side.right.sign * P < Side.right.sign * V := by simp only [Side.sign]; linarith
    rw [out_right Sx.fine hu, out_right Sd.fine hP, out_right Sd.fine hV0, ← compl _ (Side.right.sign * P), ← compl _ (Side.right.sign * V)] at L1
    refine ⟨?_, ?_, ?_⟩
    · rw [m3, m2, Sd.to, ← out_right Sd.fine hV0]; exact hval'
    · rw [ein, m4, m2, m1, Sx.from, Sd.mid hlt, hper, compl]; linarith
    · rw [m3, m1, m2, Sd.to, Sd.to, Sd.mid hlt, ← compl, ← compl]; ring

/-- **`J.SepCut` from named steps.** -/
theorem sepCut_steps (hJ : JumpLengths) (hP : JumpPath) (hMk : JumpMarked) (hM : CritMap_exists) (hO : Q13_loops) (hL : Q14_link) (hB : Q14_beads) (hScale : Q14_scale)
    (hC : Q15_children) : J.SepCut := by
  intro s hs
  filter_upwards [hJ 0 s hs, hP s hs, hMk s hs, P727.Gap1_of hM hO 0 s hs, P728.Gap2_of hL hB hScale 0 s hs,
    P729.Gap3_of P463.Q13_transport_of hL 0 s hs, hC 0 s hs, ae_restrict_mem measurableSet_Ioo] with u hj hp hmk h1 h2 h3 h4 hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant := ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  filter_upwards [hj, h1, h2, h3, h4, Measure.quasiMeasurePreserving_fst.ae (ae_dok hz), ae_fineCuts hp.1 hmk (hp.2.2.mono fun _ h => h.2.2.1)] with w a g N t ch D F
  obtain ⟨ω, T⟩ := t
  exact cutVal_sample g T N D F ch.2 (fun s => (a.2.1 s).2.2) fun s σ j ch h1 h2 => (a.2.2 s σ j ch h1 h2).1

end CriticalFK.P766.K

#print axioms CriticalFK.P766.K.sepCut_steps
