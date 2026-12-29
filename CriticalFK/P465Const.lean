import CriticalFK.P465Born
import CriticalFK.P465Chart
import CriticalFK.P465Stage
import CriticalFK.P101DiskLaw
import CriticalFK.P430Int
import CriticalFK.P112Pinch
import CriticalFK.S44Glue
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.PullAddCongr

/-! P465: **the constant of a loop** (`S44.Q13_constant_raw`). Pathwise: at the end of a tour the inside of the loop is a cell of the revealed
layer, and its label is given by the side of this tour. No stopping time is used. `S44.Q13_constant` follows with `S44.Q17_return`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (geometricMarks signedInputLaw)

variable {h : HField} {g : S05.Geometry} {x y : ℂ} {c : ℝ} {i : ℕ} {ch : S05.PinchDisk S05.D}

/-! ## One sample -/

/-- At its own time the revealed layer gives the region the label `cutConst`. -/
theorem cut_revealed (G : Good h g) (hd : GoodMarks x y) (e : S05.rawCut 2 (geometricMarks x y) g i = some ch) :
    (revealedLayer c x y g ch.time).label (cellIndexAt dWin (revealedLayer c x y g ch.time) (ch.chart 0)) = cutConst c ch := by
  have hA : (revealedLayer c x y g ch.time).trace = closure (frontier IGBlueprint.D ∪
      S05.parentTrace (geometricMarks x y) g '' Icc 0 ch.time) := rfl
  obtain ⟨c1, c2, c3⟩ := cut_cell G hd e le_rfl hA
  obtain ⟨⟨-, -, hq, -, -⟩, -, -, -, -⟩ := cut_spec e
  have B := cut_born G hd e
  have hg : P106.Gen g := G.tour.fine.gen
  have hr := G.reg hd ch.time hA
  -- the label rule
  have hL : LabelRule c x y g ch.time (revealedLayer c x y g ch.time) i := by
    refine labelRule_revealed ?_
    rintro ⟨⟨j, a, b, hj, -, hf, hs⟩, j', a', b', hj', -, hf', hs'⟩
    rw [c2] at hf hf'
    obtain ⟨V, L⟩ := G.lp hd hj
    obtain ⟨V', L'⟩ := G.lp hd hj'
    have e1 := loop_born (marks hd) hg B L hf
    have e2 := loop_born (marks hd) hg B L' hf'
    obtain rfl : b = b' := e1.symm.trans e2
    obtain rfl := G.tour.fine.uniq _ _ _ _ _ hj hj'
    exact Bool.noConfusion (hs.trans hs'.symm)
  rw [← cut_label G hd e le_rfl hA hL]
  -- the centre of the chart
  have h0 : ch.chart 0 ∈ points (S10.cell dWin (revealedLayer c x y g ch.time) i) := by
    obtain ⟨f1, f2, f3⟩ := cell_facts hr ((P201.cellIndex_iff _ _ _).1 c1)
    obtain ⟨F, hF, k0, k1⟩ := InteractingSLE.exists_isConformalBijection_ball_onto (S10.cell dWin _ i).isOpen f1 f2 (cell_ne _ i) f3
    have h2 := chart_unique (U := points (S10.cell dWin (revealedLayer c x y g ch.time) i)) hF (by rw [probe_cell c1]; exact k0) k1 (Metric.mem_ball_self one_pos)
    rw [c3, ← h2]
    exact hF.2.mapsTo (Metric.mem_ball_self one_pos)
  have h1 := P201.mem_cell.1 h0
  rw [P201.cellIndexAt_eq (P201.cel_le _ _ h1), (P201.mem_cel.1 h1).2.1]

/-- `rawCut` reads the marks of the disk only, as far as time, chart, side and sign are concerned. -/
theorem cut_marks (d : S05.MarkedD) (e : S05.rawCut 2 d g i = some ch) : ∃ ch', S05.rawCut 2 (geometricMarks d.1.2 d.2) g i = some ch' ∧
    ch'.time = ch.time ∧ ch'.chart = ch.chart ∧ ch'.side = ch.side ∧ ch'.positive = ch.positive := by
  unfold S05.rawCut at e ⊢
  simp only at e ⊢
  split at e
  · rename_i hh
    obtain rfl := Option.some.inj e
    exact ⟨_, ite_eq_left hh, rfl, rfl, rfl, rfl⟩
  · cases e

/-! ## Random marks -/

theorem good_meas : MeasurableSet {q : ℂ × ℂ | GoodMarks q.1 q.2} :=
  (P91.measurableSet_circle.preimage measurable_fst).inter ((P91.measurableSet_circle.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl)

theorem good_one : GoodMarks (1 : ℂ) (-1) := by
  refine ⟨by simp [S04.boundaryCircle], by simp [S04.boundaryCircle], fun h => ?_⟩
  have := congrArg Complex.re h
  norm_num at this

/-- The marks, or fixed ones where they are not good. -/
def mks (q : ℂ × ℂ) : ℂ × ℂ := if GoodMarks q.1 q.2 then q else (1, -1)

theorem mks_good (q : ℂ × ℂ) : GoodMarks (mks q).1 (mks q).2 := by
  unfold mks; split_ifs with h
  · exact h
  · exact good_one

/-- The field of `crit` is measurable in marks and field together. -/
theorem chord_joint (c : ℝ) : Measurable fun p : (ℂ × ℂ) × Fld dWin => chordField c (mks p.1).1 (mks p.1).2 p.2 := by
  have m1 : Measurable mks := Measurable.ite good_meas measurable_id measurable_const
  have hv : ∀ {x y : ℂ}, GoodMarks x y → ∀ z : ℂ, 0 ≤ z.im →
      localCoord (S05.parentChart (geometricMarks x y)) z = P110.Mo x (P101.mid x y) z := fun {x y} hd z hz => by
    have h := P101.unitChart_eq (d := geometricMarks x y) hd.1 hd.2.1 hd.2.2 hz
    unfold S05.unitParentChart at h
    rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at h
  have hf : ∀ q, SupercriticalConformalCovariance.IsConformalBijection (P110.Mo (mks q).1 (P101.mid (mks q).1 (mks q).2))
      (points hWin) (points dWin) := fun q => by
    obtain ⟨a1, a2, a3⟩ := mks_good q
    have hm := P101.mid_im a1 a2 a3
    refine ⟨fun z hz => (P110.mo_cont hm (le_of_lt (show 0 < z.im from hz))).differentiableWithinAt, ?_⟩
    rw [pts]; exact P110.mo_bij a1 (P101.mid_norm _ _) hm
  have h := Lib.N29_2.measurable_pullAdd_chartFamily (Ω := ℂ × ℂ) (U := dWin) (V := hWin)
    (fun q => P110.Mo (mks q).1 (P101.mid (mks q).1 (mks q).2)) (fun _ _ => -c)
    (fun q => (hf q).1) (fun q => (hf q).2.injOn) (fun q => (hf q).2.mapsTo)
    (fun z _ => by
      have h2 : Measurable fun q : ℂ × ℂ => P101.mid (mks q).1 (mks q).2 := P101.measurable_mid.comp m1
      have h3 : Measurable fun q : ℂ × ℂ => (mks q).1 := m1.fst
      unfold P110.Mo
      fun_prop)
    (fun q => continuousOn_const) (fun z _ => measurable_const)
  convert h.comp measurable_swap using 1
  funext p
  exact Lib.PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => hv (mks_good _) z (le_of_lt (show 0 < z.im from hz))) _ _

/-- **Good samples for random marks.** -/
theorem ae_random (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {q : Ω → ℂ × ℂ} (hq : Measurable q)
    (hm : ∀ᵐ ω ∂ν, GoodMarks (q ω).1 (q ω).2) :
    ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks (q w.1).1 (q w.1).2 ∧
      Good (chordField c (q w.1).1 (q w.1).2 w.2) (signedExploration c (q w.1).1 (q w.1).2 w.2).geometry := by
  have hP := P201.gff_prob (U := dWin) (by rw [pts]; exact Metric.isBounded_ball) c
  obtain ⟨G, mG, aG, hG⟩ := exists_core (ae_good h1 h2 h3 h4)
  have mH : MeasurableSet {w : Ω × Fld dWin | GoodMarks (q w.1).1 (q w.1).2 ∧ chordField c (mks (q w.1)).1 (mks (q w.1)).2 w.2 ∈ G} :=
    (good_meas.preimage (hq.comp measurable_fst)).inter (((chord_joint c).comp ((hq.comp measurable_fst).prodMk measurable_snd)) mG)
  have key : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks (q w.1).1 (q w.1).2 ∧ chordField c (mks (q w.1)).1 (mks (q w.1)).2 w.2 ∈ G := by
    refine (Measure.ae_prod_iff_ae_ae mH).2 ?_
    filter_upwards [hm] with ω hω
    have h5 := (hT.2.1 c _ _ hω)
    rw [show zeroLaw = _ from h5.2.symm] at aG
    filter_upwards [ae_of_ae_map h5.1.aemeasurable aG] with J hJ
    refine ⟨hω, ?_⟩
    show chordField c (mks (q ω)).1 (mks (q ω)).2 J ∈ G
    rw [show mks (q ω) = q ω from ite_eq_left hω]; exact hJ
  filter_upwards [key] with w hw
  refine ⟨hw.1, ?_⟩
  have h6 := hG _ hw.2
  rw [show mks (q w.1) = q w.1 from ite_eq_left hw.1] at h6
  rw [geometry_eq c _ _ _ hw.1]; exact h6

/-- The marks of the critical disk are two points of the circle. -/
theorem disk_marks {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, GoodMarks d.1.2 d.2 := by
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have ht : z.1 / S05.total z ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  show ∀ᵐ d ∂S04.prescribedTargetLaw 2 (S05.total z) (z.1 / S05.total z), GoodMarks d.1.2 d.2
  have hS : MeasurableSet {d : S05.MarkedD | GoodMarks d.1.2 d.2} := good_meas.preimage (measurable_fst.snd.prodMk measurable_snd)
  rw [S04.prescribedTargetLaw, ae_map_iff (P91.measurable_mark _).aemeasurable hS]
  filter_upwards [P91.sampled_good hs (P101.disk_good P430.disk_limit (Or.inr rfl) hs)] with p hp
  refine ⟨hp.2, P91.label_mem _ hp.2 _, fun k => ?_⟩
  have h1 := P91.turn_label hs hp.1 hp.2 ⟨ht.1.le, ht.2⟩
  rw [← show p.2 = S04.boundaryLabel p.1.2.2 p.2 (z.1 / S05.total z) from k] at h1
  have h2 : S04.turn p.2 p.2 = 0 := by simp [S04.turn, div_self (P91.circle_ne hp.2)]
  rw [h2, P91.cdf_zero] at h1
  exact ht.1.ne h1

/-- **`S44.Q13_constant_raw`.** -/
theorem Q13_constant_raw_of (h1 : CriticalFK.S44.Q13_transport) (h2 : CriticalFK.S44.CritMap_exists) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_loops) (h6 : CriticalFK.S43.U6_1a) : CriticalFK.S44.Q13_constant_raw := by
  intro z hz c
  have hTV : P201.TV := ⟨h6.1, h6.2.1⟩
  have hfin : IsFiniteMeasure (S05.J 2 z) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    unfold S05.J S04.prescribedTargetLaw
    rw [Measure.map_apply (P91.measurable_mark _) MeasurableSet.univ, preimage_univ]
    exact P101.K_le (Or.inr rfl) _
  have key := ae_random (c := c) hTV h1 h2 h3 h4 (ν := S05.J 2 z) (q := fun d => (d.1.2, d.2))
    (measurable_fst.snd.prodMk measurable_snd) (disk_marks hz)
  have : ∀ᵐ w ∂signedInputLaw z c, _ := key
  filter_upwards [this] with w hw
  intro F j ch hj _
  obtain ⟨ch', e, e1, e2, e3, e4⟩ := cut_marks w.1 hj
  have h7 := cut_revealed (c := c) hw.2 hw.1 e
  have h8 : F.revealed = revealedLayer c w.1.1.2 w.1.2 F.geometry := revealed_eq hw.1 w.2
  rw [h8, ← e1, ← e2]
  refine h7.trans ?_
  unfold cutConst
  rw [e3, e4]

/-- `S44.Q13_constant`, with the return of the clock (`S44.Q17_return`). -/
theorem Q13_constant_of (h1 : CriticalFK.S44.Q13_transport) (h2 : CriticalFK.S44.CritMap_exists) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_loops) (h6 : CriticalFK.S43.U6_1a) (h7 : CriticalFK.S44.Q17_return) : CriticalFK.S44.Q13_constant :=
  constant_of (Q13_constant_raw_of h1 h2 h3 h4 h6) h7 h1

end CriticalFK.P465
