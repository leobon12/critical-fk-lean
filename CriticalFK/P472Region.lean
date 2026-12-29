import CriticalFK.P472Pair
import CriticalFK.P106Field
import CriticalFK.P100Child

/-! P472, part 15: **the cuts are read from the curve alone.** Up to the chart of the parent, each recorded cut is one of the model cuts
`P106.Vd k g`; its time is `P106.ct`, and its field is the field of the parent in a chart which is measurable in the curve. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P472
open CriticalFK.S05 P114
open S04 (DiskAut autMap)
open P88 (moved act)
open MoT.Anc6 (ofStrip)
open P112 (Marks)
open P106 (Gen d0 Vd Gd ct WW BW fc)

variable {d : MarkedD} {g : Geometry} {γ : ℝ}

/-- Two charts of one region differ by an automorphism. -/
theorem two_charts {U : Set ℂ} {F G : ℂ → ℂ} (hF : IsComponentChart U F) (hG : IsComponentChart U G) :
    ∃ θ : DiskAut, ∀ z ∈ Metric.ball (0 : ℂ) 1, F (autMap θ z) = G z := by
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z ∈ U := fun z hz => hG.2.mapsTo hz
  have hd : DifferentiableOn ℂ (fun z => inverseChart F (G z)) (Metric.ball 0 1) := (P104.inverse_diff hF).comp hG.1 hin
  have hb : BijOn (fun z => inverseChart F (G z)) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => (P112.inv_spec hF (hin z hz)).1, fun z hz w hw he => ?_, fun y hy => ?_⟩
    · have h1 := congrArg F he
      simp only at h1
      rw [(P112.inv_spec hF (hin z hz)).2, (P112.inv_spec hF (hin w hw)).2] at h1
      exact hG.2.injOn hz hw h1
    · obtain ⟨z, hz, e⟩ := hG.2.surjOn (hF.2.mapsTo hy)
      refine ⟨z, hz, hF.2.injOn (P112.inv_spec hF (hin z hz)).1 hy ?_⟩
      rw [(P112.inv_spec hF (hin z hz)).2, e]
  obtain ⟨θ, hθ⟩ := P100.exists_aut_ball hd hb
  exact ⟨θ, fun z hz => by rw [← hθ hz]; exact (P112.inv_spec hF (hin z hz)).2⟩

/-! ### From the model marks to the marks of the parent -/

/-- The passage. -/
def Nd (d : MarkedD) (q : ℂ) : ℂ := Ma d (S04.uncayley q)

theorem nd_diff (hd : Marks d) : DifferentiableOn ℂ (Nd d) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ S04.uncayley (Metric.ball 0 1) := by have := P88.conf_uncayley.diff; rwa [P104.ptsD] at this
  exact DifferentiableOn.comp (t := QuantumZipper.H) (fun z hz => (ma_diff hd (le_of_lt hz)).differentiableWithinAt) h1
    fun z hz => P88.conf_uncayley.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz))

theorem unc_bij : BijOn S04.uncayley (Metric.ball 0 1) QuantumZipper.H := by
  refine ⟨fun z hz => P88.conf_uncayley.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz)), fun z hz w hw e => ?_, fun w hw => ?_⟩
  · rw [← P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 hz)), e, P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 hw))]
  · exact ⟨S04.cayley w, P106.cayley_bij.mapsTo hw, P88.uncayley_cayley (le_of_lt hw)⟩

theorem nd_bij (hd : Marks d) : BijOn (Nd d) (Metric.ball 0 1) (Metric.ball 0 1) := (ma_bij hd).comp unc_bij

theorem nd_aut (hd : Marks d) : ∃ A : DiskAut, EqOn (Nd d) (autMap A) (Metric.ball 0 1) := P100.exists_aut_ball (nd_diff hd) (nd_bij hd)

theorem m0 : Marks d0 := P107.marks 0

theorem target_nd (hd : Marks d) (hg : Gen g) (s : ℝ≥0) : targetComponent d g s = Nd d '' targetComponent d0 g s := by
  rw [target_ma hd hg, show targetComponent d0 g s = S04.cayley '' P106.dom g s from P106.target_eq 0 hg s, image_image]
  exact image_congr fun z hz => by
    unfold Nd; rw [P88.uncayley_cayley (le_of_lt (show 0 < z.im from hz.1))]

theorem compl_nd (hd : Marks d) (hg : Gen g) (s : ℝ≥0) : complementAt d g s = Nd d '' complementAt d0 g s := by
  rw [compl_ma hd hg.tame, show complementAt d0 g s = _ from P106.compl_image 0 hg.tame s, image_image]
  exact image_congr fun z hz => by
    unfold Nd; rw [P88.uncayley_cayley (le_of_lt (show 0 < z.im from hz.1))]

theorem target_ball (hd : Marks d) (hg : Gen g) (s : ℝ≥0) : targetComponent d g s ⊆ Metric.ball 0 1 :=
  (P112.comp_sub (P112.target_spec hd hg.tame s).1).trans sdiff_subset

theorem birth_nd (hd : Marks d) (hg : Gen g) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : birthTime d g (Nd d q) = birthTime d0 g q := by
  have key : ∀ s, Nd d q ∈ targetComponent d g s ↔ q ∈ targetComponent d0 g s := fun s => by
    rw [target_nd hd hg]
    exact ⟨fun ⟨w, hw, e⟩ => (nd_bij hd).injOn (target_ball m0 hg s hw) hq e ▸ hw, fun h => mem_image_of_mem _ h⟩
  exact le_antisymm (le_iInf fun s => iInf_le_of_le ⟨s.1, fun k => s.2 ((key _).1 k)⟩ le_rfl)
    (le_iInf fun s => iInf_le_of_le ⟨s.1, fun k => s.2 ((key _).2 k)⟩ le_rfl)

theorem region_nd (hd : Marks d) (hg : Gen g) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : bornRegion d g (Nd d q) = Nd d '' bornRegion d0 g q := by
  obtain ⟨A, hA⟩ := nd_aut hd
  have hsub : complementAt d0 g (birthTime d0 g q).toNNReal ⊆ IGBlueprint.D := sdiff_subset
  unfold bornRegion
  rw [birth_nd hd hg hq, compl_nd hd hg, image_congr (fun z hz => hA (hsub hz)), hA hq, ← P100.aut_comp A hsub hq]
  exact (image_congr fun z hz => hA (hsub (connectedComponentIn_subset _ _ hz))).symm

theorem cuts_nd (hd : Marks d) (hg : Gen g) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : P100.Cuts d g (Nd d q) ↔ P100.Cuts d0 g q := by
  have hB : bornRegion d0 g q ⊆ Metric.ball 0 1 := P106.cut_sub g q
  unfold P100.Cuts
  rw [birth_nd hd hg hq, region_nd hd hg hq, target_nd hd hg]
  refine and_congr ⟨fun _ => hq, fun _ => (nd_bij hd).mapsTo hq⟩ (and_congr_right fun _ => and_congr ?_ (not_congr ?_))
  · exact ⟨fun ⟨w, hw, e⟩ => (nd_bij hd).injOn (hB hw) hq e ▸ hw, fun h => mem_image_of_mem _ h⟩
  · refine ⟨fun h => ?_, fun h => by rw [h]⟩
    exact ((nd_bij hd).injOn.image_eq_image_iff hB (target_ball m0 hg _)).1 h

/-- Every recorded cut is a model cut. -/
theorem exists_index (hd : Marks d) (hg : Gen g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut γ d g n = some x) :
    ∃ k, Vd k g ∧ ct (rationalPoint k) g = x.time ∧ Nd d '' bornRegion d0 g (rationalPoint k) = bornRegion d g (rationalPoint n) := by
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  obtain ⟨hc, -, rfl⟩ := P100.raw_iff.1 hx
  obtain ⟨q, hq, e⟩ := (nd_bij hd).surjOn hc.1
  rw [← e] at hc
  have h0 := (cuts_nd hd hg hq).1 hc
  have hp := h0.probe m0 hf
  set k := firstProbe (bornRegion d0 g q) with hk
  obtain ⟨c1, c2, -⟩ := P100.raw_iff.1 (h0.raw m0 hf γ)
  have hr : bornRegion d0 g (rationalPoint k) = bornRegion d0 g q := h0.region_eq m0 hf hp
  have hb : birthTime d0 g (rationalPoint k) = birthTime d0 g q := h0.birth_eq m0 hf hp
  refine ⟨k, (P106.Vd_iff hg k).2 ⟨c1.1, c1.2.1, c1.2.2.1, c2, c1.2.2.2⟩, ?_, ?_⟩
  · show (P106.BT (rationalPoint k) g).toNNReal = (birthTime d g (rationalPoint n)).toNNReal
    rw [← P106.BT_eq hg c1.1, hb, ← e, birth_nd hd hg hq]
  · rw [hr, ← region_nd hd hg hq, e]

/-- Every model cut is a recorded cut. -/
theorem of_index (γ : ℝ) (hd : Marks d) (hg : Gen g) {k : ℕ} (hv : Vd k g) : ∃ n x, rawCut γ d g n = some x ∧ x.time = ct (rationalPoint k) g ∧
    Nd d '' bornRegion d0 g (rationalPoint k) = bornRegion d g (rationalPoint n) := by
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  obtain ⟨a1, a2, a3, -, a5⟩ := (P106.Vd_iff hg k).1 hv
  have hc := (cuts_nd hd hg a1).2 ⟨a1, a2, a3, a5⟩
  have hp := hc.probe hd hf
  refine ⟨_, _, hc.raw hd hf γ, ?_, ?_⟩
  · show (birthTime d g (rationalPoint _)).toNNReal = (P106.BT (rationalPoint k) g).toNNReal
    rw [← P106.BT_eq hg a1, hc.birth_eq hd hf hp, birth_nd hd hg a1]
  · rw [hc.region_eq hd hf hp, region_nd hd hg a1]

/-! ### The field of a cut -/

/-- The chart of the model cut in the half-plane. -/
def Rk (k : ℕ) (g : Geometry) (z : ℂ) : ℂ := Complex.exp (fc k g (Complex.log z))

theorem rk_conf (k : ℕ) (g : Geometry) : Conf (Rk k g) hWin hWin := S06O2.conf_exp.comp ((P106.fc_conf k g).comp S06P9.conf_log)

theorem rk_meas (k : ℕ) (z : ℂ) : Measurable fun g => Rk k g z := Complex.measurable_exp.comp (P106.fc_meas k _)

theorem rk_eq (hg : Gen g) {k : ℕ} (hv : Vd k g) {z : ℂ} (hz : z ∈ points hWin) :
    Rk k g z = S04.uncayley (S05M2.rmap (WW (rationalPoint k) g) (rationalPoint k) (S04.cayley z)) := by
  have h1 := (P106.Gd_iff hg k).2 hv
  have hz0 : z ≠ 0 := fun k => by have : 0 < z.im := hz; rw [k] at this; exact lt_irrefl _ this
  have h2 : S04.compactify (Complex.log z) = S04.cayley z := by rw [P107.compact_exp, Complex.exp_log hz0]
  unfold Rk fc
  rw [ite_eq_left h1, h2, Complex.exp_log]
  have h3 := (S05M2.rmap_isNorm (P106.cut_disky hg hv)).1.2.mapsTo (P106.cayley_bij.mapsTo (show z ∈ QuantumZipper.H from hz))
  rw [show points (S05M2.cpt (WW (rationalPoint k) g) (rationalPoint k)) = bornRegion d0 g (rationalPoint k) from P106.BW_eq hg hv.1] at h3
  intro h4
  have h5 := unc_bij.mapsTo (P106.cut_sub g _ h3)
  rw [h4] at h5; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h5)

/-- The field of a cut in the half-plane. -/
def kc (x : PinchDisk S05.D) : HField := ofStrip 2 x.disk.1.1

theorem kc_eq (hd : Marks d) (hg : Gen g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    kc x = chg 2 hWin (x.chart ∘ S04.cayley) (unitField 2 d.1.1) := by
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  obtain ⟨hc, -, rfl⟩ := P100.raw_iff.1 hx
  have hC := P100.Cht.conf (hc.chart hd hf) hc.sub
  have h1 : Conf S04.compactify quantumStrip dWin := P88.conf_cayley.comp S06O2.conf_exp
  show chg 2 hWin Complex.log (chg 2 quantumStrip (componentChart (bornRegion d g (rationalPoint n)) ∘ S04.compactify) (unitField 2 d.1.1)) = _
  rw [chg_comp 2 (hC.comp h1) S06P9.conf_log]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) _
  have hz0 : z ≠ 0 := fun k => by have : 0 < z.im := hz; rw [k] at this; exact lt_irrefl _ this
  show componentChart _ (S04.cayley (Complex.exp (Complex.log z))) = componentChart _ (S04.cayley z)
  rw [Complex.exp_log hz0]

/-- **The field of a cut, up to an automorphism.** -/
theorem cut_rep (hd : Marks d) (hg : Gen g) {n k : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hv : Vd k g)
    (e : Nd d '' bornRegion d0 g (rationalPoint k) = bornRegion d g (rationalPoint n)) :
    ∃ θ : DiskAut, chg 2 hWin (Rk k g) (Kf d) = moved 2 θ (kc x) := by
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  have hN := (S05M2.rmap_isNorm (P106.cut_disky hg hv)).1
  rw [show points (S05M2.cpt (WW (rationalPoint k) g) (rationalPoint k)) = bornRegion d0 g (rationalPoint k) from P106.BW_eq hg hv.1] at hN
  have hB : bornRegion d0 g (rationalPoint k) ⊆ Metric.ball 0 1 := P106.cut_sub g _
  have hG : IsComponentChart (bornRegion d g (rationalPoint n)) (Nd d ∘ S05M2.rmap (WW (rationalPoint k) g) (rationalPoint k)) := by
    refine ⟨(nd_diff hd).comp hN.1 fun z hz => hB (hN.2.mapsTo hz), ?_⟩
    rw [← e]
    exact BijOn.comp ⟨fun z hz => mem_image_of_mem _ hz, (nd_bij hd).injOn.mono hB, fun z hz => hz⟩ hN.2
  have hc := (P100.raw_iff.1 hx).1
  have hch : x.chart = componentChart (bornRegion d g (rationalPoint n)) := by rw [(P100.raw_iff.1 hx).2.2]; rfl
  have hF := hc.chart hd hf
  obtain ⟨θ, hθ⟩ := two_charts (F := x.chart) (hch ▸ ⟨hF.diff, hF.bij⟩) hG
  refine ⟨θ, ?_⟩
  have hC : Conf x.chart dWin dWin := hch ▸ P100.Cht.conf hF hc.sub
  unfold Kf P88.moved
  rw [kc_eq hd hg hx, chg_comp 2 (Mb_conf _) (rk_conf k g), chg_comp 2 (hC.comp P88.conf_cayley) (P88.conf_act θ)]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) _
  show Mb (d.1.2, d.2) (Rk k g z) = x.chart (S04.cayley (act θ z))
  rw [act_map θ hz, hθ _ (P106.cayley_bij.mapsTo (show z ∈ QuantumZipper.H from hz)), Mb_eq hd, rk_eq hg hv hz]
  rfl

end CriticalFK.P472
