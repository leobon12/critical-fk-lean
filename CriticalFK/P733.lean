import CriticalFK.P733Chart
import CriticalFK.P468Plan

/-! P733: the disk of a cut region with its incoming prime, and the cell with its mark 0 or infinity,
agree under every root-invariant test. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical ENNReal NNReal
namespace CriticalFK.P733
open S44 P25 P468 S05
open N5_3Fin (ofRound)
open MoT.Anc6 (toStrip ofStrip)
open S04 (DiskAut autMap)
open P88 (moved act autI)

/-- The identity as an automorphism of the disk. -/
def idA : DiskAut := ⟨(0, 1), by simp, by simp⟩

theorem idA_map (z : ℂ) : autMap idA z = z := by
  rw [P88.autMap_def]; simp [idA]

/-- The mark of a cell in the closed disk: `-1` is the point 0, `1` is infinity. -/
theorem round_mark (e : Bool) : ofRound (if e then -1 else 1) = if e then IGBlueprint.pt 0 else pole := by
  cases e
  · simp [ofRound]
  · have h : (-1 : ℂ) ≠ 1 := by norm_num
    simp [ofRound, h, QuantumZipper.CA.cayleyInv]

theorem mark_norm (e : Bool) : ‖(if e then -1 else 1 : ℂ)‖ = 1 := by cases e <;> simp

/-- The field of the cut region is the field of the cell, moved by the transition automorphism. -/
theorem field_eq {d : MarkedD} (hd : P112.Marks d) {G : SphereMap} (hG : Gd G)
    {F : ℂ → ℂ} {θ : DiskAut} (hθ : ∀ z : ℂ, ‖z‖ ≤ 1 → F (autMap θ z) = cellDisk d G z)
    (u : S04.DiskField) {h : HField}
    (hh : h = chg 2 hWin (localCoord G) (chg 2 hWin (localCoord (parentChart d)) u)) :
    toStrip 2 (moved 2 (autI θ) h) = chg 2 quantumStrip (F ∘ S04.compactify) u := by
  have hGc : Conf (localCoord G) hWin hWin := ⟨hG.diff, hG.injOn, fun z hz => (hG.coe hz).1⟩
  have hM : EqOn (localCoord (parentChart d)) (P114.Ma d) (points hWin) :=
    fun z hz => P114.ma_chart hd (le_of_lt hz)
  have hMc : Conf (P114.Ma d) hWin dWin :=
    P101.conf_mo hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)
  have hA := P88.conf_act (autI θ)
  rw [hh, S03S2.chg_congr' 2 hM, chg_comp 2 hMc hGc]
  unfold toStrip moved
  rw [chg_comp 2 (hMc.comp hGc) hA, chg_comp 2 ((hMc.comp hGc).comp hA) S06P9.conf_exp]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) u
  have hw : ‖S04.cayley (Complex.exp z)‖ < 1 := P88.cayley_lt (S06P9.conf_exp.maps hz)
  have hb := P88.autMap_lt (autI θ) hw
  change P114.Ma d (localCoord G (S04.uncayley (autMap (autI θ) (S04.cayley (Complex.exp z))))) =
    F (S04.cayley (Complex.exp z))
  rw [← cellDisk_ball hd hG (mem_ball_zero_iff.2 hb), ← hθ _ hb.le, P88.autMap_autI θ hw.le]

/-- **Two charts of the same rooted disk.** -/
theorem Gap7_of : CriticalFK.P468.Gap7 := by
  intro c w ω H T N s σ v hv hA hB j ch hj he hr f hf
  have hd := H.marks
  have hG := cell_gd T N hv
  have hreg : v.region = V v.chart := rfl
  obtain ⟨-, -, hp1, hp2⟩ := P112.pinch_run hd H.gen.tame H.gen.full0 hj
  -- the selected chart of the cut region
  have hF : P112.Cht (P114.Ma w.1 '' V v.chart) ch.chart := by
    obtain ⟨hc, -, rfl⟩ := P100.raw_iff.1 hj
    have h := hc.chart hd ⟨H.gen.tame, H.gen.full0⟩
    rw [← hreg, ← he, rawCut_image hd ⟨H.gen.tame, H.gen.full0⟩ hj]
    exact h
  have hdisk : ch.disk.1 = pulledDisk 2 w.1.1.1 ch.chart := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
    rfl
  have hU : P114.Ma w.1 '' V v.chart ⊆ IGBlueprint.D := by
    rintro _ ⟨z, hz, rfl⟩
    rw [P104.ball_eq]
    exact (P114.ma_bij hd).mapsTo (hG.V_sub hz)
  obtain ⟨θ, hθ⟩ := P100.chart_aut idA hF (cellDisk_cht hd hG) hU (by simp [idA_map])
  replace hθ : ∀ z : ℂ, ‖z‖ ≤ 1 → ch.chart (autMap θ z) = cellDisk w.1 v.chart z :=
    fun z hz => (hθ z hz).trans (idA_map _)
  set e := decide (Even σ.length)
  set x : ℂ := if e then -1 else 1 with hx
  have hx1 : ‖x‖ = 1 := mark_norm e
  set p := incomingPrime w.1 (sampleGeometry c w) ch
  have hp : ‖p‖ = 1 := hp1
  -- the incoming prime is the mark of the cell
  have hxp : autMap (autI θ) p = x := by
    have hq := P88.autMap_le (autI θ) hp.le
    refine cellDisk_inj hd hG (mem_closedBall_zero_iff.2 hq) (mem_closedBall_zero_iff.2 hx1.le) ?_
    rw [← hθ _ hq, P88.autMap_autI θ hp.le, hp2]
    have h : IGBlueprint.pt ch.root = IGBlueprint.pt (cellDisk w.1 v.chart x) := by
      rw [pt_cellDisk hd hG hx1.le, hx, round_mark]
      exact hr
    exact OnePoint.coe_injective h
  have hfield := field_eq hd hG hθ (unitField 2 w.1.1.1) (cell_charted hv).field
  have e1 : ofStrip 2 (toStrip 2 v.duo.1) = v.duo.1 := S06P9.ofStrip_toStrip 2 _
  have key := critical_root_moved (f := toStrip 2 v.duo.1) (by rwa [e1]) (by rwa [e1])
    (autI θ) hp.le hf
  rw [e1, hfield, hxp] at key
  change f (ch.disk.1, p) = f (S04.diskState 2 (toStrip 2 v.duo.1), x)
  rw [hdisk]
  exact key.symm

end CriticalFK.P733
#print axioms CriticalFK.P733.Gap7_of
