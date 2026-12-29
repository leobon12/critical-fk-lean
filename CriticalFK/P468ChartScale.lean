import CriticalFK.P468GoodCutDil
import CriticalFK.P290Kern

/-! The median determines the change from a geometric chart to a canonical chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P468
open S41 P291 MoT.S13V

theorem chg_mul_comp (h : HField) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    chg 2 hWin (mulChart b) (chg 2 hWin (mulChart a) h) =
      chg 2 hWin (mulChart ((a * b : ℝ) : ℂ)) h := by
  rw [chg_comp 2 (conf_mul_half ha) (conf_mul_half hb)]
  congr 1
  funext z
  show (a : ℂ) * ((b : ℂ) * z) = ((a * b : ℝ) : ℂ) * z
  rw [Complex.ofReal_mul, mul_assoc]

theorem dil_rechart {h : HField} (hd : P282.Dil 2 h) {a : ℝ} (ha : 0 < a) :
    P282.Dil 2 (chg 2 hWin (mulChart a) h) := by
  intro b hb
  rw [chg_mul_comp h ha hb, hd (a * b) (mul_pos ha hb), hd a ha,
    Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
  congr 1
  funext x
  simp only [Function.comp_apply, mul_inv_rev, mul_assoc]

theorem mass_rechart {h : HField} (hd : P282.Dil 2 h) {a : ℝ} (ha : 0 < a) :
    P282.Mass 2 (chg 2 hWin (mulChart a) h) ↔ P282.Mass 2 h := by
  unfold P282.Mass
  rw [hd a ha, Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ]

theorem chg_mul_cancel (h : HField) {a : ℝ} (ha : 0 < a) :
    chg 2 hWin (mulChart ((a⁻¹ : ℝ) : ℂ)) (chg 2 hWin (mulChart a) h) = h := by
  rw [chg_mul_comp h ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne']
  have he : mulChart (1 : ℂ) = id := by
    funext z
    simp [mulChart]
  simpa only [Complex.ofReal_one, he] using chg_id 2 h

theorem dil_unrechart {h : HField} {a : ℝ} (ha : 0 < a)
    (hd : P282.Dil 2 (chg 2 hWin (mulChart a) h)) : P282.Dil 2 h := by
  have hh := dil_rechart hd (inv_pos.2 ha)
  rwa [chg_mul_cancel h ha] at hh

theorem canonical_scale {h : HField} (hd : P282.Dil 2 h) {a : ℝ} (ha : 0 < a)
    (hm : medianRadius 2 (chg 2 hWin (mulChart a) h) = 1) : a = medianRadius 2 h := by
  rw [P282.median_dil hd ha] at hm
  have hh := congrArg (fun x => a * x) hm
  rw [mul_inv_cancel_left₀ ha.ne', mul_one] at hh
  exact hh.symm

theorem goodCut_any_piece_dil {p : Cut} (hg : GoodCut 2 p) {s : Side} {q : Piece}
    (hq : PieceOn p.2 s q) : P282.Dil 2 (chg 2 hWin (localCoord q.F) p.1) := by
  obtain ⟨d, hd⟩ := hg.2.2.1
  obtain ⟨m, hm, _, he⟩ := (hd s).2.2.1 0 0 p.1 (fun _ => p.2) (raw_zero p) q hq
  have hl := goodCut_lists hg hd s
  obtain ⟨a, ha, _, hf⟩ := P290.dom_dil hl.good hq (hl.piece m hm) he.symm
  have hh := goodCut_piece_dil hg hd s hm
  rw [hl.fld m hm] at hh
  rw [show chg 2 hWin (localCoord q.F) p.1 =
      chg 2 hWin (mulChart a) (chg 2 hWin (localCoord ((d s).piece m).F) p.1) from hf 2 p.1]
  exact dil_rechart hh ha

end CriticalFK.P468

#print axioms CriticalFK.P468.goodCut_any_piece_dil
