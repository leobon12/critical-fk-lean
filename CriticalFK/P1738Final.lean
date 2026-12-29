import CriticalFK.P1738Own
import CriticalFK.P1738Limit
import CriticalFK.P1682Plan

/-! P1738: **`P1682.Gap6`**: order of the cuts of one caller, and of the slices of one ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1738
open I01 S08 P965 P1153 P1645 P1680 P1682

/-- The sums of `Gone`, over the list. -/
theorem gone_hit {h : ℕ} {m : MosaicMarks} {w : S12.SidePath} {c : Lows} {d : ℤ} (H : Gone h m w c d) (s : F14.Side) (X : ℝ) (hX : X ≠ 0) :
    hit (limLow h m w) s X c = if X = limLow h m w s .start .start then d else 0 := by
  have h1 := H s X hX
  rw [Finset.sum_filter] at h1
  rw [start_low, ← h1, hit, ← Fin.sum_univ_fun_getElem]
  rfl

/-- **`P1682.Gap6`.** The premises are the named statements `S48.TreeExists`, `S48.FanTheorem`. -/
theorem Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1682.Gap6 := by
  intro Ω _ p hp hm h
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hD : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Distinct z.2 := Measure.quasiMeasurePreserving_snd.ae distinct_ae
  filter_upwards [P1644.set3_ae hT hF hp hm, P1674.Gap1_of hT hF Ω p hp hm h, hD] with z S hL D hadm l hl hok hk
  refine ⟨fun n a v hv hf c d H => ?_, fun h0 => ?_⟩
  · obtain ⟨j, hj⟩ := (snap_ev S D hv hf hadm (hL hadm n a v hv hf).2).exists
    exact snap_own hj hl hok hk (gone_hit H)
  · obtain ⟨j, hj⟩ := hadm.exists
    exact central_zero hj hl hk h0

end CriticalFK.P1738
#print axioms CriticalFK.P1738.Gap6_of
