import CriticalFK.S49DefsTree
import CriticalFK.P439Match
import CriticalFK.P430Quant

/-! P612: the points used when the opening mark is moved. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P612

theorem fine_of_fineLengths {h : HField} (H : S49.FineLengths h) : P439.Fine h where
  pos := fun s a b ha hab =>
    (H s).2.2.2 (Ioo a b) (fun _ hx => ha.trans_lt hx.1)
      isOpen_Ioo (nonempty_Ioo.2 hab)
  fin := fun s => (H s).2.1

theorem quantile_spec {h : HField} (H : S49.FineLengths h) (s : Side) {b : ℝ}
    (hb : 0 < b) (hbl : ENNReal.ofReal b < S41.len 2 s h) :
    0 < P430.q (S41.bank 2 h s) b ∧
      S41.bank 2 h s (Ioc 0 (P430.q (S41.bank 2 h s) b)) = ENNReal.ofReal b := by
  letI : IsFiniteMeasure (S41.bank 2 h s) :=
    ⟨by rw [P439.bank_all]; exact (H s).2.1⟩
  have hq : ENNReal.ofReal b < S41.bank 2 h s (Ioi 0) := by
    rwa [P439.bank_Ioi]
  exact ⟨(P430.q_mem hq hb).1, P430.q_len (H s).2.2.1 hq hb⟩

/-- The point used by `moveStart` is carried to its partner by an outside match.
The compactness and decoration assumptions are unnecessary for this part. -/
theorem pointAt_corresponds {h h' : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (H : S49.FineLengths h) (H' : S49.FineLengths h')
    (M : S41.OutsideMatch h h' K K' φ) (hK : K ⊆ IGBlueprint.H)
    (s : Side) {b : ℝ} (hb : 0 < b) (hbl : ENNReal.ofReal b < S41.len 2 s h) :
    φ (S41.pointAt 2 s b h : ℂ) = (S41.pointAt 2 s b h' : ℂ) := by
  have hb' : ENNReal.ofReal b < S41.len 2 s h' := by
    rwa [← M.total s]
  obtain ⟨hq, he⟩ := quantile_spec H s hb hbl
  obtain ⟨hq', he'⟩ := quantile_spec H' s hb hb'
  have hc := (P439.corr_real M (fine_of_fineLengths H) (fine_of_fineLengths H')
    hq hq' (he.trans he'.symm)).2
  apply hc
  intro hx
  have hx' := hK hx
  change 0 < (((s.sign * P430.q (S41.bank 2 h s) b : ℝ) : ℂ)).im at hx'
  simpa using hx'

end CriticalFK.P612
