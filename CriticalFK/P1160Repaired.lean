import CriticalFK.P1160
import CriticalFK.P1158Defs

/-! P1160: a strong hole is also a hole in the repaired sense of P1158, so holes in that sense exist too. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CriticalFK.P1160
open I01 P594

theorem Strong.hole_repaired {c : FiniteChartCode} {P : ℝ} {l : S12.Address} {w : PalmSample × MosaicMarks}
    (h : Strong c P l w) : P1158.IsHole c P l w := by
  obtain ⟨h1, d, hd, -, i, p, hp, hi, hdart, -⟩ := id h
  exact ⟨h1, d, hd, fun q hq e he hs => h.request_flags hd hq he fun _ ht => hs ht, i, p, hp, hi, hdart⟩

/-- `P594.HoleExists` with the repaired holes. -/
theorem holes_repaired (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (n : ℕ → ℕ) (Ω : Type)
    [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (hx : IsSurfaceBlocks (.unit n) x T F L) (c : FiniteChartCode) (hr : HasReservoir c) :
    ∀ᵐ z ∂allChartMeasure x.primary c, ∀ E : Finset S12.Address,
      ∃ l, (∀ e ∈ E, ¬ l <+: e) ∧ 0 < (x.primary.limit z.1).perimeter l ∧
        ∀ᶠ j in atTop, P1158.IsHole c (x.primary.scale j) l (x.primary.finite j z.1,z.2) := by
  filter_upwards [strong_ae h1 h3 hx.1.1 c hr] with z ⟨_, z2⟩ E
  obtain ⟨l, q1, q2, q3⟩ := z2 E
  exact ⟨l, q1, q2, q3.mono fun j hj => hj.hole_repaired⟩

end CriticalFK.P1160
#print axioms CriticalFK.P1160.holes_repaired
