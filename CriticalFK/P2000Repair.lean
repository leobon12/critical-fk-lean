import CriticalFK.P1948Plan
import CriticalFK.P1311Estimate

/-! P2000: the repaired text of `P1948.Gap2`: the start flag of the marked loop has bit false. With bit true and equal
perimeters the cut can be read with the colours exchanged. Almost every sample has bit false: `bits`. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P2000
open I01 P1948

/-- `P1948.Gap2` for a start flag with bit false. -/
def Gap2 : Prop :=
  ∀ (X : PalmSample) (a : S12.Address) (d : FanCaller (ST1.representative X.2.1.1.1)) (J : JoinedDisk d.disk.filling.1 d.disk.filling.2),
    X.2.2.2 = false →
    finiteCaller X a = some d → d = freshCaller X.2.1 d.disk true → 0 < d.disk.filling.1 → joinedDisk d.disk.filling.2 = some J →
      ∀ T, reading (J.sample,localizedDiskSeeds X.2.1 d.disk J) (freshCaller (J.sample,localizedDiskSeeds X.2.1 d.disk J) J.interior true) T =
        reading X.2.1 d T

theorem repaired_of_old (h : P1948.Gap2) : Gap2 := fun X a d J _ => h X a d J

/-- Almost every sample has a start flag with bit false, at all sizes at once. -/
theorem bits {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    ∀ᵐ ω ∂x.primary.law, ∀ j, (x.primary.finite j ω).2.2.2 = false := by
  refine ae_all_iff.2 fun j => ?_
  obtain ⟨-,hj,hl⟩ := hx.1.1.1.2.1 j
  have h := P1311.start_bit (x.primary.scale j)
  rw [← hl] at h
  exact ae_of_ae_map hj.aemeasurable h

end CriticalFK.P2000
#print axioms CriticalFK.P2000.repaired_of_old
#print axioms CriticalFK.P2000.bits
