import CriticalFK.P660Plan
import CriticalFK.P872Step

/-! Finite correspondence and the geometric endpoints needed for P660.Gap4. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P1175
open I01 S03 S48 ST1 P660

/-- A metric hypothesis on corresponding individual darts. -/
def BesideRel {n m : ℕ+} {M : Decorated n} {N : Decorated m}
    (η : ℝ) (R : TutteSide M → TutteSide N → Prop)
    (f : FlagSphere M.1.val → ST3.Sphere) (g : FlagSphere N.1.val → ST3.Sphere) : Prop :=
  (∀ u p q, dist (f (flagInclusion _ u p)) (f (flagInclusion _ u q)) < η) ∧
  ∀ s s', R s s' → ∃ v, Attached M s v ∧
    ∃ p' ∈ tutteSideTrace N s', ∃ q, dist (f (flagInclusion _ v q)) (g p') < η

/-- Correspondence of the disk and its named frame, without any coin hypothesis. -/
def StateMatch {n m : ℕ+} {M : Decorated n} {N : Decorated m}
    (R : TutteSide M → TutteSide N → Prop) (φ : Equiv.Perm ℕ)
    (z : PeelState M) (z' : PeelState N) : Prop :=
  P659.DiskRel R z.disk z'.disk ∧ z'.frame = P659.frameMap φ z.frame

/-- The finite induction statement; it does not assert any metric estimate or ring correspondence. -/
def TraceMatch {k k' : ℕ} (x : FiniteSample k) (x' : FiniteSample k')
    (R : TutteSide (representative x.1.1) → TutteSide (representative x'.1.1) → Prop)
    (φ : Equiv.Perm ℕ) (c : FanCaller (representative x.1.1))
    (c' : FanCaller (representative x'.1.1)) : Prop :=
  (∀ i e, (callerTrace x c)[i]? = some e → ∃ z, stateOf x c i = some z) ∧
  ∀ i z, stateOf x c i = some z → ∃ z', stateOf x' c' i = some z' ∧
    0 < z.disk.filling.1 ∧ StateMatch R φ z z' ∧
    ∀ e, (callerTrace x c)[i]? = some e → ∃ e', (callerTrace x' c')[i]? = some e' ∧
      IsPeelEvent x z e ∧ IsPeelEvent x' z' e' ∧ P872.Exact z.disk ∧
      e.step = e'.step ∧ P659.DiskRel R e.child e'.child ∧
      P659.DiskRel R e.after.disk e'.after.disk

/-- A slice flag has a corresponding selected flag in the other slice. -/
def PanelRel {n m : ℕ+} {M : Decorated n} {N : Decorated m}
    (R : TutteSide M → TutteSide N → Prop) (r : RingPanel M) (r' : RingPanel N) : Prop :=
  r.outer = r'.outer ∧ ∀ lo hi t, t ∈ r.sliceFlags lo hi →
    ∃ u u', triangleOf M t = triangleOf M u ∧ R (.inl u) (.inl u') ∧
      u' ∈ r'.sliceFlags lo hi

end CriticalFK.P1175
