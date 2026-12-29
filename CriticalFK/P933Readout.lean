import CriticalFK.P933ForkData

/-! Restart first, then identify an a.e. raw-split representative. In
particular, the raw split at the separating time is never used. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P933
open S07

def restarted (z : S05.LengthPath) (t : ℝ≥0) : S05.LengthPath :=
  ⟨fun r => z.val (t + r), z.property.comp_of_monotone_of_continuous
    (fun _ _ h => add_le_add le_rfl h) (continuous_const.add continuous_id)⟩

/-- The readout bridge is local to this selected disk. It is deliberately not
an assumption that the legacy reader agrees with the a.e. reader on all inputs. -/
def TailRaw {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t) : Prop :=
  S05.lengthReadout 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) =
      P475.pathReadout 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) ∧
    ∀ᵐ s : ℝ, 0 < s →
      (redirected z c a u w).2.val (t + s.toNNReal) =
        P475.rawSplit 2 (childDisk c a u w t D.ch)
          (childGeometry c a u w t D.ch) s.toNNReal

theorem tail_of_raw {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (H : TailRaw D) : ∀ r, t ≤ r →
      (redirected z c a u w).2.val r = (selectedChild c a u w t).2.val (r - t) := by
  have he : P475.pathReadout 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch) = restarted (redirected z c a u w).2 t :=
    P474.length_path_of H.2
  intro r hr
  rw [selectedChild_eq D]
  change _ = (S05.lengthReadout 2 (childDisk c a u w t D.ch)
    (childGeometry c a u w t D.ch)).val (r - t)
  rw [H.1, he]
  change _ = (redirected z c a u w).2.val (t + (r - t))
  rw [add_tsub_cancel_of_le hr]

end CriticalFK.P933
