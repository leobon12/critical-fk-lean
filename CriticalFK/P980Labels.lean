import CriticalFK.P980Data
import CriticalFK.P474ChildImages

/-! Orientation conventions and the canonical preimage of the child target. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P980
open S07 P933

variable {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
  {w : P474.FieldInput} {t : ℝ≥0}

theorem CrossingChild.offspring (R : CrossingChild c a u w t) :
    (S44.branchInField w.1 c w.2).exploration.offspring R.index = some R.ch := by
  change (S05.rawCut 2 w.1 (inputGeometry c w) R.index).map
    (S05.pinchChild 2 w.1 (inputGeometry c w)) = some R.ch
  rw [R.raw_eq, Option.map_some, R.pinched]

theorem CrossingChild.target_mem (R : CrossingChild c a u w t)
    (hd : P112.Marks w.1) (hg : P100.Fair (inputGeometry c w)) :
    (childDisk c a u w t R.ch).2 ∈ S04.boundaryCircle := by
  have hx : R.ch.disk.2 ∈ S04.boundaryCircle := by
    rw [R.pinched]
    exact (P112.pinch_run hd hg.1 hg.2 R.raw_eq).2.2.1
  exact P91.label_mem _ hx _

theorem preimage_of_injective (R : CrossingChild c a u w t)
    (H : ForkSetup z c a u w)
    (hl : R.ch.chart (childDisk c a u w t R.ch).2 = (redirectDisk z a u w).2)
    (hi : InjOn R.ch.chart S04.boundaryCircle) :
    (childDisk c a u w t R.ch).2 =
      S05.primePreimage R.ch.chart (redirectDisk z a u w).2 := by
  have hC := P147.child_chart H.marks H.fair.1 H.fair.2 R.offspring
  have hq := R.target_mem H.marks H.fair
  obtain ⟨hp, he⟩ := P112.prime_spec hC ⟨_, hq, hl⟩
  exact hi hq hp (hl.trans he.symm)

/-- At a negative crossing the left label needs one full turn; the right
label already uses the incoming-prime orientation. -/
theorem crossing_prime (R : CrossingChild c a u w t)
    (hc : Crossing (P474.inputPath c w) a u t) :
    R.ch.prime (u - sidePath (P474.inputPath c w) a t) =
      (childDisk c a u w t R.ch).2 := by
  rw [P474.offspring_prime R.offspring, R.negative, R.side_eq, R.perimeter]
  change S04.boundaryLabel _ _ _ = S04.boundaryLabel _ _ (S44.cutLabel _ _ _ _)
  have hd : sideLeft (P474.inputPath c w) a t -
      sidePath (P474.inputPath c w) a t ≠ 0 :=
    (sub_pos.2 (hc.2.1.trans hc.2.2.1)).ne'
  cases a
  · simp only [S07.toBool, bne_self_eq_false, Bool.false_eq_true, ite_false, S44.cutLabel]
    rw [← P91.label_add_one]
    congr 1
    field_simp
    ring
  · simp [S07.toBool, S44.cutLabel]

theorem parent_point_label (P : P228.Parent w.1 z) (a : S07.Side) (u : ℝ) :
    (parentComponent w.1).point (toBool a) u = (redirectDisk z a u w).2 := by
  rw [P.point_eq, P.target, P114.label_add P.total P.length P.source]
  change S04.boundaryLabel _ _ _ = S04.boundaryLabel _ _ (S44.sideLabel z a u)
  congr 1
  cases a <;> simp only [S07.toBool, Bool.false_eq_true, ite_false, ite_true, S44.sideLabel] <;> ring

theorem label_of_contact (P : P228.Parent w.1 z) (R : CrossingChild c a u w t)
    (hc : Crossing (P474.inputPath c w) a u t)
    (he : R.ch.image (u - sidePath (P474.inputPath c w) a t) =
      (parentComponent w.1).point (toBool a) u) :
    R.ch.chart (childDisk c a u w t R.ch).2 = (redirectDisk z a u w).2 := by
  rw [← crossing_prime R hc]
  exact he.trans (parent_point_label P a u)

end CriticalFK.P980
