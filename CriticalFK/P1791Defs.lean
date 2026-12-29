import CriticalFK.P1695Plan
import CriticalFK.P1791Short

/-! P1791: `P1695.Gap5` is not provable as stated: a repaired run may have source seeds which are 1 or larger, and
the finite maps read a seed modulo 1 only. Here: the statement with the missing clause `Short` of `P1791Short`, a property of the limit tree. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1791
open I01 P560 P1695

/-- `P1695.Gap5` for trees with this clause. -/
def Gap5Repaired : Prop :=
  P560.Gap1 → P1695.Gap1 → ∀ (c : FiniteChartCode) (e : S12.Address) P x m t t' P' x' m' C a a' v v', Short t → Short t' →
    Spot c P x m t C e a v → Spot c P' x' m' t' C e a' v' → P1153.path v = P1153.path v' → v.2.2.2.1 = v'.2.2.2.1

end CriticalFK.P1791
