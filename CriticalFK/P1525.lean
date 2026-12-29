import CriticalFK.P1292Plan
import CriticalFK.P1589Tree

/-! P1525: the trees below two fresh roots over corresponding disks are equal. The sign of the root is not seen
below the root (`P1292.freshTree_sign`), so it is put to `false`: then both root directions are `false` and
`P1589.tree_eq` compares all nodes, missing nodes and children of perimeter zero included. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1525
open I01

theorem callerTree_map {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))
    (P unit : ℝ) (a : S12.Address) :
    callerTree x c P unit a =
      ((descendCaller x c a).map (fun e => callerNode x e (Encodable.encode a) P unit)).elim (.inl ()) .inr := by
  unfold callerTree
  cases descendCaller x c a <;> rfl

theorem Gap2_of : P1292.Gap2 := by
  intro k l x y S twist hM D E hDE hb hD hE hlD hlE s P unit a ha
  rw [P1292.freshTree_sign x D s false P unit a ha, P1292.freshTree_sign y E s false P unit a ha,
    callerTree_map, callerTree_map]
  have h : P1589.Rel S twist (freshCaller x D false) (freshCaller y E false) :=
    P1589.fresh_rel hM hDE hb false rfl
  rw [P1589.tree_eq hM h ⟨P656.fresh_valid D hD false, hlD⟩ ⟨P656.fresh_valid E hE false, hlE⟩]

#print axioms Gap2_of
end CriticalFK.P1525
