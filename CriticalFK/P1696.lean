import CriticalFK.P1696Take
import CriticalFK.P1696Give
import CriticalFK.P1696Rank

/-! P1696: `P560.Gap7`: everything below the first node of a named branch, when its route is known. The children of the two nodes have the same
perimeters, since these are the jump sizes of the common path in decreasing order. Each branch below a child is given by the cut or by a named caller
below; in the other run the given tree stands at some address, and there is only one address with this perimeter. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1696
open S08 I01 P1153 P1159 P1163 P560

theorem rekey_rekey (n k : ℕ) (v : Unit ⊕ S12.PrimaryNode) : rekey n (rekey k v) = rekey n v := by cases v <;> rfl

theorem below_cons (a : S12.Address) (k : ℕ) (s : S12.Address) : below a (k :: s) = below (P873.child a k) s := by
  unfold below P873.child
  by_cases h : a = [] <;> simp [h]

theorem children_eq {a a' : S12.Address} {t t' : S12.PrimaryInput} (h : ∀ k, subtree (P873.child a k) t = subtree (P873.child a' k) t') :
    childrenOf (subtree a t) = childrenOf (subtree a' t') := by
  funext b
  cases b with
  | nil => rfl
  | cons k s =>
    have h1 := congrArg (rekey (Encodable.encode (k :: s))) (congrFun (h k) s)
    simp only [subtree, rekey_rekey] at h1
    simp only [childrenOf, List.cons_ne_nil, ite_false, subtree, below_cons]
    exact h1

/-- **Everything below the first node of a named branch.** Of the premise only `Tiling` is used. -/
theorem Gap7_of : CriticalFK.P560.Gap7 := by
  intro h1 c _ e P x m P' x' m' t t' C f f' tw hp
  obtain ⟨H, g, hF⟩ := tw.run.base
  obtain ⟨H', g', hF'⟩ := tw.run'.base
  have ht := tw.run.fine
  have ht' := tw.run'.fine
  obtain ⟨v, hv, -⟩ := ht.good.node (f e)
  obtain ⟨v', hv', -⟩ := ht'.good.node (f' e)
  have root : ∀ {a : S12.Address} {t : S12.PrimaryInput} {v}, t a = .inr v → pathOf (subtree a t) = path v := by
    intro a t v hv
    have h0 : below a [] = a := by unfold below; split_ifs with h <;> simp [h]
    unfold pathOf
    rw [subtree, h0, hv]; rfl
  have hpath : path v = path v' := by rw [← root hv, ← root hv']; exact hp
  refine children_eq fun k => ?_
  have hsize := perims_eq g hF ht g' hF' ht' hv hv' hpath k
  have hX := give tw.run h1.1 tw.mem tw.at_ k
  have hX' : Given c C e (fun g => subtree (f' g) t') (subtree (P873.child (f e) k) t) := by
    rcases hX with h | ⟨g, hg, hab, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨g, hg, hab, h.trans (tw.below g hg hab)⟩)
    · exact .inr (.inr h)
  have hpos : 0 < P594.perimOf (subtree (P873.child (f e) k) t []) := by
    obtain ⟨w, hw, -, hs, -⟩ := ht.good.node (P873.child (f e) k)
    rw [perimOf_root, hw]; exact hs
  obtain ⟨l, hl⟩ := take tw.run' (fun g _ _ => ⟨f' g, rfl⟩) hX' hpos
  have h2 : P594.perimOf (t' (P873.child (f' e) k)) = P594.perimOf (t' l) := by
    rw [← hsize, ← perimOf_root, hl, perimOf_root]
  rw [hl, same_address ht' h2]

end CriticalFK.P1696
#print axioms CriticalFK.P1696.Gap7_of
