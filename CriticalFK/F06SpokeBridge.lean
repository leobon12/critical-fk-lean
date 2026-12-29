import CriticalFK.F06ArcFaceExclusion

/-! # How the inserted spokes meet the trimmed bridges -/

namespace CriticalFK.F06

open Set Function MoT.Top.Moore MoT.Pf.S01_M4

theorem spoke_bridge_inter {X : Type*} [TopologicalSpace X]
    {S D C : Set X} {q : X} (hS : S \ {q} ⊆ interior D)
    (hC : Disjoint C (interior D)) : S ∩ C ⊆ {q} := by
  intro x hx
  by_contra hxq
  exact disjoint_left.1 hC hx.2 (hS ⟨hx.1, hxq⟩)

theorem spoke_other_bridge_disjoint {X E I : Type*} [TopologicalSpace X]
    (D S : I → Set X) (C : E → Set X) (q : I → X) (e : I → E)
    (hS : ∀ i, S i \ {q i} ⊆ interior (D i))
    (hC : ∀ f i, Disjoint (C f) (interior (D i)))
    (hq : ∀ i, q i ∈ C (e i)) (hd : Pairwise (fun f g => Disjoint (C f) (C g)))
    {i : I} {f : E} (hef : e i ≠ f) : Disjoint (S i) (C f) := by
  apply disjoint_left.2
  intro x hx hxC
  have heq : x = q i := spoke_bridge_inter (hS i) (hC f i) ⟨hx, hxC⟩
  exact disjoint_left.1 (hd hef) (hq i) (heq ▸ hxC)

/-- Distinct disjoint bridges have distinct endpoints; the two ends of one bridge are
distinct because it is an embedded arc. -/
theorem bridge_endpoints_injective {X E : Type*} [TopologicalSpace X]
    (C : E → Set X) (a b : E → X) (hC : ∀ e, IsArc (C e) (a e) (b e))
    (hd : Pairwise (fun e f => Disjoint (C e) (C f))) :
    Injective (fun i : E × Bool => if i.2 then b i.1 else a i.1) := by
  intro ⟨e, u⟩ ⟨f, v⟩ he
  dsimp only at he
  by_cases hef : e = f
  · subst f
    cases u <;> cases v <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he ⊢
    · exact (arc_endpoints_ne (hC e) he).elim
    · exact (arc_endpoints_ne (hC e) he.symm).elim
  · have heMem : (if u then b e else a e) ∈ C e := by
      cases u
      · exact (ends_mem_of_isArc (hC e)).1
      · exact (ends_mem_of_isArc (hC e)).2
    have hfMem : (if v then b f else a f) ∈ C f := by
      cases v
      · exact (ends_mem_of_isArc (hC f)).1
      · exact (ends_mem_of_isArc (hC f)).2
    exact (disjoint_left.1 (hd hef) heMem (he.symm ▸ hfMem)).elim

end CriticalFK.F06
