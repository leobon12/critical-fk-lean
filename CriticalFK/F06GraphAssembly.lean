import CriticalFK.F06ArcComposition

/-! # Assembling the lifted graph from disjoint bridges and vertex stars -/

namespace CriticalFK.F06

open Set Function MoT.Top.Moore MoT.Pf.S01_M4

def assembledEdge {X E : Type*} (S : E × Bool → Set X) (C : E → Set X) (e : E) :
    Set X := (S (e, false) ∪ C e) ∪ S (e, true)

/-- The two endpoint spokes and the middle bridge form one embedded edge. -/
theorem assembledEdge_arc {X V E : Type*} [TopologicalSpace X]
    (p : V → X) (v : E × Bool → V) (q : E × Bool → X)
    (S : E × Bool → Set X) (C : E → Set X)
    (hp : Injective p) (hv : ∀ e, v (e, false) ≠ v (e, true))
    (hS : ∀ i, IsArc (S i) (p (v i)) (q i))
    (hC : ∀ e, IsArc (C e) (q (e, false)) (q (e, true)))
    (hSC : ∀ i, S i ∩ C i.1 ⊆ {q i})
    (hSS : ∀ i j, i ≠ j → S i ∩ S j ⊆ {p (v i)} ∩ {p (v j)})
    (e : E) : IsArc (assembledEdge S C e) (p (v (e, false))) (p (v (e, true))) := by
  have hjoin := arc_union (hS (e, false)) (hC e) (hSC (e, false))
  apply arc_union hjoin (isArc_symm (hS (e, true)))
  rintro x ⟨hx | hx, hy⟩
  · have hh := hSS (e, false) (e, true) (by simp) ⟨hx, hy⟩
    exact (hv e (hp ((mem_singleton_iff.1 hh.1).symm.trans
      (mem_singleton_iff.1 hh.2)))).elim
  · exact hSC (e, true) ⟨hy, hx⟩

/-- All intersections of distinct assembled edges are graph vertices. -/
theorem assembledEdge_inter_vertices {X V E : Type*}
    (p : V → X) (v : E × Bool → V) (S : E × Bool → Set X) (C : E → Set X)
    (hSS : ∀ i j, i ≠ j → S i ∩ S j ⊆ {p (v i)} ∩ {p (v j)})
    (hSC : ∀ i e, i.1 ≠ e → Disjoint (S i) (C e))
    (hCC : Pairwise (fun e f => Disjoint (C e) (C f)))
    {e f : E} (hef : e ≠ f) :
    assembledEdge S C e ∩ assembledEdge S C f ⊆ range p := by
  have hsp : ∀ b d, S (e, b) ∩ S (f, d) ⊆ range p := by
    intro b d x hx
    have h := hSS (e, b) (f, d) (fun h => hef (congrArg Prod.fst h)) hx
    exact ⟨v (e, b), (mem_singleton_iff.1 h.1).symm⟩
  rintro x ⟨(hx | hx) | hx, (hy | hy) | hy⟩
  · exact hsp false false ⟨hx, hy⟩
  · exact (disjoint_left.1 (hSC (e, false) f hef) hx hy).elim
  · exact hsp false true ⟨hx, hy⟩
  · exact (disjoint_left.1 (hSC (f, false) e hef.symm) hy hx).elim
  · exact (disjoint_left.1 (hCC hef) hx hy).elim
  · exact (disjoint_left.1 (hSC (f, true) e hef.symm) hy hx).elim
  · exact hsp true false ⟨hx, hy⟩
  · exact (disjoint_left.1 (hSC (e, true) f hef) hx hy).elim
  · exact hsp true true ⟨hx, hy⟩

end CriticalFK.F06
