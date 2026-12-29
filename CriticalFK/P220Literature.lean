import CriticalFK.P220Routes
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Elementary finite-cover topology needed for the bounded depth differences
in Lemma 6.10, paper p. 100, paragraph beginning "Consecutive shield arcs
attach". This proves that assertion for a finite closed cover of a connected
trace. It is not a statement of the still separate same-wall Jordan separator. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P220

def closedCoverGraph {X ι : Type*} (A : ι → Set X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (A i ∩ A j).Nonempty
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, h.2.imp (fun _ hx => ⟨hx.2, hx.1⟩)⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

theorem closedCoverGraph_reachable {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι → Set X) (hclosed : ∀ i, IsClosed (A i))
    (hne : ∀ i, (A i).Nonempty) (hconn : IsPreconnected (⋃ i, A i))
    (i j : ι) : (closedCoverGraph A).Reachable i j := by
  by_contra hij
  let G := closedCoverGraph A
  let U := ⋃ k : {k // G.Reachable i k}, A k.val
  let V := ⋃ k : {k // ¬ G.Reachable i k}, A k.val
  have hu : IsClosed U := isClosed_iUnion_of_finite fun k => hclosed k.val
  have hv : IsClosed V := isClosed_iUnion_of_finite fun k => hclosed k.val
  have hcover : (⋃ k, A k) ⊆ U ∪ V := by
    rintro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases hr : G.Reachable i k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, hr⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hr⟩, hk⟩)
  obtain ⟨x, hx⟩ := hne i
  obtain ⟨y, hy⟩ := hne j
  have hxu : x ∈ U := mem_iUnion.mpr ⟨⟨i, SimpleGraph.Reachable.rfl⟩, hx⟩
  have hyv : y ∈ V := mem_iUnion.mpr ⟨⟨j, hij⟩, hy⟩
  obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.mp hconn U V hu hv hcover
    ⟨x, mem_iUnion.mpr ⟨i, hx⟩, hxu⟩ ⟨y, mem_iUnion.mpr ⟨j, hy⟩, hyv⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp hzu
  obtain ⟨b, hb⟩ := mem_iUnion.mp hzv
  have hab : a.val ≠ b.val := by
    intro he
    exact b.property (he ▸ a.property)
  exact b.property (a.property.trans
    (SimpleGraph.Adj.reachable (G := G) ⟨hab, z, ha, hb⟩))

/-- Exact closed proposition for the finite-arc connectivity fact used on
paper p. 100. Empty index types are harmless; each existing cover member
must be nonempty. No local finiteness of all wall intersections is asserted. -/
def FiniteClosedCoverChains : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → Set Sph),
    (∀ i, IsClosed (A i)) → (∀ i, (A i).Nonempty) →
    IsPreconnected (⋃ i, A i) → ∀ i j,
      ∃ p : (closedCoverGraph A).Walk i j, p.length < Fintype.card ι

theorem FiniteClosedCoverChains_of : FiniteClosedCoverChains := by
  intro ι _ A hc hn hconn i j
  obtain ⟨p, hp⟩ := (closedCoverGraph_reachable A hc hn hconn i j).exists_isPath
  exact ⟨p, hp.length_lt⟩

end CriticalFK.P220
