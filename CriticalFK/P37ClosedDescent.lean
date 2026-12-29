import CriticalFK.P37Defs
import Mathlib.Topology.Maps.Basic

noncomputable section
open Set Topology
namespace CriticalFK.P37

theorem closed_carrier_descent
    {X Q Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Q] [T2Space Q] [TopologicalSpace Y]
    (q : X → Q) (hq : Continuous q) (C : Set X) (hC : IsClosed C)
    (hcover : q '' C = univ) (g : C → Y) (hg : Continuous g)
    (hconst : ∀ x x' : C, q x.val = q x'.val → g x = g x') :
    ∃! f : Q → Y, Continuous f ∧ ∀ x : C, f (q x.val) = g x := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let p : C → Q := q ∘ Subtype.val
  have hp : Continuous p := hq.comp continuous_subtype_val
  have hps : Function.Surjective p := by
    intro y
    have : y ∈ q '' C := hcover.symm ▸ mem_univ y
    obtain ⟨x, hx, hxy⟩ := this
    exact ⟨⟨x, hx⟩, hxy⟩
  let s : Q → C := fun y => Classical.choose (hps y)
  have hs (y : Q) : p (s y) = y := Classical.choose_spec (hps y)
  let f : Q → Y := g ∘ s
  have hfg (x : C) : f (p x) = g x := hconst _ x (hs (p x))
  have hf : Continuous f := (hp.isClosedMap.isQuotientMap hp hps).continuous_iff.mpr
    (by have he : f ∘ p = g := funext hfg; rwa [he])
  refine ⟨f, ⟨hf, hfg⟩, ?_⟩
  intro f' hf'
  funext y
  obtain ⟨x, rfl⟩ := hps y
  exact (hf'.2 x).trans (hfg x).symm

namespace ClosedRelation

theorem chain_closed {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (R : X → X → Prop) (hR : IsClosed {p : X × X | R p.1 p.2}) (n : ℕ) :
    IsClosed {p : X × X | RelationChain R n p.1 p.2} := by
  induction n with
  | zero => exact isClosed_eq continuous_fst continuous_snd
  | succ n ih =>
    let A : Set ((X × X) × X) :=
      {v | RelationChain R n v.1.1 v.1.2 ∧ R v.1.2 v.2}
    have hA : IsClosed A := (ih.preimage continuous_fst).inter
      (hR.preimage (continuous_fst.snd.prodMk continuous_snd))
    have he : (fun v : (X × X) × X => (v.1.1, v.2)) '' A =
        {p : X × X | RelationChain R (n + 1) p.1 p.2} := by
      ext p
      constructor
      · rintro ⟨⟨⟨x, z⟩, y⟩, hz, rfl⟩
        exact ⟨z, hz⟩
      · rintro ⟨z, h₁, h₂⟩
        exact ⟨((p.1, z), p.2), ⟨h₁, h₂⟩, Prod.eta p⟩
    rw [← he]
    exact (hA.isCompact.image (continuous_fst.fst.prodMk continuous_snd)).isClosed

theorem eqvGen_of_chain {X : Type*} (R : X → X → Prop) {n : ℕ} {x y : X}
    (h : RelationChain R n x y) : Relation.EqvGen R x y := by
  induction n generalizing y with
  | zero => exact h ▸ Relation.EqvGen.refl x
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := h
    exact Relation.EqvGen.trans _ _ _ (ih hz) (Relation.EqvGen.rel _ _ hzy)

end ClosedRelation

theorem closed_bounded_equivalence_closure
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (R : X → X → Prop) (hR : IsClosed {p : X × X | R p.1 p.2})
    (m : ℕ)
    (hbound : ∀ x y, Relation.EqvGen R x y → ∃ n ≤ m, RelationChain R n x y) :
    IsClosed {p : X × X | Relation.EqvGen R p.1 p.2} := by
  have he : {p : X × X | Relation.EqvGen R p.1 p.2} =
      ⋃ n : Fin (m + 1), {p : X × X | RelationChain R n.val p.1 p.2} := by
    ext p
    constructor
    · intro h
      obtain ⟨n, hn, hc⟩ := hbound p.1 p.2 h
      exact mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, hc⟩
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ClosedRelation.eqvGen_of_chain R hn
  rw [he]
  exact isClosed_iUnion_of_finite (fun n => ClosedRelation.chain_closed R hR n.val)

end CriticalFK.P37
