import CriticalFK.P1656Glue
import CriticalFK.P1656Centre

/-! P1656: the central loop and `S09.MarkedComparison` pass to every recoupling (`P1382.Gap8`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1656
open I01 P1382 P1655

/-- The marked comparison. -/
theorem marked_transfers : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
    S09.MarkedComparison (fun j => y.finiteMarked j ω) (y.sphere ω) := by
  intro κ Ω _ x hx _
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis Data
  have := hbc.to_subtype
  obtain ⟨c, hc⟩ := exists_surjective_nat (List (Code × b))
  let L : ℕ → List (Code × Set Data) := fun n => (c n).map fun p => (p.1, p.2.val)
  have hL : ∀ n, ∀ p ∈ L n, p.2 ∈ b := fun n p hp => by
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 hp
    exact p'.2.2
  refine ⟨tailEvents x fun n _ => {s | Has (L n) s.1}, tailEvents_valid (stage_measurable hx) fun n _ =>
    has_measurable _ fun p hp => hb.isOpen (hL n p hp), fun Ω' _ y r hf => ?_⟩
  obtain ⟨π, h1, h2, h3, h4⟩ := tail_transfer hf
  filter_upwards [h4, ae_limit h1 h2 (spatial_of_surface hx)] with ω h5 h6
  rw [(h3 ω).2.1]
  refine comparison_transfer (x.primary.limit (π ω)) hb (z := fun j => x.primary.finite j (π ω))
    (z' := fun j => y.primary.finite j ω) h6.2.2.2.2.2.2.1 fun M hM ht => ?_
  let M' : List (Code × b) := M.attach.map fun p => (p.1.1, ⟨p.1.2, hM p.1 p.2⟩)
  have ⟨n, hn⟩ := hc M'
  have e : L n = M := by
    change (c n).map _ = M
    rw [hn]
    change (M.attach.map _).map _ = M
    rw [List.map_map]
    exact M.attach_map_subtype_val
  exact e ▸ h5 n (e.symm ▸ ht)

/-- **The central loop** passes to every recoupling. -/
theorem Gap8_of : CriticalFK.P1382.Gap8 := by
  intro κ Ω _ x hx hs
  obtain ⟨e, he, h⟩ := centre_transfers.and marked_transfers κ Ω x hx hs
  refine ⟨e, he, fun Ω' _ y r hf => ?_⟩
  filter_upwards [(h Ω' y r hf).1, (h Ω' y r hf).2] with ω h1 h2 using ⟨h1, h2⟩

end CriticalFK.P1656

#print axioms CriticalFK.P1656.Gap8_of
