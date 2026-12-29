import CriticalFK.P02InternalLocal

/-! Internal metric identities on an open cover determine a length metric. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P02

theorem distance_eq_of_internal_cover {U V : Window} {ι : Type*}
    (d : Distance U) (e : Distance V)
    (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
    (f : U ≃ₜ V) (A : ι → Set U) (B : ι → Set V)
    (hA : ∀ i, IsOpen (A i)) (hB : ∀ i, IsOpen (B i))
    (hcover : ∀ x, ∃ i, x ∈ A i) (hmaps : ∀ i, MapsTo f (A i) (B i))
    (heq : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i,
      internalDistance d (A i) x y = internalDistance e (B i) (f x) (f y)) :
    ∀ x y, e (f x, f y) = d (x, y) := by
  apply distance_eq_of_local d e hd he f
  intro x
  obtain ⟨i, hx⟩ := hcover x
  obtain ⟨N, hN, hNA, hNd⟩ := internalDistance_locally_eq d hd (A i) (hA i) x hx
  obtain ⟨K, hK, _, hKe⟩ := internalDistance_locally_eq e he (B i) (hB i)
    (f x) (hmaps i hx)
  refine ⟨N ∩ f ⁻¹' K, inter_mem hN (f.continuous.continuousAt.preimage_mem_nhds hK), ?_⟩
  intro y hy z hz
  exact (hKe _ hy.2 _ hz.2).symm.trans
    ((heq i y (hNA hy.1) z (hNA hz.1)).symm.trans (hNd y hy.1 z hz.1))

end CriticalFK.P02
