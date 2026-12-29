import CriticalFK.P03CodeLoops

/-! Agreement of internal distances in compatible patches gives local
agreement of the ambient chart metrics. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03

theorem local_agreement_of_internal_patches
    {S : Type*} [TopologicalSpace S] {W Z U V : Window}
    (d : P02.Distance W) (e : P02.Distance Z)
    (hd : P02.IsLocalLengthMetric d) (he : P02.IsLocalLengthMetric e)
    (j : W → S) (k : Z → S) (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (hUW : U ≤ W) (hVZ : V ≤ Z) (ψ : ℂ → ℂ)
    (hψ : MapsTo ψ (V : Set ℂ) (U : Set ℂ))
    (hcompat : ∀ z : V, j (includeWindow hUW ⟨ψ z, hψ z.2⟩) =
      k (includeWindow hVZ z))
    (hcost : ∀ u v : V,
      P02.internalDistance d {z | z.1 ∈ (U : Set ℂ)}
        (includeWindow hUW ⟨ψ u, hψ u.2⟩) (includeWindow hUW ⟨ψ v, hψ v.2⟩) =
      P02.internalDistance e {z | z.1 ∈ (V : Set ℂ)}
        (includeWindow hVZ u) (includeWindow hVZ v))
    (p : W) (q : Z) (hp : p.1 ∈ (U : Set ℂ)) (hq : q.1 ∈ (V : Set ℂ))
    (hpq : j p = k q) :
    ∃ N ∈ 𝓝 (j p), ∀ (x y : W) (u v : Z), j x ∈ N → j y ∈ N →
      j x = k u → j y = k v → d (x, y) = e (u, v) := by
  obtain ⟨Nd, hNd, hNU, hdist⟩ := P02.internalDistance_locally_eq d hd
    {z | z.1 ∈ (U : Set ℂ)} (U.isOpen.preimage continuous_subtype_val) p hp
  obtain ⟨Ne, hNe, hNV, heist⟩ := P02.internalDistance_locally_eq e he
    {z | z.1 ∈ (V : Set ℂ)} (V.isOpen.preimage continuous_subtype_val) q hq
  obtain ⟨Od, hOd, hod, hpd⟩ := mem_nhds_iff.mp hNd
  obtain ⟨Oe, hOe, hoe, hqe⟩ := mem_nhds_iff.mp hNe
  refine ⟨j '' Od ∩ k '' Oe, ((hj.isOpenMap _ hod).inter
    (hk.isOpenMap _ hoe)).mem_nhds ⟨⟨p, hpd, rfl⟩, ⟨q, hqe, hpq.symm⟩⟩, ?_⟩
  intro x y u v hx hy hxu hyv
  have hxN : x ∈ Nd := by
    obtain ⟨x', hx', heq⟩ := hx.1
    exact hj.injective heq ▸ hOd hx'
  have hyN : y ∈ Nd := by
    obtain ⟨y', hy', heq⟩ := hy.1
    exact hj.injective heq ▸ hOd hy'
  have huN : u ∈ Ne := by
    obtain ⟨u', hu', heq⟩ := hx.2
    exact hk.injective (heq.trans hxu) ▸ hOe hu'
  have hvN : v ∈ Ne := by
    obtain ⟨v', hv', heq⟩ := hy.2
    exact hk.injective (heq.trans hyv) ▸ hOe hv'
  let u' : V := ⟨u.1, hNV huN⟩
  let v' : V := ⟨v.1, hNV hvN⟩
  have ex : includeWindow hUW ⟨ψ u', hψ u'.2⟩ = x :=
    hj.injective ((hcompat u').trans hxu.symm)
  have ey : includeWindow hUW ⟨ψ v', hψ v'.2⟩ = y :=
    hj.injective ((hcompat v').trans hyv.symm)
  have h := hcost u' v'
  rw [ex, ey, hdist x hxN y hyN] at h
  exact h.trans (heist u huN v hvN)

end CriticalFK.P03
