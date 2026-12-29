import CriticalFK.P37Hull
import MoT.Pf.S01_M1

noncomputable section
open Set Topology
namespace CriticalFK.P37
namespace Hull

theorem complement_union (A B : Set Sphere) (hA : IsClosed A) (hB : IsClosed B)
    (hAc : IsConnected Aᶜ) (hBc : IsConnected Bᶜ)
    (hAB : IsPreconnected (A ∩ B)) (z : Sphere) (hz : z ∉ A ∪ B) :
    IsConnected (A ∪ B)ᶜ := by
  have hcomp : (A ∪ B)ᶜ = connectedComponentIn (A ∪ B)ᶜ z := by
    apply subset_antisymm
    · intro y hy
      exact MoT.Pf.S01_M1.jan_S2 hA hB hAB
        (hAc.isPreconnected.subset_connectedComponentIn
          (fun h => hz (Or.inl h)) subset_rfl (fun h => hy (Or.inl h)))
        (hBc.isPreconnected.subset_connectedComponentIn
          (fun h => hz (Or.inr h)) subset_rfl (fun h => hy (Or.inr h)))
    · exact connectedComponentIn_subset _ _
  exact ⟨⟨z, hz⟩, hcomp ▸ isPreconnected_connectedComponentIn⟩

theorem finite_bouquet {ι : Type*} (K : ι → Set Sphere)
    (hK : ∀ i, IsEmbeddedHull (K i)) (p z : Sphere)
    (hp : ∀ i, p ∈ K i) (hz : ∀ i, z ∉ K i)
    (hinter : ∀ i j, i ≠ j → K i ∩ K j ⊆ {p}) (s : Finset ι) :
    IsCompact ({p} ∪ ⋃ i ∈ s, K i) ∧ IsConnected ({p} ∪ ⋃ i ∈ s, K i) ∧
      IsConnected ({p} ∪ ⋃ i ∈ s, K i)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using
      (show IsCompact ({p} : Set Sphere) ∧ IsConnected {p} ∧ IsConnected ({p}ᶜ : Set Sphere)
        from ⟨isCompact_singleton, isConnected_singleton, MoT.Pf.S01_M1.isConnected_compl_point p⟩)
  | @insert i s his ih =>
    let A : Set Sphere := {p} ∪ ⋃ j ∈ s, K j
    have hpA : p ∈ A := Or.inl rfl
    obtain ⟨hc, hn, hnc⟩ := embedded_hull_nonseparating (hK i) z (hz i)
    have hAB : A ∩ K i = {p} := by
      apply subset_antisymm
      · rintro x ⟨hxA, hxi⟩
        rcases hxA with hx | hx
        · exact hx
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          exact hinter j i (fun h => his (h ▸ hj)) ⟨hxj, hxi⟩
      · rintro x rfl
        exact ⟨hpA, hp i⟩
    have hzA : z ∉ A := by
      rintro (hzp | hzs)
      · exact hz i (hzp ▸ hp i)
      · obtain ⟨j, _, hzj⟩ := mem_iUnion₂.mp hzs
        exact hz j hzj
    have hcc := complement_union A (K i) ih.1.isClosed hc.isClosed ih.2.2 hnc
      (by rw [hAB]; exact isPreconnected_singleton) z
      (fun h => h.elim hzA (hz i))
    have hconn : IsConnected (A ∪ K i) :=
      IsConnected.union ⟨p, hpA, hp i⟩ ih.2.1 hn
    have heq : {p} ∪ ⋃ j ∈ insert i s, K j = A ∪ K i := by
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      ext x
      simp only [A, mem_union, mem_singleton_iff, mem_iUnion, exists_prop,
        Finset.mem_insert]
      aesop
    rw [heq]
    exact ⟨ih.1.union hc, hconn, hcc⟩

end Hull

theorem finite_hulls_nonseparating {ι : Type*} [Finite ι]
    (K : ι → Set Sphere) (hK : ∀ i, IsEmbeddedHull (K i))
    (p z : Sphere) (hp : ∀ i, p ∈ K i) (hz : ∀ i, z ∉ K i)
    (hinter : ∀ i j, i ≠ j → K i ∩ K j ⊆ {p}) :
    IsCompact ({p} ∪ ⋃ i, K i) ∧ IsConnected ({p} ∪ ⋃ i, K i) ∧
      IsConnected ({p} ∪ ⋃ i, K i)ᶜ := by
  classical
  letI := Fintype.ofFinite ι
  simpa using Hull.finite_bouquet K hK p z hp hz hinter Finset.univ

end CriticalFK.P37
