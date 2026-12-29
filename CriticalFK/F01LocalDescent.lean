import CriticalFK.F01Quotient

/-! Neighbourhood descent from the finitely many closed triangles. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01

theorem mem_nhds_of_compact_fibers {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [T2Space B] {π : A → B} (hc : Continuous π)
    (hs : Function.Surjective π) {x : B} {V : Set B}
    (h : ∀ y, π y = x → π ⁻¹' V ∈ 𝓝 y) : V ∈ 𝓝 x := by
  let U : Set A := interior (π ⁻¹' V)
  have hclosed : IsClosed (π '' Uᶜ) := hc.isClosedMap _ isOpen_interior.isClosed_compl
  have hx : x ∈ (π '' Uᶜ)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hy (mem_interior_iff_mem_nhds.mpr (h y he))
  apply mem_of_superset (hclosed.isOpen_compl.mem_nhds hx)
  intro z hz
  obtain ⟨y, rfl⟩ := hs z
  have hy : y ∈ U := by
    by_contra hn
    exact hz ⟨y, hn, rfl⟩
  exact (interior_subset (s := π ⁻¹' V)) hy

theorem eventually_forall_compact_fibers {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace A] [T2Space B] {π : A → B} (hc : Continuous π)
    {x : B} {R : A → Prop} (h : ∀ y, π y = x → ∀ᶠ z in 𝓝 y, R z) :
    ∀ᶠ x' in 𝓝 x, ∀ y, π y = x' → R y := by
  let U : Set A := interior {y | R y}
  have hclosed : IsClosed (π '' Uᶜ) := hc.isClosedMap _ isOpen_interior.isClosed_compl
  have hx : x ∈ (π '' Uᶜ)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hy (mem_interior_iff_mem_nhds.mpr (h y he))
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with x' hx'
  intro y hy
  have hyU : y ∈ U := by
    by_contra hn
    exact hx' ⟨y, hn, hy⟩
  exact (interior_subset (s := {y | R y})) hyU

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

def faceProjection (x : Fin n × Triangle) : P.Space := P.face x.1 x.2

theorem faceProjection_continuous : Continuous P.faceProjection := continuous_quotient_mk'

theorem faceProjection_surjective : Function.Surjective P.faceProjection := by
  intro x
  obtain ⟨i, p, h⟩ := P.faces_cover x
  exact ⟨(i, p), h⟩

theorem mem_nhds_of_facewise (S : P.Space ≃ₜ Sph) {x : P.Space} {V : Set P.Space}
    (h : ∀ (i : Fin n) (p : Triangle), P.face i p = x →
      ∀ᶠ q in 𝓝 p, P.face i q ∈ V) : V ∈ 𝓝 x := by
  let : T2Space P.Space := S.isEmbedding.t2Space
  apply mem_nhds_of_compact_fibers P.faceProjection_continuous P.faceProjection_surjective
  rintro ⟨i, p⟩ hp
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp (h i p hp)
  apply mem_of_superset (((isOpen_discrete ({i} : Set (Fin n))).prod hUopen).mem_nhds
    (show (i, p) ∈ ({i} : Set (Fin n)) ×ˢ U from ⟨rfl, hpU⟩))
  rintro ⟨j, q⟩ ⟨hj, hq⟩
  have hj' : j = i := hj
  subst j
  exact hUsub hq

theorem eventually_forall_faces (S : P.Space ≃ₜ Sph) {x : P.Space}
    {R : Fin n → Triangle → Prop}
    (h : ∀ (i : Fin n) (p : Triangle), P.face i p = x → ∀ᶠ q in 𝓝 p, R i q) :
    ∀ᶠ x' in 𝓝 x, ∀ (i : Fin n) (p : Triangle), P.face i p = x' → R i p := by
  let : T2Space P.Space := S.isEmbedding.t2Space
  have hp : ∀ y : Fin n × Triangle, P.faceProjection y = x →
      ∀ᶠ z in 𝓝 y, R z.1 z.2 := by
    rintro ⟨i, p⟩ hp
    obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp (h i p hp)
    apply mem_of_superset (((isOpen_discrete ({i} : Set (Fin n))).prod hUopen).mem_nhds
      (show (i, p) ∈ ({i} : Set (Fin n)) ×ˢ U from ⟨rfl, hpU⟩))
    rintro ⟨j, q⟩ ⟨hj, hq⟩
    have hj' : j = i := hj
    subst j
    exact hUsub hq
  filter_upwards [eventually_forall_compact_fibers P.faceProjection_continuous hp] with x' hx'
  intro i p he
  exact hx' (i, p) he

end SidePairing
end CriticalFK.F01
