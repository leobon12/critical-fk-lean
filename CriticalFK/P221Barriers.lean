import CriticalFK.P221RawComponents
import CriticalFK.P221MeshTransfer

/-! The containment form of the high-level cutoff in p. 101. A late
representative layer need only be contained in the compared drawing on the
buffer. Equality of entire histories is not needed for this step. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221

/-- A connected set cannot leave a local component whose closure stays
inside the comparison region. Only inclusion of its local part is used. -/
theorem preconnected_subset_internal_component {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X]
    (A D O : Set X) (hA : IsOpen A) (hD : IsPreconnected D)
    (hlocal : D ∩ O ⊆ A) {x : X} (hxD : x ∈ D) (hxA : x ∈ A)
    (hc : closure (connectedComponentIn A x) ⊆ O) :
    D ⊆ connectedComponentIn A x := by
  apply hD.subset_of_closure_inter_subset hA.connectedComponentIn
    ⟨x, hxD, mem_connectedComponentIn hxA⟩
  intro y hy
  exact closure_component_inter_subset A hxA ⟨hy.1, hlocal ⟨hy.2, hc hy.1⟩⟩

/-- Adding an obstacle locally preserves the protection supplied by an
already small complementary component. No common global domain is needed. -/
theorem internal_of_local_barrier {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X]
    (R T D O : Set X) (hR : IsOpen R) (hT : IsClosed T) (hO : IsOpen O)
    (hD : IsPreconnected D) (hDR : D ∩ O ⊆ R)
    (hDT : Disjoint D (T ∩ O)) {x : X} (hxD : x ∈ D) (hxO : x ∈ O)
    (hc : closure (connectedComponentIn (R \ T) x) ⊆ O) :
    closure D ⊆ O := by
  have hlocal : D ∩ O ⊆ (R \ T) ∩ O := by
    rintro y ⟨hyD, hyO⟩
    exact ⟨⟨hDR ⟨hyD, hyO⟩, fun hyT => hDT.le_bot ⟨hyD, hyT, hyO⟩⟩, hyO⟩
  have hx : x ∈ (R \ T) ∩ O := hlocal ⟨hxD, hxO⟩
  have hco : closure (connectedComponentIn ((R \ T) ∩ O) x) ⊆ O :=
    (closure_mono (connectedComponentIn_mono x inter_subset_left)).trans hc
  exact (closure_mono (preconnected_subset_internal_component
    ((R \ T) ∩ O) D O ((hR.sdiff hT).inter hO) hD hlocal hxD hx hco)).trans hco

/-- It suffices that a compared closed drawing contain the representative
barrier on the buffer. Disjointness is checked against that compared drawing. -/
theorem internal_of_drawing_contains {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X]
    (R T B D O : Set X) (hR : IsOpen R) (hT : IsClosed T) (hO : IsOpen O)
    (hD : IsPreconnected D) (hDR : D ∩ O ⊆ R)
    (hTB : T ∩ O ⊆ B) (hDB : Disjoint D B)
    {x : X} (hxD : x ∈ D) (hxO : x ∈ O)
    (hc : closure (connectedComponentIn (R \ T) x) ⊆ O) :
    closure D ⊆ O :=
  internal_of_local_barrier R T D O hR hT hO hD hDR
    (hDB.mono_right hTB) hxD hxO hc

/-- The small-diameter estimate controls complementary components, including
thin ones. Boundedness is retained before using real-valued diameter. -/
theorem component_internal_of_diameter {A : Set ℂ} {x z : ℂ} {r R : ℝ}
    (hx : x ∈ A) (hxz : x ∈ closedBall z r)
    (hb : Bornology.IsBounded (connectedComponentIn A x))
    (hd : diam (closure (connectedComponentIn A x)) < R - r) :
    closure (connectedComponentIn A x) ⊆ ball z R := by
  intro y hy
  have hyx := dist_le_diam_of_mem hb.closure hy
    (subset_closure (mem_connectedComponentIn hx))
  have htri := dist_triangle y x z
  have hxz' : dist x z ≤ r := hxz
  change dist y z < R
  linarith

/-- A finite family of local barriers gives one cutoff for all copies and
all preconnected candidate callers. The number of candidates is unrestricted. -/
theorem finite_barrier_cutoff {X I T : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [Finite I]
    (K O : Set X) (patch region good : I → Set X)
    (hcover : K ⊆ ⋃ i, patch i)
    (hpatch : ∀ i, patch i ⊆ region i)
    (hregion : ∀ i, region i ⊆ O)
    (hgood : ∀ i, IsOpen (good i))
    (hsmall : ∀ i x, x ∈ good i ∩ patch i →
      closure (connectedComponentIn (good i) x) ⊆ region i)
    (D : T → ℕ → Set X) (hD : ∀ t n, IsPreconnected (D t n))
    (heventual : ∀ i, ∃ N : ℕ, ∀ t n, N ≤ n → D t n ∩ region i ⊆ good i) :
    ∃ N : ℕ, ∀ t n, N ≤ n → (D t n ∩ K).Nonempty → closure (D t n) ⊆ O := by
  let := Fintype.ofFinite I
  choose cutoff hcutoff using heventual
  refine ⟨Finset.univ.sup cutoff, ?_⟩
  intro t n hn ⟨x, hxD, hxK⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hxK)
  have hni : cutoff i ≤ n :=
    (Finset.le_sup (f := cutoff) (Finset.mem_univ i)).trans hn
  have hlocal := hcutoff i t n hni
  have hxg := hlocal ⟨hxD, hpatch i hxi⟩
  have hsmall' := hsmall i x ⟨hxg, hxi⟩
  exact (closure_mono (preconnected_subset_internal_component
    (good i) (D t n) (region i) (hgood i) (hD t n)
    hlocal hxD hxg hsmall')).trans (hsmall'.trans (hregion i))

end CriticalFK.P221
