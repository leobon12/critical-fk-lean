import CriticalFK.F06ArcFaceExclusion
import CriticalFK.F06JordanRecovery

/-! # Recovering graph faces from induced Jordan cycles -/

namespace CriticalFK.F06

open Set Function MoT.Top.Moore MoT.Pf.S01_M4

/-- If a graph cycle has no chord, and all graph vertices lie outside a chosen Jordan
side, no additional edge can enter that side. -/
theorem induced_face_avoids_graph {X V E : Type*} [TopologicalSpace X]
    (p : V → X) (s t : E → V) (R : E → Set X) (B : Set E)
    (hR : ∀ e, IsArc (R e) (p (s e)) (p (t e)))
    (hv : ∀ e v, p v ∈ R e ↔ v = s e ∨ v = t e)
    (hmeet : ∀ e f, e ≠ f → R e ∩ R f ⊆ range p)
    {W : Set X} (hW : IsFace W) (hbd : frontier W = ⋃ e ∈ B, R e)
    (hvertices : ∀ v, p v ∉ W)
    (hinduced : ∀ e ∉ B, p (s e) ∉ frontier W ∨ p (t e) ∉ frontier W) :
    Disjoint W (⋃ e, R e) := by
  have hend : ∀ e ∉ B, R e ∩ frontier W ⊆ {p (s e), p (t e)} := by
    intro e he x hx
    rw [hbd] at hx
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 hx.2
    obtain ⟨v, rfl⟩ := hmeet e f (fun heq => he (heq.symm ▸ hf)) ⟨hx.1,hxf⟩
    rcases (hv e v).1 hx.1 with rfl | rfl <;> simp
  apply disjoint_left.2
  intro x hxW hxR
  obtain ⟨e, hxe⟩ := mem_iUnion.1 hxR
  by_cases he : e ∈ B
  · have hxf : x ∈ frontier W := hbd ▸ mem_iUnion₂.2 ⟨e, he, hxe⟩
    exact hxf.2 (by simpa only [hW.1.interior_eq] using hxW)
  · rcases hinduced e he with hs | ht
    · have hh : R e ∩ frontier W ⊆ {p (t e)} := by
        intro y hy
        rcases hend e he hy with hy' | hy'
        · exact (hs (hy' ▸ hy.2)).elim
        · exact hy'
      exact disjoint_left.1 (arc_avoids_face (hR e) hW.1
        (hvertices _) (hvertices _) hh) hxe hxW
    · have hh : R e ∩ frontier W ⊆ {p (s e)} := by
        intro y hy
        rcases hend e he hy with hy' | hy'
        · exact hy'
        · exact (ht (hy' ▸ hy.2)).elim
      exact disjoint_left.1 (arc_avoids_face (isArc_symm (hR e)) hW.1
        (hvertices _) (hvertices _) hh) hxe hxW

/-- The uniformly controlled side of an induced cycle is a complementary graph face.
Its entire interior maps into the prescribed target face buffer `Kᶜ`. -/
theorem controlled_induced_face {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y V E : Type*} [MetricSpace Y] (hX : ∀ n, IsTopSphere (X n))
    (G : ∀ n, X n → Y) (hdense : DenseImages G) (hlift : UniformLifts G)
    {K U : Set Y} (hK : IsCompact K) (hcK : IsConnected K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (p : V → X n) (s t : E → V) (R : E → Set (X n)) (B : Set E),
      (∀ e, IsArc (R e) (p (s e)) (p (t e))) →
      (∀ e v, p v ∈ R e ↔ v = s e ∨ v = t e) →
      (∀ e f, e ≠ f → R e ∩ R f ⊆ range p) →
      IsSCC (⋃ e ∈ B, R e) →
      (∀ x ∈ ⋃ e ∈ B, R e, G n x ∉ U) → (G n ⁻¹' K).Nonempty →
      (∀ v, p v ∈ (⋃ e ∈ B, R e) ∨ G n (p v) ∈ K) →
      (∀ e ∉ B, p (s e) ∉ (⋃ f ∈ B, R f) ∨ p (t e) ∉ (⋃ f ∈ B, R f)) →
      ∃ W : Set (X n), IsFace W ∧ frontier W = (⋃ e ∈ B, R e) ∧
        Disjoint W (⋃ e, R e) ∧ W ⊆ G n ⁻¹' Kᶜ := by
  obtain ⟨N, hN⟩ := controlled_jordan_side hX G hdense hlift hK hcK hU hKU
  refine ⟨N, fun n hn p s t R B hR hv hmeet hJ hJU hne hp hinduced => ?_⟩
  obtain ⟨W, Z, hW, -, hWf, -, -, -, -, hWK⟩ := hN n hn _ hJ hJU hne
  have hvertices : ∀ v, p v ∉ W := by
    intro v hvW
    rcases hp v with hpJ | hpK
    · have hpf : p v ∈ frontier W := hWf.symm ▸ hpJ
      exact hpf.2 (by simpa only [hW.1.interior_eq] using hvW)
    · exact hWK hvW hpK
  exact ⟨W, hW, hWf, induced_face_avoids_graph p s t R B hR hv hmeet hW hWf
    hvertices (by simpa only [hWf] using hinduced), hWK⟩

end CriticalFK.F06
