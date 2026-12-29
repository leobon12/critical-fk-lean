import CriticalFK.P495Charts
import CriticalFK.P209Sides

/-! P495: the closed images and rims of actual cut charts. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P495
open S08 ST3

theorem sideDomains_twoSides {η : Loop} (hs : η.IsSimple)
    (hi : (OnePoint.infty : Sphere) ∉ η.trace) :
    P209.TwoSides η.trace (sideDomain η false) (sideDomain η true) := by
  obtain ⟨A, B, h⟩ := P209.exists_twoSides hs hi
  have hmem : (OnePoint.infty : Sphere) ∈ A ∪ B := h.union.symm ▸ hi
  have key {A B : Set Sphere} (h : P209.TwoSides η.trace A B)
      (hp : (OnePoint.infty : Sphere) ∈ A) :
      P209.TwoSides η.trace (sideDomain η false) (sideDomain η true) := by
    have he : sideDomain η true = A := h.compA hp
    have he' : sideDomain η false = B := by
      change (η.trace ∪ connectedComponentIn η.traceᶜ OnePoint.infty)ᶜ = B
      rw [h.compA hp]
      ext z
      have hu : z ∈ A ∨ z ∈ B ↔ z ∉ η.trace := by
        change z ∈ A ∪ B ↔ z ∈ η.traceᶜ
        rw [h.union]
      have hd : z ∈ A → z ∈ B → False := fun hz hz' => h.disj.le_bot ⟨hz, hz'⟩
      simp only [mem_compl_iff, mem_union]
      tauto
    rw [he, he']; exact h.symm
  exact hmem.elim (key h) (key h.symm)

theorem sideDomain_closure {η : Loop} (hs : η.IsSimple)
    (hi : (OnePoint.infty : Sphere) ∉ η.trace) (b : Bool) :
    closure (sideDomain η b) = sideDomain η b ∪ η.trace := by
  cases b
  · exact (sideDomains_twoSides hs hi).closureA
  · exact (sideDomains_twoSides hs hi).symm.closureA

theorem sideDomain_open {η : Loop} (hs : η.IsSimple)
    (hi : (OnePoint.infty : Sphere) ∉ η.trace) (b : Bool) :
    IsOpen (sideDomain η b) := by
  cases b
  · exact (sideDomains_twoSides hs hi).openA
  · exact (sideDomains_twoSides hs hi).openB

theorem sideDomain_disjoint_trace {η : Loop} (hs : η.IsSimple)
    (hi : (OnePoint.infty : Sphere) ∉ η.trace) (b : Bool) :
    Disjoint (sideDomain η b) η.trace := by
  cases b
  · exact (sideDomains_twoSides hs hi).disjA
  · exact (sideDomains_twoSides hs hi).symm.disjA

theorem InteriorCut_closed {γ : ℝ} {x : PalmPoint} {b : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} (h : InteriorCut γ x b d e)
    (hs : x.2.1.IsSimple) (hi : (OnePoint.infty : Sphere) ∉ x.2.1.trace) :
    closureExtension e '' closedBall (0 : ℂ) 1 = sideDomain x.2.1 b ∪ x.2.1.trace := by
  rw [closureExtension_image_closed, InteriorCut_image h, sideDomain_closure hs hi]

theorem InteriorCut_rim {γ : ℝ} {x : PalmPoint} {b : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} (h : InteriorCut γ x b d e)
    (he : Function.Injective e) (hs : x.2.1.IsSimple)
    (hi : (OnePoint.infty : Sphere) ∉ x.2.1.trace) :
    closureExtension e '' sphere (0 : ℂ) 1 = x.2.1.trace := by
  rw [← closedBall_sdiff_ball, (closureExtension_injective he).image_sdiff_subset
    ball_subset_closedBall, InteriorCut_closed h hs hi, InteriorCut_image h]
  ext z
  have hd : z ∈ sideDomain x.2.1 b → z ∈ x.2.1.trace → False :=
    fun hz hz' => (sideDomain_disjoint_trace hs hi b).le_bot ⟨hz, hz'⟩
  simp only [Set.mem_sdiff, mem_union]
  tauto

theorem InteriorCut_extension {γ : ℝ} {x : PalmPoint} {b : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} (h : InteriorCut γ x b d e)
    (he : Function.Injective e) (hs : x.2.1.IsSimple)
    (hi : (OnePoint.infty : Sphere) ∉ x.2.1.trace) :
    ∃ H : Sphere ≃ₜ Sphere, (∀ z ∈ closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension e z) ∧
      H '' (OnePoint.some '' sphere (0 : ℂ) 1) = x.2.1.trace ∧
      H '' (OnePoint.some '' ball (0 : ℂ) 1) = sideDomain x.2.1 b := by
  have htwo := sideDomains_twoSides hs hi
  obtain ⟨p, hp⟩ : (sideDomain x.2.1 b ∪ x.2.1.trace)ᶜ.Nonempty := by
    cases b with
    | false =>
      obtain ⟨p, hp⟩ := htwo.connB.nonempty
      exact ⟨p, fun h => h.elim (fun h => htwo.disj.le_bot ⟨h, hp⟩)
        (fun h => htwo.symm.disjA.le_bot ⟨hp, h⟩)⟩
    | true =>
      obtain ⟨p, hp⟩ := htwo.connA.nonempty
      exact ⟨p, fun h => h.elim (fun h => htwo.disj.le_bot ⟨hp, h⟩)
        (fun h => htwo.disjA.le_bot ⟨hp, h⟩)⟩
  obtain ⟨H, hH⟩ := sphere_disk_extension (closureExtension_continuous e)
    (closureExtension_injective he) (InteriorCut_image h ▸ sideDomain_open hs hi b)
    (InteriorCut_closed h hs hi ▸ hp)
  refine ⟨H, hH, ?_, ?_⟩
  · rw [image_image, ← InteriorCut_rim h he hs hi]
    exact image_congr fun z hz => hH z (sphere_subset_closedBall hz)
  · rw [image_image, ← InteriorCut_image h]
    exact image_congr fun z hz => hH z (ball_subset_closedBall hz)

#print axioms InteriorCut_extension
end CriticalFK.P495
