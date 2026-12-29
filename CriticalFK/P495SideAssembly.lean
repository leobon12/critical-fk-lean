import CriticalFK.P495Seamed

/-! P495: assembling the two closed sides after the area marks have been coupled. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem sideDomain_closed_false {L : Loop} (hs : L.IsSimple)
    (hi : OnePoint.infty ∉ L.trace) :
    closure (sideDomain L false) = loopInterior L ∪ L.trace :=
  sideDomain_closure hs hi false

theorem sideDomain_closed_true {L : Loop} (hs : L.IsSimple)
    (hi : OnePoint.infty ∉ L.trace) :
    closure (sideDomain L true) = (loopInterior L)ᶜ := by
  have h := sideDomain_compl_closure hs hi true
  have hh := congrArg compl h
  simpa only [compl_compl, Bool.not_true, sideDomain, Bool.false_eq_true, ↓reduceIte,
    loopInterior, union_comm] using hh

theorem Seamed.interior {ε : ℝ} {x : FiniteMarked} {r : CutRecord}
    {G₀ G₁ : Source x.1 ≃ₜ Sphere} {η₀ η₁}
    (h : Seamed ε x r G₀ G₁ η₀ η₁) (u : Source x.1) :
    G₀ u ∈ loopInterior r.1.2.2.1 ↔ G₁ u ∈ loopInterior r.1.2.2.1 := by
  have hb := same_preimages G₀ G₁ h.blue₀ h.blue₁ u
  have ht := same_preimages G₀ G₁ h.rim₀ h.rim₁ u
  cases hs : r.1.2.2.2
  · simpa only [hs, sideDomain, Bool.false_eq_true, ↓reduceIte, loopInterior, union_comm] using hb
  · simp only [hs, sideDomain, Bool.true_eq, ↓reduceIte] at hb
    simp only [loopInterior, mem_compl_iff, mem_union]
    tauto

theorem BareSideNear.with_marks {ε : ℝ} {x : FiniteMarked} {r : CutRecord}
    {S : Set Sphere} {H : Source x.1 ≃ₜ Sphere} {η} (h : BareSideNear ε x r S H η)
    (p : Fin 3 → Sphere) (side : Bool)
    (hm : ∀ i : Fin 3, H (x.1.2.2.val i) ∈ S → dist (H (x.1.2.2.val i)) (p i) < ε) :
    P191.SideNear ε x (recordSphere r p side) S H η :=
  ⟨h.flags, h.area, h.loops, hm⟩

theorem Seamed.with_marks {ε : ℝ} {x : FiniteMarked} {r : CutRecord}
    (hr : RecordGood r) {G₀ G₁ : Source x.1 ≃ₜ Sphere} {η₀ η₁}
    (h : Seamed ε x r G₀ G₁ η₀ η₁) (p : Fin 3 → Sphere)
    (hm₀ : ∀ i : Fin 3, G₀ (x.1.2.2.val i) ∈
      closure (sideDomain r.1.2.2.1 (recordSide r false)) →
      dist (G₀ (x.1.2.2.val i)) (p i) < ε)
    (hm₁ : ∀ i : Fin 3, G₁ (x.1.2.2.val i) ∈
      closure (sideDomain r.1.2.2.1 (recordSide r true)) →
      dist (G₁ (x.1.2.2.val i)) (p i) < ε)
    (hn : P191.NumbersNear ε x (recordSphere r p x.2.2)) :
    P191.SidesNear ε x (recordSphere r p x.2.2) := by
  have h₀ := h.side₀.with_marks p x.2.2 hm₀
  have h₁ := h.side₁.with_marks p x.2.2 hm₁
  have hc₀ := sideDomain_closed_false hr.central_simple hr.central_planar
  have hc₁ := sideDomain_closed_true hr.central_simple hr.central_planar
  cases hb : r.1.2.2.2
  · simp only [recordSide, hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hc₀, hc₁] at h₀ h₁
    refine ⟨G₁, G₀, η₁, η₀, h.placed₁, h.placed₀, h.rim₁,
      same_preimages G₁ G₀ h.rim₁ h.rim₀, fun u => (h.interior u).symm, ?_, h₁, h₀, hn⟩
    intro u hu
    change G₁ u ∈ r.1.2.2.1.trace at hu
    have hs : u ∈ P191.sourceTrace x.1 x.2.1 := by
      rw [← h.rim₁] at hu
      exact G₁.injective.mem_set_image.1 hu
    simpa only [dist_comm] using h.seam u hs
  · simp only [recordSide, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc₀, hc₁] at h₀ h₁
    refine ⟨G₀, G₁, η₀, η₁, h.placed₀, h.placed₁, h.rim₀,
      same_preimages G₀ G₁ h.rim₀ h.rim₁, h.interior, ?_, h₀, h₁, hn⟩
    intro u hu
    change G₀ u ∈ r.1.2.2.1.trace at hu
    apply h.seam u
    rw [← h.rim₀] at hu
    exact G₀.injective.mem_set_image.1 hu

#print axioms Seamed.with_marks
end CriticalFK.P495
