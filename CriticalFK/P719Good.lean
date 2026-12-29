import CriticalFK.P626Plan
import CriticalFK.P626Restart

/-! A Borel class of actual good half-plane fields for finite exposure.
The class, rather than the possibly non-Borel predicate of being a good
presentation, can be used when coding witnesses. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P719
open S49 ST3

/-- A Borel full class stable under the two normalizations used below. -/
structure GoodFields (G : Set HField) : Prop where
  measurable : MeasurableSet G
  good : ∀ k ∈ G, P467.Fit k ∧ P468.CriticalBoundaryFull2 k
  full : ∀ᵐ k ∂S41.D2, k ∈ G
  dil : ∀ a : ℝ, 0 < a → ∀ k, P467.dl a k ∈ G ↔ k ∈ G
  shift : ∀ c k, IGBlueprint.shift k c ∈ G ↔ k ∈ G

theorem exists_goodFields : ∃ G, GoodFields G := by
  obtain ⟨B, mB, hB, hfull, hdil, hshift⟩ := P626.fullBoundary_set
  refine ⟨P467.G0 ∩ B, ?_⟩
  exact ⟨P467.meas_G0.inter mB,
    fun k hk => ⟨P467.fit hk.1, hB k hk.2⟩,
    P467.ae_G2.and hfull,
    fun a ha k => and_congr (P467.dl_G0 ha) (hdil a ha k),
    fun c k => and_congr (P467.inv_G0.shift c k) (hshift c k)⟩

/-- A witness in a specified Borel class; no convergence predicate is hidden
inside the existential quantifier over fields. -/
def Presentation (G : Set HField) (h : PField) (L : Loop) : Prop :=
  ∃ (k : HField) (w p : ℂ) (b : ℂ → ℂ),
    k ∈ G ∧ w ∈ IGBlueprint.H ∧
    RingChart 0 (inside L) (flat L.trace) p b ∧
      chg 2 pWin b h = chg 2 pWin (rootH w) k

theorem Presentation.inner {G : Set HField} (hG : GoodFields G)
    {h : PField} {L : Loop} (hp : Presentation G h L) :
    P626.InnerPresentation h L := by
  obtain ⟨k, w, p, b, hk, hw, hb, he⟩ := hp
  exact ⟨k, w, p, b, hw, (hG.good k hk).1, (hG.good k hk).2, hb, he⟩

/-- Any such class is inherited by every cell of one active quantum round.
This applies to all addresses simultaneously, including both parities. -/
theorem GoodFields.cells {G : Set HField} (hG : GoodFields G)
    (c1 : S41.C1) (c2 : S41.C2) :
    ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v → v.duo.1 ∈ G := by
  have hp : ∀ᵐ x ∂S44.duoLaw, x.1 ∈ G :=
    Measure.quasiMeasurePreserving_fst.ae hG.full
  exact P626.cells_inherit c1 c2
    (P := fun x => x.1 ∈ G)
    (fun x a ha hx => (hG.dil a ha x.1).2 hx) hp

end CriticalFK.P719

#print axioms CriticalFK.P719.exists_goodFields
#print axioms CriticalFK.P719.GoodFields.cells
#print axioms CriticalFK.P719.Presentation.inner
