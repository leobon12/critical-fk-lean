import CriticalFK.P1054Outer
import CriticalFK.P615Plan

/-! P1054: even levels, `P615.Gap4`. The disk around the mark is the inside of the first loop, and its outside is a function of the other pieces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1054
open S49

theorem len_finite {x : S44.Duo} (h : wholeLen x = ENNReal.ofReal (P615.tot x.1)) (t : Side) : S41.len 2 t x.1 ≠ ⊤ := by
  have h1 : S41.len 2 .left x.1 + S41.len 2 .right x.1 ≠ ⊤ := by
    rw [show S41.len 2 .left x.1 + S41.len 2 .right x.1 = _ from h]; exact ENNReal.ofReal_ne_top
  cases t
  · exact (ENNReal.add_ne_top.1 h1).1
  · exact (ENNReal.add_ne_top.1 h1).2

/-- **Even levels of the tree** (`P615.Gap4`), from the cuts of the critical disk `S41.C1` and `S41.C2`. -/
theorem Gap4_of (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) : CriticalFK.P615.Gap4 := by
  intro hole tree ring _ R 𝒞 hR h𝒞 hP hL
  refine ⟨{p | Sample R p ∧ Nice (P719.view R p) ∧ (∀ s σ v, S44.cell s p.1 σ = some v → GoodPath R 𝒞 s σ p.1) ∧
    ∀ s σ v, S44.cell s p.1 σ = some v → wholeLen v.duo = ENNReal.ofReal (P615.tot v.duo.1)}, ?_, ?_⟩
  · filter_upwards [sample_ae c1 c2 hR, nice_ae hole hR hL, P607.ae_mark hP, P607.ae_mark hL.len] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, fun s σ v hv => (h4.2.2 s σ v hv).1⟩
  · rintro s σ hσ he p ⟨hS, hN, hG, hl⟩ hAt
    obtain ⟨v, L, F⟩ := exists_first hS he hAt
    obtain ⟨O, hO⟩ := F.hole hS hN hAt
    refine ⟨⟨L, O, hO⟩, ?_⟩
    rintro p' ⟨hS', -, hG', hl'⟩ hAt' hd M O₁ I M' O₂ I' h h'
    obtain ⟨v', L', F'⟩ := exists_first hS' he hAt'
    exact outside_eq tree ring hR h𝒞 hS hS' hσ he hAt hAt' F F' (hG s σ v F.hv) (hG' s σ v' F'.hv)
      (len_finite (hl s σ v F.hv)) (len_finite (hl' s σ v' F'.hv)) hd h h'

end CriticalFK.P1054
#print axioms CriticalFK.P1054.Gap4_of
