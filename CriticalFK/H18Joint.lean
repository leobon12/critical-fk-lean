import CriticalFK.K13Tests
import CriticalFK.P1816Input
import CriticalFK.P1833Producer
import CriticalFK.K15Realized

/-! H18: the clauses `K13.HasExploration`, `P1833.FreeMarks`, `P1816.MixedPair` are installed at the same time, so ONE input law has to have them all.
`shared_exists`: free marks and the exact law hold together with the present `I01.IsSharedInput`. `RealizedExists`: the text of the existence
test which K13 needs then: the embedding with the exploration must also have the exact law. Since K14 `H18.IsSharedInput` is the text of
`I01.IsSharedInput` (`isShared_iff`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.H18
open I01 S48 P1637

/-- Joint new text of `I01.IsSharedInput`: K43 and K44 both ask for "the third clause". -/
def IsSharedInput (Λ : Measure SurfaceInput) : Prop :=
  (∃ J : ℝ → Measure FullStage, StageSupply Λ J wholeSizes) ∧ EvenRed Λ ∧ I01.FreeMarks Λ ∧ P1816.MixedPair Λ

theorem isShared_iff (Λ : Measure SurfaceInput) : H18.IsSharedInput Λ ↔ I01.IsSharedInput Λ := Iff.rfl

/-- **Free marks and exact law hold for one input law**, from the named steps of `P1816.sharedMixed_of` (same proof, one more clause). -/
theorem shared_exists (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw)
    (a1 : I01.FiniteFanRealization) (a2 : S48.FanMesh) (a3 : S48.TreeExists) (a4 : S48.FanExists)
    (a5 : S48.FanTheorem) (a6 : I01.MosaicLimitsExist) (h1 : P1637.Gap1) (h3 : P1637.Gap3) (h4 : P1637.Gap4) (h5 : P1637.Gap5) (h6 : P1637.Gap6)
    (h7 : P1637.Gap7) (hR : H18.RealizedExists) : ∃ Λ, H18.IsSharedInput Λ := by
  have h2 := P1816.EmbeddingMixed_of h9 hL hC
  have h2' : P1637.Gap2 := h2
  obtain ⟨Ω, _, _, x, hx, hsc, he, hm⟩ := P1816.bare_mixed hR a1 a2 a6 h1 (treeDetermines_of h2' h3 h4) h5
    (P := fun j : ℕ => (j : ℝ) + 1) (fun j => by positivity) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf : I01.FreeMarks (x.primary.law.map (surfaceInput x)) := P1833.free_of_bare hx
  obtain ⟨Ω', _, _, y, ⟨b1, b2⟩, hy⟩ := h6 Ω x hx
  obtain ⟨Ω'', _, _, z, ⟨c1, c2⟩, d1, d2, d3⟩ := h7 Ω' y hy
  refine ⟨_, ⟨_, supply_of_all a3 a5 a6 d1 (c1.trans (b1.trans hsc)) d2 d3⟩, ?_, ?_, ?_⟩
  · change EvenRed (z.primary.law.map (I01.surfaceInput z))
    rw [c2, b2]; exact he
  · change I01.FreeMarks (z.primary.law.map (I01.surfaceInput z))
    rw [c2, b2]; exact hf
  · change P1816.MixedPair (z.primary.law.map (I01.surfaceInput z))
    rw [c2, b2]; exact hm

/-! `RealizedExists`: `K15Realized.lean`. -/

/-- The new text contains the old one. -/
theorem RealizedExists.old (h : H18.RealizedExists) : K13.RealizedExists := by
  obtain ⟨Ω, Z, i1, i2, i3, i4, T, Φ, K, a1, a2, a3, a4, -, a6⟩ := h
  exact ⟨Ω, Z, i1, i2, i3, i4, T, Φ, K, a1, a2, a3, a4, a6⟩

/-- The built input then has the clause of K44 too. -/
theorem built_mixed {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {K : Kernel (Core Z) EmbeddedPart}
    [SFinite (coreLaw Φ)] [IsSFiniteKernel K] (ht : Measurable (coreTree Φ)) (h : P1816.MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd)) :
    P1816.MixedPair (K13.builtLaw Φ K) := P1816.mixedPair_of (coreLaw Φ) K ht h

end CriticalFK.H18
#print axioms CriticalFK.H18.shared_exists
#print axioms CriticalFK.H18.RealizedExists.old
#print axioms CriticalFK.H18.built_mixed
