import CriticalFK.P1906Bare
import CriticalFK.H23Plan

/-! P1906: the plan of the early joint extraction without `H23.Gap1` (which is false for some `X`). In its place stands the law of the limit tree, `TreeLaw`. All other pieces are those of `H23.SpatialArrayExtractionExistsR_plan`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open S48 I01 P534
open P1637 (Core)

/-- The core with the repaired clause. -/
theorem core_of (g1 : TreeLaw) (g2 : P534.Gap2) (g3 : H23.Gap3) (g4 : P534.Gap4) (g5 : P534.Gap5) (g6 : H23.Gap6a) (g6' : H23.Gap6b)
    (g7 : P534.Gap7) (hF : I01.FiniteFanRealization) (hM : S48.FanMesh) (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw)
    (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hX : K15.UnitRealizedSome) : CoreExistsWith repairedClause := by
  intro T hT n hn
  obtain ⟨Ω, Z, i1, i2, i3, i4, U, Φ, h, h0, κ, J, -, hκ, hE⟩ := id hX
  obtain ⟨m', hm0, hnear⟩ := near_side hM g2 g4 h h0
  obtain ⟨r0, Y, _, _, law, v, q, hr0, hv⟩ := hnear n hn
  have hn0 : StrictMono (n ∘ r0) := hn.comp hr0
  obtain ⟨l, hv', hw, hwm, hsame⟩ := near_redrawn g1 g3 hF hM h h0 hm0 hn0.tendsto_atTop hv
  have hu := g3 Ω Z U Φ h h0
  obtain ⟨Ω1, _, _, x1, hx1, hf1⟩ := side_bare hF hM h9 hL hC g5 h h0 hm0 hn0.tendsto_atTop hv' measurable_snd
    (by rw [hw]; exact hu.1) (by rw [hw]; exact hu.2) hsame
    (by rw [hw]; exact hwm) hκ (by rw [hw]; exact hE)
  obtain ⟨he, hfr⟩ := g6 h9 hL hC Ω1 _ x1 hx1 hf1
  obtain ⟨g, hg1⟩ := g6' h9 hL hC Ω1 _ x1 hn0 hx1 he hfr
  obtain ⟨Ω2, _, _, x2, hx2, hg2⟩ := unit_charts h9 hx1
  obtain ⟨Ω3, _, s3, x3, hx3, -, -, -, hg3⟩ := unit_marks h1 h3 hx2
  obtain ⟨Ω4, _, y, r1, hst, hr1, hy, hlim, hbud, hg4⟩ := unit_surface h1 h3 hx3 hT (hg3 g (hg2 g hg1))
  have := hst s3
  obtain ⟨Ω5, _, x, r2, hr2, hi, hx⟩ := g7 Ω4 _ T y g (hn0.comp hr1) hT hy hlim hbud hg4
  exact ⟨Ω5, _, x, r0 ∘ r1 ∘ r2, hr0.comp (hr1.comp hr2), hi, hx⟩

/-- **The plan with the law of the tree in place of `H23.Gap1`.** -/
theorem SpatialArrayExtractionExistsR_close (g1 : CriticalFK.P1906.TreeLaw) (g2 : CriticalFK.P534.Gap2) (g3 : CriticalFK.H23.Gap3)
    (g4 : CriticalFK.P534.Gap4) (g5 : CriticalFK.P534.Gap5) (g6 : CriticalFK.H23.Gap6a) (g6' : CriticalFK.H23.Gap6b) (g7 : CriticalFK.P534.Gap7)
    (hp : CriticalFK.I01.PrimaryExtractionExists) (hm : CriticalFK.I01.MosaicLimitsExist)
    (hF : CriticalFK.I01.FiniteFanRealization) (hM : CriticalFK.S48.FanMesh) (h9 : CriticalFK.S08.P5_9) (hL : CriticalFK.S48.LengthAgreement)
    (hC : CriticalFK.S02.CLE4SphereLaw) (hU : CriticalFK.S10.U6_1b) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hX : CriticalFK.K15.UnitRealizedSome) : CriticalFK.P534.SpatialArrayExtractionExistsR :=
  fun T hT n hn => early_with repaired_pulls (core_of g1 g2 g3 g4 g5 g6 g6' g7 hF hM h9 hL hC h1 h3 hX) hp hm h1 h3 hC hU T hT n hn

end CriticalFK.P1906
#print axioms CriticalFK.P1906.SpatialArrayExtractionExistsR_close
