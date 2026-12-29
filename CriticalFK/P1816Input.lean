import CriticalFK.P1816Mixed
import CriticalFK.P1637Bare
import CriticalFK.P1854Tree

/-! P1816: **the clause `MixedPair` holds for a shared input law**: the strengthened `I01.IsSharedInput` can be satisfied. The first theorem is
`P1637.bare_of` with the exact law carried along (its proof with three more lines at the end); when the clause stands in
`P1637.IsEmbedding`, it replaces that proof. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1816
open I01 S48 P1637

/-- `P1637.EmbeddingExists` with the exact law. -/
def EmbeddingMixed : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
      ∃ K : Kernel (Core Z) EmbeddedPart, IsEmbedding Φ K ∧ MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd)

theorem EmbeddingMixed_of (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) : EmbeddingMixed :=
  fun Ω Z _ _ _ _ T Φ h h0 => embedding_mixed h9 hL hC Ω Z T Φ h h0

/-- One extraction along the sizes P without its marks, with the exact law and the exploration. -/
theorem bare_mixed (hR : H18.RealizedExists) (hF : I01.FiniteFanRealization) (hM : S48.FanMesh) (hm : MosaicLimitsExist)
    (h1 : PlacedAll) (h3 : TreeDetermines) (h4 : SpatialFromPlaced) {P : ℕ → ℝ} (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (x : RawSurfaceData Ω), Bare x ∧ x.primary.scale = P ∧
      (EvenRed (x.primary.law.map (surfaceInput x)) ∧ MixedPair (x.primary.law.map (surfaceInput x))) := by
  exact bare_of hR (fun _ _ _ _ _ _ _ _ h => P1854.tree_meas h) hF hM hm h1 h3 h4 hP hPl

/-- **One input law for all whole sizes, with even frame and exact law.** -/
theorem sharedMixed_of (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw)
    (a1 : I01.FiniteFanRealization) (a2 : S48.FanMesh) (a3 : S48.TreeExists) (a4 : S48.FanExists)
    (a5 : S48.FanTheorem) (a6 : I01.MosaicLimitsExist) (h1 : P1637.Gap1) (h3 : P1637.Gap3) (h4 : P1637.Gap4) (h5 : P1637.Gap5) (h6 : P1637.Gap6)
    (h7 : P1637.Gap7) (hR : H18.RealizedExists) : ∃ Λ, I01.IsSharedInput Λ ∧ MixedPair Λ := by
  have h2 := EmbeddingMixed_of h9 hL hC
  obtain ⟨Ω, _, _, x, hx, hsc, he, hm⟩ := bare_mixed hR a1 a2 a6 h1 (treeDetermines_of h2 h3 h4) h5
    (P := fun j : ℕ => (j : ℝ) + 1) (fun j => by positivity) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨Ω', _, _, y, ⟨b1, b2⟩, hy⟩ := h6 Ω x hx
  obtain ⟨Ω'', _, _, z, ⟨c1, c2⟩, d1, d2, d3⟩ := h7 Ω' y hy
  have hm' : MixedPair (z.primary.law.map (I01.surfaceInput z)) := by rw [c2, b2]; exact hm
  refine ⟨_, ⟨⟨_, supply_of_all a3 a5 a6 d1 (c1.trans (b1.trans hsc)) d2 d3⟩, ?_, ?_, hm'⟩, hm'⟩
  · change EvenRed (z.primary.law.map (I01.surfaceInput z))
    rw [c2, b2]; exact he
  · change I01.FreeMarks (z.primary.law.map (I01.surfaceInput z))
    rw [c2, b2]; exact P1833.free_of_bare hx

end CriticalFK.P1816
#print axioms CriticalFK.P1816.sharedMixed_of
