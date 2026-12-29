import CriticalFK.P559Plan

/-! P1292: separate the coordinate equalizer from finite support. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.P1292
open I01

def freshEqualizer (c : FiniteChartCode) (b : Fin c.blocks) : Set (BlockJoint c) :=
  {x | ∀ i, (x.2.2.2.1 (some b) i).1 = true →
    ∀ a, a ≠ [] → payloadTree (x.2.1 b).2 i 0 a = P559.continuation c b i x a}

def EqualizerRegular : Prop := ∀ c b,
  IsClosed (freshEqualizer c b) ∧ MeasurableSet (freshEqualizer c b)

def FiniteSupport : Prop :=
  I01.FiniteFanRealization → I01.L7_15_birth_keys_actual →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable → ∀ b bound j,
      finiteChartJoint p F c bound j (freshEqualizer c b)ᶜ = 0

theorem Gap4_outline (hreg : EqualizerRegular) (hfin : FiniteSupport) : P559.Gap4 := by
  intro hf hb Ω _ p F L hp c hc b
  exact ⟨(hreg c b).1, (hreg c b).2, hfin hf hb Ω p F L hp c hc b⟩

#print axioms Gap4_outline
end CriticalFK.P1292
