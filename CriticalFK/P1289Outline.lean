import CriticalFK.P559Plan

/-! Initial proof outline. The measure-theoretic and finite-reader obligations
are kept separate from the compatible-route assertion. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1289
open I01 P559

def FiniteReaders : Prop :=
  I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c, c.Separable → ∀ j, Measurable (finiteJointAt p F c j)

def TestReaders : Prop :=
  ∀ c (b : Fin c.blocks) n,
    MeasurableSet {x | jointStrict c b n x} ∧ Measurable (jointPrefix c b n)

def CompatibleCoupling : Prop :=
  S08.P5_11 → I01.L7_15_birth_keys_actual → I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c, c.Separable → ∀ (b : Fin c.blocks) bound n,
      limitChartJoint p L c bound ≠ 0 →
      ∀ ι : ℕ → ℕ, StrictMono ι → ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ)
          (Y : ℕ → Ξ → BlockJoint c) (Z : Ξ → BlockJoint c),
          IsProbabilityMeasure Q ∧ (∀ j, Measurable (Y j)) ∧ Measurable Z ∧
          (∀ j, Q.map (Y j) = normalized (emptyJoint c)
            (finiteChartJoint p F c bound (ι (κ j)))) ∧
          Q.map Z = normalized (emptyJoint c) (limitChartJoint p L c bound) ∧
          ∀ᵐ ω ∂Q, Tendsto (fun j => Y j ω) atTop (𝓝 (Z ω)) ∧
            ((jointCompatible c b n (Z ω) ∧ jointStrict c b n (Z ω)) →
              ∀ᶠ j in atTop, jointPrefix c b n (Y j ω) = true)

theorem Gap1_outline (hf : FiniteReaders) (ht : TestReaders)
    (hc : CompatibleCoupling) : P559.Gap1 := by
  intro hr hb hfan Ω _ p F L hp c hsep
  refine ⟨hf hfan Ω p F L hp c hsep, ?_⟩
  intro b bound n
  exact ⟨(measurableSet_jointCompatible c b n).inter (ht c b n).1, (ht c b n).2,
    hc hr hb hfan Ω p F L hp c hsep b bound n⟩

end CriticalFK.P1289
