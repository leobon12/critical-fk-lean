import CriticalFK.P653Plan
import CriticalFK.P908Rim

/-! P1276: restoring a disk weight from a measurable ancestral readout. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1276
open S07 S48 P653

/-- The sole readout needed for restoring a disk weight. -/
def MassReadout : Prop :=
  ∀ p : ℝ, ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → ∀ a b : List ℕ,
    ∃ F : History (a ++ b) → ℝ≥0∞, Measurable F ∧
      (fun z => F (history Φ (a ++ b) z)) =ᵐ[Φ.law] mass p Φ a b

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {T : TreeSpace Ω} {Φ : FanSpace T Z}

lemma measurable_history (hΦ : IsFan Φ) (a : List ℕ) :
    Measurable (history Φ a) := by
  exact measurable_pi_iff.mpr fun b =>
    hΦ.1.2.2.1.comp (hΦ.2.2.2.2.1 b.1)

/-- Product integration suffices once the mass has an ancestral readout. -/
theorem Gap8_plan (hr : MassReadout) : P653.Gap8 := by
  intro hd p Ω Z _ _ T Φ hΦ a b g mg
  obtain ⟨F, mF, hF⟩ := hr p Ω Z T Φ hΦ a b
  let H := fun z => (history Φ (a ++ b) z, Φ.marks z)
  let D := fun z => T.disk (Φ.node z (a ++ b))
  have mH : Measurable H :=
    (measurable_history hΦ _).prodMk hΦ.2.2.2.2.2.1
  have mD : Measurable D := hΦ.1.2.1.comp (hΦ.2.2.2.2.1 _)
  have mF' : Measurable (fun q : History (a ++ b) × (List ℕ → ℕ → ℝ) => F q.1) :=
    mF.comp measurable_fst
  have mFG : Measurable fun q : (History (a ++ b) × (List ℕ → ℕ → ℝ)) × LoopDisk =>
      F q.1.1 * g q.2 := (mF.comp measurable_fst.fst).mul (mg.comp measurable_snd)
  have he : (fun z => F (H z).1 * g (D z)) =ᵐ[Φ.law]
      weightedMass p Φ a b g := by
    filter_upwards [hF] with z hz
    exact congrArg (fun x => x * g (D z)) hz
  refine ⟨((mFG.comp (mH.prodMk mD)).aemeasurable.congr he), ?_⟩
  have : IsProbabilityMeasure Φ.law := hΦ.2.2.2.1
  have : IsProbabilityMeasure unitLaw := P660.unit_prob hΦ.1
  calc
    (∫⁻ z, weightedMass p Φ a b g z ∂Φ.law) =
        ∫⁻ z, F (H z).1 * g (D z) ∂Φ.law := lintegral_congr_ae he.symm
    _ = ∫⁻ q, F q.1.1 * g q.2 ∂Φ.law.map (fun z => (H z, D z)) :=
      (lintegral_map mFG (mH.prodMk mD)).symm
    _ = ∫⁻ q, F q.1.1 * g q.2 ∂(Φ.law.map H).prod unitLaw := by
      rw [show Φ.law.map (fun z => (H z, D z)) =
        (Φ.law.map H).prod unitLaw from hd Ω Z T Φ hΦ (a ++ b)]
    _ = (∫⁻ q, F q.1 ∂Φ.law.map H) * ∫⁻ y, g y ∂unitLaw :=
      lintegral_prod_mul mF'.aemeasurable mg.aemeasurable
    _ = (∫⁻ z, mass p Φ a b z ∂Φ.law) * ∫⁻ y, g y ∂unitLaw := by
      exact congrArg (fun x => x * ∫⁻ y, g y ∂unitLaw)
        ((lintegral_map mF' mH).trans (lintegral_congr_ae hF))

end CriticalFK.P1276
#print axioms CriticalFK.P1276.Gap8_plan
