import CriticalFK.P1491Defs

/-! P1491: from sequences to tightness with one constant. No measurability is used: `Caught` speaks about arbitrary sets. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

/-- A property of the chart of one sample, with the unit of time `r`, a free parameter in `ι` and a constant. -/
abbrev ChartProp (ι : Type) := ℝ → ∀ (w : PalmSample × TargetedSample) (J : JoinedDisk w.2.main.1 w.2.main.2),
  (ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere) → ι → ℝ → Prop

variable {ι : Type}

/-- The samples with a chart and a parameter in `T` for which the property fails. -/
def Fails (red : Bool) (T : ℝ → PalmSample × TargetedSample → ι → Prop) (Q : ChartProp ι) (r ε : ℝ) : Set (PalmSample × TargetedSample) :=
  {w | ∃ J h i, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h ∧ T r w i ∧ ¬ Q r w J h i ε}

/-- Every converging sequence has the property infinitely often, with some constant. -/
def Eventual (red : Bool) (T : ℝ → PalmSample × TargetedSample → ι → Prop) (Q : ChartProp ι) : Prop :=
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∀ (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (i : ℕ → ι), (∀ n, T (ρ n) (w n) (i n)) →
    (∃ τ : ℚ, ∀ n, (w n).2.base = ⌊(τ : ℝ) * ρ n⌋₊) →
    (∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)) → (∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)) →
    ∀ s X view σ, Traced ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ →
      ∃ ε > 0, ∃ᶠ n in atTop, Q (ρ n) (w n) (J n) (h n) (i n) ε

/-- **Tightness with one constant.** -/
theorem tight {red : Bool} {e : PassageCase} {δ : TargetedDesign} (hC : Caught red e δ) {T : ℝ → PalmSample × TargetedSample → ι → Prop}
    {Q : ChartProp ι} (hQ : ∀ r w J h i ε ε', ε' ≤ ε → Q r w J h i ε → Q r w J h i ε') (H : Eventual red T Q) {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ r : ℝ in atTop, pairedLaw red e δ r (unitPerimeter r) (Fails red T Q r ε) ≤ η := by
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  have hex : ∀ k : ℕ, ∃ r : ℝ, (k:ℝ) ≤ r ∧ (η : ℝ≥0∞) < pairedLaw red e δ r (unitPerimeter r) (Fails red T Q r (1 / ((k:ℝ) + 1))) := by
    intro k
    obtain ⟨r, h1, h2⟩ := ((hcon _ (hk k)).and_eventually (eventually_ge_atTop (k:ℝ))).exists
    exact ⟨r, h2, h1⟩
  choose ρ hρ hB using hex
  have hρt : Tendsto ρ atTop atTop := tendsto_atTop_mono hρ tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, w, hw, hT⟩ := hC ρ hρt η hη _ fun k => (hB k).le
  choose J h i h1 h2 h3 h4 using fun n => (hw n).1
  obtain ⟨s, X, view, σ, hTr⟩ := hT J h h1 h2
  obtain ⟨ε, hε, h5⟩ := H (ρ ∘ φ) (hρt.comp hφ.tendsto_atTop) w J h i h3 ⟨δ.time, fun n => (hw n).2⟩ h1 h2 s X view σ hTr
  have hz : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨n, h6, h7⟩ := (h5.and_eventually (hz.eventually (gt_mem_nhds hε))).exists
  exact h4 n (hQ _ _ _ _ _ _ _ h7.le h6)

end CriticalFK.P1491
