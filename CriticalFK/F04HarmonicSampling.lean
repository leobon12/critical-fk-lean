import CriticalFK.F04LocalizedDynkin

/-! # Conditional sampling of the localized harmonic density. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup CriticalFK.F04.Markov

theorem raw_stopped_power_identity {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (z : ℝ × ℝ)
    {σ τ : CadlagPath → ℝ≥0} (hmσ : Measurable σ) (hmτ : Measurable τ)
    (hσ : IsStoppingTime 𝓕.rightCont (fun w => (σ w : WithTop ℝ≥0)))
    (hτ : IsStoppingTime 𝓕.rightCont (fun w => (τ w : WithTop ℝ≥0)))
    (hle : ∀ w, σ w ≤ τ w) {T : ℝ≥0} (hT : ∀ w, τ w ≤ T)
    (hp : ∀ᵐ w ∂P, ∀ t < τ w, z + w.val t ∈ Icc a b ×ˢ Icc a b)
    (hoσ : ∀ᵐ w ∂P, a ≤ (z + w.val (σ w)).1 ∨ a ≤ (z + w.val (σ w)).2)
    (hoτ : ∀ᵐ w ∂P, a ≤ (z + w.val (τ w)).1 ∨ a ≤ (z + w.val (τ w)).2)
    {A : Set CadlagPath} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ w in A, dynkin (killedPower k) z (σ w) w ∂P) =
      ∫ w in A, dynkin (killedPower k) z (τ w) w ∂P := by
  letI := hP.1
  have hpσ : ∀ᵐ w ∂P, ∀ t < σ w, z + w.val t ∈ Icc a b ×ˢ Icc a b := by
    filter_upwards [hp] with w hw
    exact fun t ht => hw t (ht.trans_le (hle w))
  have h1 := stopped_power_dynkin_tendsto (P := P.restrict A) k ha z hmσ
    (fun w => (hle w).trans (hT w)) (ae_restrict_of_ae hpσ) (ae_restrict_of_ae hoσ)
  have h2 := stopped_power_dynkin_tendsto (P := P.restrict A) k ha z hmτ hT
    (ae_restrict_of_ae hp) (ae_restrict_of_ae hoτ)
  apply tendsto_nhds_unique h1
  apply h2.congr
  intro n
  exact (raw_stopped_compact_identity hP h𝓕 (powerApprox_contDiff k n)
    (powerApprox_compact k n) z hσ hτ hle hT hA).symm

theorem boxExit_harmonic_sampling {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) {σ : CadlagPath → ℝ≥0} (hmσ : Measurable σ)
    (hσ : IsStoppingTime 𝓕.rightCont (fun w => (σ w : WithTop ℝ≥0)))
    (hle : ∀ w, σ w ≤ boxExit z a b T w)
    {A : Set CadlagPath} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ w in A, killedPower 2 (z + w.val (σ w)) ∂P) =
      ∫ w in A, killedPower 2 (z + w.val (boxExit z a b T w)) ∂P := by
  have ho := raw_boxExit_overshoot hP hz T
  have hoσ : ∀ᵐ w ∂P, a ≤ (z + w.val (σ w)).1 ∨ a ≤ (z + w.val (σ w)).2 :=
    ho.mono fun w hw => hw _ (hle w)
  have hoτ : ∀ᵐ w ∂P, a ≤ (z + w.val (boxExit z a b T w)).1 ∨
      a ≤ (z + w.val (boxExit z a b T w)).2 := ho.mono fun w hw => hw _ le_rfl
  have h := raw_stopped_power_identity hP h𝓕 2 ha z hmσ (measurable_boxExit h𝓕 z a b T)
    hσ (boxExit_stopping h𝓕 z a b T) hle (boxExit_le z a b T)
    (ae_of_all _ fun w t ht => boxExit_before z a b T w ht) hoσ hoτ hA
  have hDσ (w : CadlagPath) : dynkin (killedPower 2) z (σ w) w =
      killedPower 2 (z + w.val (σ w)) := by
    rw [dynkin, drift_killed_harmonic_zero ha (fun t ht =>
      boxExit_before z a b T w (ht.trans_le (hle w))), sub_zero]
  have hDτ (w : CadlagPath) : dynkin (killedPower 2) z (boxExit z a b T w) w =
      killedPower 2 (z + w.val (boxExit z a b T w)) := by
    rw [dynkin, drift_killed_harmonic_zero ha (fun t ht => boxExit_before z a b T w ht), sub_zero]
  simpa only [hDσ, hDτ] using h

#print axioms raw_stopped_power_identity
#print axioms boxExit_harmonic_sampling

end CriticalFK.F04.Localization
