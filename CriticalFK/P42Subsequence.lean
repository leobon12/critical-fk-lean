import CriticalFK.P42Certificate
import CriticalFK.P42Uniform

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P42
open CriticalFK.S01 Lib.N76_1VagueCertificate

/-- One almost surely convergent subsequence for a countable family. -/
theorem subseq_countable {Ω J : Type} [MeasurableSpace Ω] [Countable J]
    {P : Measure Ω} {X : J → ℕ → Ω → ℝ} {Y : J → Ω → ℝ}
    (h : ∀ j, TendstoInMeasure P (X j) atTop (Y j)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => X j (ns n) ω) atTop (𝓝 (Y j ω)) := by
  cases isEmpty_or_nonempty J with
  | inl hj => exact ⟨id, strictMono_id, ae_of_all _ fun _ j => isEmptyElim j⟩
  | inr hj =>
    obtain ⟨v, hv⟩ := exists_surjective_nat J
    obtain ⟨ns, hns, hae⟩ := LBMHigherDim.exists_subseq_ae_tendsto_family (fun n => h (v n))
    refine ⟨ns, hns, hae.mono fun ω hω j => ?_⟩
    obtain ⟨n, rfl⟩ := hv j
    exact hω n

/-- Joint subsequences for local weak convergence and locally uniform random functions. -/
theorem subseq_local {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {N : ℕ → Ω → Measure ℂ} {M : Ω → Measure ℂ}
    {F : ℕ → Ω → ℂ → ℝ} {G : Ω → ℂ → ℝ}
    (hN : ∀ n, ∀ᵐ ω ∂P, LocalMeasure U (N n ω) ∧ ContinuousOn (F n ω) (points U))
    (hM : ∀ᵐ ω ∂P, LocalMeasure U (M ω) ∧ ContinuousOn (G ω) (points U))
    (hw : ∀ φ : C(ℂ, ℝ), TestIn U φ →
      TendstoInMeasure P (fun n ω => ∫ z, φ z ∂N n ω) atTop (fun ω => ∫ z, φ z ∂M ω))
    (hu : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ η > 0,
      Tendsto (fun n => P {ω | ∃ z ∈ K, η < |F n ω z - G ω z|}) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      (∀ n, LocalMeasure U (N (ns n) ω) ∧ ContinuousOn (F (ns n) ω) (points U)) ∧
      (LocalMeasure U (M ω) ∧ ContinuousOn (G ω) (points U)) ∧
      (∀ f : ℂ → ℝ, LocalTest (points U) f →
        Tendsto (fun n => ∫ z, f z ∂N (ns n) ω) atTop (𝓝 (∫ z, f z ∂M ω))) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ ε > 0,
        ∀ᶠ n in atTop, ∀ z ∈ K, |F (ns n) ω z - G ω z| < ε := by
  obtain ⟨D, hDc, hDt, hD⟩ := exists_test_certificate U
  letI : Countable D := hDc.to_subtype
  obtain ⟨K, hK, hKU, -, -, -, hcover⟩ := exists_compact_cover U.isOpen
  let X : D ⊕ ℕ → ℕ → Ω → ℝ := Sum.elim
    (fun f n ω => ∫ z, f.val z ∂N n ω)
    (fun j n ω => compactError (K j) (F n ω) (G ω))
  let Y : D ⊕ ℕ → Ω → ℝ := Sum.elim
    (fun f ω => ∫ z, f.val z ∂M ω) (fun _ _ => 0)
  have hXY : ∀ j, TendstoInMeasure P (X j) atTop (Y j) := by
    intro j
    cases j with
    | inl f => exact hw ⟨f.val, (hDt f.val f.property).1⟩ (hDt f.val f.property).2
    | inr j => exact compactError_inMeasure (hu (K j) (hK j) (hKU j))
  obtain ⟨ns, hns, hae⟩ := subseq_countable hXY
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, ae_all_iff.2 (fun n => hN (ns n)), hM] with ω hω hn hm
  refine ⟨hn, hm, hD _ _ (fun n => (hn n).1) hm.1 ?_, ?_⟩
  · intro f hf
    exact hω (Sum.inl ⟨f, hf⟩)
  · intro A hA hAU ε hε
    obtain ⟨j, hj⟩ := hcover A hAU hA
    have hc := Metric.tendsto_nhds.1 (hω (Sum.inr j)) ε hε
    filter_upwards [hc] with n hnc
    intro z hz
    have hb := le_compactError (hK j) ((hn n).2.mono (hKU j))
      (hm.2.mono (hKU j)) (hj hz)
    change dist (compactError (K j) (F (ns n) ω) (G ω)) 0 < ε at hnc
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (compactError_nonneg _ _ _)] at hnc
    exact hb.trans_lt hnc

end CriticalFK.P42
