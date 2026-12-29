import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! P1300, the model-independent half of the likelihood graph. If the actual laws are locally
close in total variation to a continuous density times the reference laws, then the clipped
Radon-Nikodym weights converge jointly with the macro coordinates, and the limiting weight is
the clipped derivative of the two macro limits. Part one: L1 bounds and the limit density. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1300

variable {E M : Type} [MeasurableSpace E] [TopologicalSpace M] [MeasurableSpace M]

/-- On sets above V the law A_j is the density g over R_j, up to a uniform vanishing error. -/
def CloseOn (A R : ℕ → Measure E) (π : E → M) (g : M → ℝ) (V : Set M) : Prop :=
  ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ B : Set E, MeasurableSet B →
    B ⊆ π ⁻¹' V → |(A j).real B - ∫ e in B, g (π e) ∂R j| ≤ η j

omit [TopologicalSpace M] [MeasurableSpace M] in
theorem CloseOn.mono {A R : ℕ → Measure E} {π : E → M} {g : M → ℝ} {V W : Set M}
    (h : CloseOn A R π g V) (hW : W ⊆ V) : CloseOn A R π g W := by
  obtain ⟨η, h0, h1⟩ := h
  exact ⟨η, h0, h1.mono fun j hj B hB hBW => hj B hB (hBW.trans (preimage_mono hW))⟩

/-- An R-null set which carries the singular part of A; off it A has its derivative. -/
theorem exists_null (A R : Measure E) [IsFiniteMeasure A] [IsFiniteMeasure R] :
    ∃ N, MeasurableSet N ∧ R N = 0 ∧ ∀ B, MeasurableSet B →
      ∫ e in B, (A.rnDeriv R e).toReal ∂R = A.real (B \ N) := by
  obtain ⟨S, hS, h1, h2⟩ := A.mutuallySingular_singularPart R
  refine ⟨Sᶜ, hS.compl, h2, fun B hB => ?_⟩
  have h3 : A (B \ Sᶜ) = R.withDensity (A.rnDeriv R) (B \ Sᶜ) := by
    conv_lhs => rw [A.haveLebesgueDecomposition_add R, Measure.add_apply]
    rw [measure_mono_null (fun e he => not_not.1 he.2) h1, zero_add]
  have h4 : R.withDensity (A.rnDeriv R) (B \ Sᶜ) = R.withDensity (A.rnDeriv R) B :=
    measure_congr ((withDensity_absolutelyContinuous _ _).ae_eq (diff_null_ae_eq_self h2))
  rw [integral_toReal (Measure.measurable_rnDeriv A R).aemeasurable
    (ae_restrict_of_ae (Measure.rnDeriv_lt_top A R)), ← withDensity_apply _ hB, measureReal_def,
    h3, h4]

/-- Uniform closeness on sets gives the L1 distance of the densities. -/
theorem l1_le (A R : Measure E) [IsFiniteMeasure A] [IsFiniteMeasure R]
    (G : E → ℝ) (hG : Measurable G) (V : Set E) (hV : MeasurableSet V) (hGi : IntegrableOn G V R)
    (η : ℝ) (h : ∀ B, MeasurableSet B → B ⊆ V → |A.real B - ∫ e in B, G e ∂R| ≤ η) :
    ∫ e in V, |(A.rnDeriv R e).toReal - G e| ∂R ≤ 2 * η := by
  let ρ := fun e => (A.rnDeriv R e).toReal
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv A R).ennreal_toReal
  have hρ : Integrable ρ R := Measure.integrable_toReal_rnDeriv
  let P := V ∩ {e | G e ≤ ρ e}
  let Q := V ∩ {e | ρ e < G e}
  have hP : MeasurableSet P := hV.inter (measurableSet_le hG hρm)
  have hQ : MeasurableSet Q := hV.inter (measurableSet_lt hρm hG)
  have hu : P ∪ Q = V := by
    ext e
    simp only [P, Q, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he; rcases le_or_gt (G e) (ρ e) with h | h
      · exact .inl ⟨he, h⟩
      · exact .inr ⟨he, h⟩
  have hd : Disjoint P Q := disjoint_left.2 fun e h1 h2 => (not_lt.2 (show G e ≤ ρ e from h1.2)) h2.2
  have hi : IntegrableOn (fun e => |ρ e - G e|) V R := (hρ.integrableOn.sub hGi).abs
  have hPi := hGi.mono_set (show P ⊆ V from inter_subset_left)
  have hQi := hGi.mono_set (show Q ⊆ V from inter_subset_left)
  obtain ⟨N, hNm, hNR, hN⟩ := exists_null A R
  have hz : ∀ B : Set E, ∫ e in B \ N, G e ∂R = ∫ e in B, G e ∂R := fun B =>
    setIntegral_congr_set (diff_null_ae_eq_self hNR)
  have e1 : ∫ e in P, |ρ e - G e| ∂R = A.real (P \ N) - ∫ e in P \ N, G e ∂R := by
    rw [hz, ← hN P hP, ← integral_sub hρ.integrableOn hPi]
    exact setIntegral_congr_fun hP fun e he => abs_of_nonneg (sub_nonneg.2 he.2)
  have e2 : ∫ e in Q, |ρ e - G e| ∂R = -(A.real (Q \ N) - ∫ e in Q \ N, G e ∂R) := by
    rw [hz, ← hN Q hQ, ← integral_sub hρ.integrableOn hQi, ← integral_neg]
    exact setIntegral_congr_fun hQ fun e he => abs_of_neg (sub_neg.2 he.2)
  have e3 : ∫ e in V, |ρ e - G e| ∂R =
      (∫ e in P, |ρ e - G e| ∂R) + ∫ e in Q, |ρ e - G e| ∂R := by
    conv_lhs => rw [← hu]
    exact setIntegral_union hd hQ (hi.mono_set inter_subset_left) (hi.mono_set inter_subset_left)
  change ∫ e in V, |ρ e - G e| ∂R ≤ 2 * η
  rw [e3, e1, e2]
  have h1 := (le_abs_self _).trans (h _ (hP.diff hNm) (diff_subset.trans inter_subset_left))
  have h2 := (neg_le_abs _).trans (h _ (hQ.diff hNm) (diff_subset.trans inter_subset_left))
  linarith

section Limits
variable [BorelSpace M] {A R : ℕ → Measure E} {π : E → M} {g : M → ℝ} {V : Set M}

theorem integrableOn_pull [∀ j, IsFiniteMeasure (R j)] (hπ : Measurable π) (hg : Measurable g)
    (hV : IsOpen V) {C : ℝ} (hC : ∀ s ∈ V, |g s| ≤ C) (j : ℕ) :
    IntegrableOn (fun e => g (π e)) (π ⁻¹' V) (R j) := by
  refine Integrable.mono' (integrable_const C) (hg.comp hπ).aestronglyMeasurable ?_
  exact (ae_restrict_iff' (hπ hV.measurableSet)).2 (.of_forall fun e he => hC _ he)

theorem l1_tendsto [∀ j, IsFiniteMeasure (A j)] [∀ j, IsFiniteMeasure (R j)]
    (hπ : Measurable π) (hg : Measurable g) (hV : IsOpen V) {C : ℝ}
    (hC : ∀ s ∈ V, |g s| ≤ C) (h : CloseOn A R π g V) :
    Tendsto (fun j => ∫ e in π ⁻¹' V, |((A j).rnDeriv (R j) e).toReal - g (π e)| ∂R j) atTop
      (𝓝 0) := by
  obtain ⟨η, h0, h1⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h0.const_mul 2) (.of_forall fun j => integral_nonneg fun e => abs_nonneg _)
    (h1.mono fun j hj => l1_le (A j) (R j) _ (hg.comp hπ) _ (hπ hV.measurableSet)
      (integrableOn_pull hπ hg hV hC j) _ hj)

/-- The singular parts vanish above V. -/
theorem sing_tendsto [∀ j, IsFiniteMeasure (A j)] [∀ j, IsFiniteMeasure (R j)]
    (hπ : Measurable π) (hV : IsOpen V) (h : CloseOn A R π g V) :
    Tendsto (fun j => ((A j).singularPart (R j)).real (π ⁻¹' V)) atTop (𝓝 0) := by
  obtain ⟨η, h0, h1⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (.of_forall fun j => measureReal_nonneg) (h1.mono fun j hj => ?_)
  obtain ⟨S, hS, hs1, hs2⟩ := (A j).mutuallySingular_singularPart (R j)
  have h2 := hj (π ⁻¹' V ∩ Sᶜ) ((hπ hV.measurableSet).inter hS.compl) inter_subset_left
  rw [setIntegral_measure_zero _ (measure_mono_null inter_subset_right hs2), sub_zero] at h2
  refine le_trans ?_ ((le_abs_self _).trans h2)
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc (A j).singularPart (R j) (π ⁻¹' V)
      ≤ (A j).singularPart (R j) ((π ⁻¹' V ∩ Sᶜ) ∪ S) := measure_mono fun e he => by
        by_cases hes : e ∈ S
        · exact .inr hes
        · exact .inl ⟨he, hes⟩
    _ ≤ (A j).singularPart (R j) (π ⁻¹' V ∩ Sᶜ) + (A j).singularPart (R j) S := measure_union_le _ _
    _ = (A j).singularPart (R j) (π ⁻¹' V ∩ Sᶜ) := by rw [hs1, add_zero]
    _ ≤ A j (π ⁻¹' V ∩ Sᶜ) := (A j).singularPart_le (R j) _

/-- A test which vanishes outside of V, times g, is continuous. -/
theorem continuous_mul_of_vanish (hV : IsOpen V) (hgc : ContinuousOn g V) {C : ℝ}
    (hC : ∀ s ∈ V, |g s| ≤ C) (φ : M →ᵇ ℝ) (hφ : ∀ s ∉ V, φ s = 0) :
    Continuous fun s => φ s * g s := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  by_cases hs : s ∈ V
  · exact φ.continuous.continuousAt.mul (hgc.continuousAt (hV.mem_nhds hs))
  · have h0 : φ s * g s = 0 := by rw [hφ s hs, zero_mul]
    change Tendsto _ _ (𝓝 (φ s * g s))
    rw [h0]
    refine squeeze_zero_norm (a := fun x => |φ x| * |C|) (fun x => ?_) ?_
    · by_cases hx : x ∈ V
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_abs_self C)) (abs_nonneg _)
      · simp [hφ x hx]
    · have h2 : Continuous fun x => |φ x| * |C| := φ.continuous.abs.mul continuous_const
      simpa [hφ s hs] using h2.tendsto s

/-- Tests with values in V identify the density of the macro limit. -/
theorem test_eq [∀ j, IsFiniteMeasure (A j)] [∀ j, IsFiniteMeasure (R j)]
    (hπ : Measurable π) (hg : Measurable g) (hV : IsOpen V)
    (hgc : ContinuousOn g V) {C : ℝ} (hC : ∀ s ∈ V, |g s| ≤ C) (h : CloseOn A R π g V)
    {A₀ R₀ : Measure M} (hA : S03.WeakLimit (fun j => (A j).map π) A₀)
    (hR : S03.WeakLimit (fun j => (R j).map π) R₀) (φ : M →ᵇ ℝ) (hφ : ∀ s ∉ V, φ s = 0) :
    ∫ s, φ s ∂A₀ = ∫ s, φ s * g s ∂R₀ := by
  have hψ := continuous_mul_of_vanish hV hgc hC φ hφ
  let ψ : M →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hψ (‖φ‖ * |C|) (by
    intro s
    by_cases hs : s ∈ V
    · rw [norm_mul]
      exact mul_le_mul (φ.norm_coe_le_norm s) ((hC s hs).trans (le_abs_self C)) (abs_nonneg _)
        (norm_nonneg _)
    · simp only [hφ s hs, zero_mul, norm_zero]; positivity)
  have h1 := hA.2.2 φ
  have h2 := hR.2.2 ψ
  have hd := ((l1_tendsto hπ hg hV hC h).add (sing_tendsto hπ hV h)).const_mul ‖φ‖
  rw [add_zero, mul_zero] at hd
  refine sub_eq_zero.1 (tendsto_nhds_unique (h1.sub h2) (squeeze_zero_norm (fun j => ?_) hd))
  let ρ := fun e => ((A j).rnDeriv (R j) e).toReal
  have hρ : Integrable ρ (R j) := Measure.integrable_toReal_rnDeriv
  have hφm : AEStronglyMeasurable (fun e => φ (π e)) (R j) :=
    (φ.continuous.measurable.comp hπ).aestronglyMeasurable
  have i1 : Integrable (fun e => ρ e * φ (π e)) (R j) :=
    hρ.mul_bdd hφm (.of_forall fun e => φ.norm_coe_le_norm _)
  have i2 : Integrable (fun e => ψ (π e)) (R j) :=
    Integrable.mono' (integrable_const ‖ψ‖) (ψ.continuous.measurable.comp hπ).aestronglyMeasurable
      (.of_forall fun e => ψ.norm_coe_le_norm _)
  have i3 : IntegrableOn (fun e => ‖φ‖ * |ρ e - g (π e)|) (π ⁻¹' V) (R j) :=
    ((hρ.integrableOn.sub (integrableOn_pull hπ hg hV hC j)).abs).const_mul _
  rw [integral_map hπ.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    integral_map hπ.aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
  have hφi : ∀ μ : Measure E, IsFiniteMeasure μ → Integrable (fun e => φ (π e)) μ := fun μ _ =>
    Integrable.mono' (integrable_const ‖φ‖) (φ.continuous.measurable.comp hπ).aestronglyMeasurable
      (.of_forall fun e => φ.norm_coe_le_norm _)
  have e1 : ∫ e, φ (π e) ∂A j =
      ∫ e, φ (π e) ∂(A j).singularPart (R j) + ∫ e, ρ e * φ (π e) ∂R j := by
    conv_lhs => rw [(A j).haveLebesgueDecomposition_add (R j)]
    rw [integral_add_measure (hφi _ inferInstance) (hφi _ inferInstance),
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top _ _)]
    rfl
  have e2 : ∫ e, (ρ e * φ (π e) - ψ (π e)) ∂R j =
      ∫ e in π ⁻¹' V, (ρ e * φ (π e) - ψ (π e)) ∂R j := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun e he => ?_).symm
    change ρ e * φ (π e) - φ (π e) * g (π e) = 0
    rw [hφ _ he]; ring
  have e3 : ‖∫ e, φ (π e) ∂(A j).singularPart (R j)‖ ≤
      ‖φ‖ * ((A j).singularPart (R j)).real (π ⁻¹' V) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := π ⁻¹' V) fun e he => hφ _ he]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun e _ => φ.norm_coe_le_norm _
  have e4 : ‖∫ e, (ρ e * φ (π e) - ψ (π e)) ∂R j‖ ≤
      ‖φ‖ * ∫ e in π ⁻¹' V, |ρ e - g (π e)| ∂R j := by
    rw [e2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le i3 (.of_forall fun e => ?_)
    change ‖ρ e * φ (π e) - φ (π e) * g (π e)‖ ≤ _
    rw [show ρ e * φ (π e) - φ (π e) * g (π e) = φ (π e) * (ρ e - g (π e)) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (abs_nonneg _)
  rw [e1, add_sub_assoc, ← integral_sub i1 i2, mul_add, add_comm (‖φ‖ * _)]
  exact (norm_add_le _ _).trans (add_le_add e3 e4)

end Limits
end CriticalFK.P1300
