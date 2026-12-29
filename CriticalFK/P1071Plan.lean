import CriticalFK.P1071Energy

/-! Two independent remaining parts of exact joined-record descent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1071
open LQGMetric InteractingSLE InteractingSLE.LocalSets
open QuantumZipper (H)

/-- Analytic part: alternating spatial Dirichlet projections converge to the
projection on the intersection domain. Prove the intersection identity for
the closed gradient spaces, then the two-projection convergence theorem.
Use N4_5O.KV, N4_5O.cov_eq_norm_proj and the completed cutoff/truncation
lemmas in N30_2CompletedMultiplier/N30_2CompletedTruncation. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Ω → Set ℂ),
    Measurable[_, hittingSigma] A → Measurable[_, hittingSigma] B →
    (∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) →
    (∀ ω, B ω ⊆ H ∧ IsOpen (H \ B ω)) →
    ∀ φ : TestOn upperHalfPlaneOpens,
      Tendsto (fun n => ∫ ω, sweepDefect n (A ω) (B ω) φ ∂P) atTop (𝓝 0)

/-- Probabilistic part: a finite spatial sweep bounds the unrecorded part
of the union mean by the excess Dirichlet energy. No convergence assertion
is assumed here. Use the full single-record kernels, P25.LSet.toGerm and
P25.germ_eq, retaining the entire distributions and every test. Conditional
independence is given the field; it is not independence of realized records.
Use P25Germ's L2 pairing calculation and the conditional Gaussian kernel
identities in P1012Kernels to justify each sweep. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h gA gB g : Ω → DistOn upperHalfPlaneOpens) (A B : Ω → Set ℂ)
    (vA vB : Ω → ℂ → ℝ),
    IsZeroBoundaryGFF upperHalfPlaneOpens h P →
    P25.LSet 𝒢 P h A gA vA → P25.LSet 𝒦 P h B gB vB →
    CondIndepEv (MeasurableSpace.comap h inferInstance) 𝒢 𝒦 P →
    Measurable[germSigma (fun ω => A ω ∪ B ω) h] g →
    (∀ᵐ ω ∂P, IsHarmonicDistOn (g ω) (H \ (A ω ∪ B ω))) →
    IsCondZeroBoundaryGFF P (germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦))
      (fun ω => H \ (A ω ∪ B ω)) (fun ω => h ω - g ω) →
    ∀ (φ : TestOn upperHalfPlaneOpens) (n : ℕ),
      (∫ ω, (g ω φ - (P[fun ω => h ω φ | 𝒢 ⊔ 𝒦]) ω) ^ 2 ∂P) ≤
        ∫ ω, sweepDefect n (A ω) (B ω) φ ∂P

/-- The missing pieces imply precisely the original requested statement. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) : P1012.Gap1 := by
  apply Gap1_outline
  intro Ω 𝒢 𝒦 mΩ P hP h gA gB g A B vA vB hh hA hB hi hgm hgh hgc φ
  have hAm := hA.meas.mono hA.le le_rfl
  have hBm := hB.meas.mono hB.le le_rfl
  have hCm := measurable_union_hitting hAm hBm
  have hℋ : germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦) ≤ mΩ :=
    sup_le (germSigma_le hCm hh.measurable) (sup_le hA.le hB.le)
  have hU : ∀ᵐ ω ∂P, IsOpen (H \ (A ω ∪ B ω)) ∧ H \ (A ω ∪ B ω) ⊆ H := by
    apply ae_of_all
    intro ω
    refine ⟨?_, sdiff_subset⟩
    have he : H \ (A ω ∪ B ω) = (H \ A ω) ∩ (H \ B ω) := by
      ext z
      simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
      tauto
    rw [he]
    exact (hA.rel ω).2.inter (hB.rel ω).2
  have hX : MemLp (fun ω => h ω φ) 2 P :=
    (hh.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hge := Sec5.Aux61OldB.ae_eq_condExp_of_isCondZeroBoundaryGFF
    hℋ hU hh.measurable (hgm.mono le_sup_left le_rfl) hgc φ
    (hX.integrable one_le_two)
  exact recorded_of_sq_le (((hX.condExp one_le_two).ae_eq hge.symm))
    (hX.condExp one_le_two) stronglyMeasurable_condExp.measurable
    (h1 Ω P A B hAm hBm hA.rel hB.rel φ)
    (h2 Ω 𝒢 𝒦 P h gA gB g A B vA vB hh hA hB hi hgm hgh hgc φ)

end CriticalFK.P1071
