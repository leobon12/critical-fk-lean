import CriticalFK.I01DefsSurface
import CriticalFK.P191MarkedBundle

/-! I01 has now incorporated this repair. This file does not assert existence
of a raw extraction. -/
noncomputable section
open MeasureTheory ProbabilityTheory

namespace CriticalFK.P538
open I01

abbrev UnmarkedSample :=
  Σ k : ℕ, (ST1.F (ST4.size k) × Seeds) × ST1.Flag (ST4.size k)

def forgetMarks (z : PalmSample) : UnmarkedSample :=
  ⟨z.1, ((z.2.1.1.1, z.2.1.2), z.2.2)⟩

theorem forgetMarks_measurable : Measurable forgetMarks := by
  apply P191.measurable_sigma_out
  intro k
  have hc : Measurable (fun z : ST1.Sample (ST4.size k) => z.1) :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  exact (P191.measurable_sigma_in k).comp
    (((hc.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)

def unmarkedNeutralPast {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (ω : Ω) : S12.PrimaryInput × (ℕ → UnmarkedSample) :=
  ((x.primary.limit ω).tree, fun j => forgetMarks (x.primary.finite j ω))

def IsUnmarkedNeutralEmbedding {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) : Prop :=
  ∃ q : Kernel S12.PrimaryInput EmbeddedPart, IsMarkovKernel q ∧
    x.primary.law.map (fun ω => (unmarkedNeutralPast x ω, embeddedPart x ω)) =
      (x.primary.law.map (unmarkedNeutralPast x)) ⊗ₘ q.comap Prod.fst measurable_fst

theorem unmarkedNeutralPast_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (h : IsPrimaryExtraction x.primary) :
    Measurable (unmarkedNeutralPast x) := by
  exact h.2.2.1.2.1.prodMk
    (Measurable.of_eval fun j => forgetMarks_measurable.comp (h.2.1 j).2.1)

/-- Palm weighting does not read the three area marks. -/
theorem palmWeight_forgetMarks (z z' : PalmSample)
    (h : forgetMarks z = forgetMarks z') (P : ℝ) :
    palmWeight P z = palmWeight P z' := by
  obtain ⟨k, ⟨⟨c, m⟩, s⟩, t⟩ := z
  obtain ⟨k', ⟨⟨c', m'⟩, s'⟩, t'⟩ := z'
  simp only [forgetMarks, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have h := eq_of_heq h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

/-- I01 has incorporated exactly the mark-erasure contract checked here. -/
theorem unmarkedNeutralEmbedding_eq {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) : IsUnmarkedNeutralEmbedding x = I01.IsNeutralEmbedding x := rfl

theorem neutralPast_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (h : IsPrimaryExtraction x.primary) :
    Measurable (I01.neutralPast x) := unmarkedNeutralPast_measurable x h

end CriticalFK.P538
