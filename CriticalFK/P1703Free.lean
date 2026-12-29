import CriticalFK.P1637Bare
import CriticalFK.P589Surface

/-! P1703: E is a random variable up to a null set (from the neutrality), and its marks stay free if a function of the reading and of
E without marks is added to what is given. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1703
open I01 P1637

theorem free_push_of {W S T : Type} [MeasurableSpace W] [MeasurableSpace S] [MeasurableSpace T] {μ : Measure W} [IsFiniteMeasure μ]
    {n : W → S} {E : W → EmbeddedPart} (hn : Measurable n) (hE : Measurable E) (h : FreeMarksGiven μ n E)
    {Ψ : S × EmbeddedPart → T} (hΨ : Measurable Ψ) : FreeMarksGiven μ (fun ω => Ψ (n ω,erase (E ω))) E := by
  intro C A B hC hA hB
  let f : W → S × EmbeddedPart := fun ω => (n ω,erase (E ω))
  have hf : Measurable f := hn.prodMk (erase_measurable.comp hE)
  have hM : MeasurableSet {ω | marksOf (E ω) ∈ B} := (marksOf_measurable.comp hE) hB
  let g : W → ℝ≥0∞ := fun ω => ST2.threeAreaMarks (areaOf (E ω)) B
  have key : (μ.restrict {ω | marksOf (E ω) ∈ B}).map f = (μ.withDensity g).map f := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have hst := hf (hs.prod ht)
    rw [Measure.map_apply hf (hs.prod ht), Measure.map_apply hf (hs.prod ht), Measure.restrict_apply hst, withDensity_apply _ hst]
    refine Eq.trans (congrArg μ ?_) (h s t B hs ht hB)
    ext ω
    exact ⟨fun a => ⟨a.1.1,a.1.2,a.2⟩,fun a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩⟩
  have hD : MeasurableSet {v : S × EmbeddedPart | Ψ v ∈ C ∧ v.2 ∈ A} := (hΨ hC).inter (measurable_snd hA)
  have h1 := congrArg (fun ν => ν {v : S × EmbeddedPart | Ψ v ∈ C ∧ v.2 ∈ A}) key
  beta_reduce at h1
  rw [Measure.map_apply hf hD, Measure.map_apply hf hD, Measure.restrict_apply (hf hD), withDensity_apply _ (hf hD)] at h1
  refine Eq.trans (congrArg μ ?_) h1
  ext ω
  exact ⟨fun a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩,fun a => ⟨a.1.1,a.1.2,a.2⟩⟩

/-- **More may be given.** -/
theorem free_push {W S T : Type} [MeasurableSpace W] [MeasurableSpace S] [MeasurableSpace T] {μ : Measure W} [IsFiniteMeasure μ]
    {n : W → S} {E : W → EmbeddedPart} (hn : AEMeasurable n μ) (hE : AEMeasurable E μ) (h : FreeMarksGiven μ n E)
    {Ψ : S × EmbeddedPart → T} (hΨ : Measurable Ψ) : FreeMarksGiven μ (fun ω => Ψ (n ω,erase (E ω))) E := by
  have h1 := free_push_of hn.measurable_mk hE.measurable_mk (freeMarks_congr hn.ae_eq_mk hE.ae_eq_mk h) hΨ
  refine freeMarks_congr ?_ hE.ae_eq_mk.symm h1
  filter_upwards [hn.ae_eq_mk, hE.ae_eq_mk] with ω a b
  rw [a, b]

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem bare_prob (h : Bare x) : IsProbabilityMeasure x.primary.law := h.primary.2.2.1.1

theorem past_not_dirac (h : Bare x) (a : S12.PrimaryInput × (ℕ → UnmarkedSample)) :
    x.primary.law.map (neutralPast x) ≠ Measure.dirac a := by
  let F : S12.PrimaryInput × (ℕ → UnmarkedSample) → ℝ := fun v => P589.unmarkedSeed (v.2 0)
  have hF : Measurable F := P589.unmarkedSeed_measurable.comp ((measurable_pi_apply 0).comp measurable_snd)
  intro he
  have h1 := congrArg (fun μ => μ (F ⁻¹' {F a})) he
  rw [Measure.map_apply (P538.neutralPast_measurable x h.primary) (hF (measurableSet_singleton _)),
    Measure.dirac_apply' _ (hF (measurableSet_singleton _))] at h1
  obtain ⟨-,hm,hl⟩ := h.primary.2.1 0
  have h2 : x.primary.law ((neutralPast x) ⁻¹' (F ⁻¹' {F a})) = 0 := by
    have h3 := P589.pair_level_null (x.primary.scale 0) (F a)
    rw [← hl, Measure.map_apply hm (P589.palmSeed_measurable (measurableSet_singleton _))] at h3
    exact h3
  simp [h2] at h1

/-- E is measurable up to a null set. -/
theorem embedded_ae (h : Bare x) : AEMeasurable (embeddedPart x) x.primary.law := by
  have := bare_prob h
  obtain ⟨q,hq,he⟩ := h.neutral
  exact measurable_snd.comp_aemeasurable (P589.measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x)
    (P538.neutralPast_measurable x h.primary) (past_not_dirac h) (q.comap Prod.fst measurable_fst) he)

theorem maps_measurable (h : Bare x) : Measurable (mapsRead x) :=
  h.primary.2.2.1.2.1.prodMk (measurable_pi_iff.2 fun j => (h.primary.2.1 j).2.1)
end

end CriticalFK.P1703
#print axioms CriticalFK.P1703.free_push
#print axioms CriticalFK.P1703.embedded_ae
