import CriticalFK.P534Transport

/-! Pullback of the primary experiment. The stopped-source law tests the
birth sigma algebra, which need not have been proved smaller than the ambient
one. Consequently its transport below explicitly preserves outer measures
of all inverse images. Product projections have this stronger property. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem ae_pullback (μ : Measure Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hν : ν.map f = μ) {p : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ ω ∂ν, p (f ω) :=
  ae_of_ae_map hf.aemeasurable (hν.symm ▸ h)

def pullPrimary (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω) :
    PrimaryData Ω' where
  law := ν
  scale := x.scale
  finite j := x.finite j ∘ f
  limit := x.limit ∘ f
  placement ω j := x.placement (f ω) j

theorem finiteRead_pullback (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (j : ℕ) : primaryFiniteRead (pullPrimary x ν f) j = primaryFiniteRead x j ∘ f := by
  funext ω q
  cases h : finiteCaller (x.finite j (f ω))
      ((Encodable.decode (α := S12.Address) q.unpair.1).getD []) <;>
    simp only [primaryFiniteRead, pullPrimary, Function.comp_apply, h]

theorem finiteCell_pullback (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (ω : Ω') (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (pullPrimary x ν f) ω j a = finitePrimaryCell x (f ω) j a := by
  cases h : finiteCaller (x.finite j (f ω)) a <;>
    simp only [finitePrimaryCell, pullPrimary, Function.comp_apply, h]
  rfl

theorem primaryPast_pullback (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (a : S12.Address) :
    primaryPast (pullPrimary x ν f) a = (primaryPast x a).comap f := by
  rw [primaryPast, primaryPast, MeasurableSpace.comap_comp]
  rfl

theorem primary_coding_pullback (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hsurj : Function.Surjective f) (hν : ν.map f = x.law)
    (hout : ∀ A : Set Ω, ν (f ⁻¹' A) = x.law A)
    (h : S12.D7_1 (primaryExperiment x)) :
    S12.D7_1 (primaryExperiment (pullPrimary x ν f)) := by
  have : IsProbabilityMeasure (ν.map f) := hν.symm ▸ h.1
  have hprob : IsProbabilityMeasure ν :=
    ⟨by simpa only [Measure.map_apply hf MeasurableSet.univ, preimage_univ] using
      (measure_univ (μ := ν.map f))⟩
  refine ⟨hprob, h.2.1.comp hf, ?_, ?_, ?_, ?_⟩
  · exact ae_pullback x.law ν f hf hν h.2.2.1
  · intro priority hpriority
    exact ⟨h.2.1.comp hf, rfl⟩
  · exact ae_pullback x.law ν f hf hν h.2.2.2.2.1
  · intro a A hA hactive B hB
    change MeasurableSet[primaryPast (pullPrimary x ν f) a] A at hA
    rw [primaryPast_pullback] at hA
    obtain ⟨A, hA, rfl⟩ := hA
    change ν (f ⁻¹' (A ∩ {ω | ∃ u ∈ B, (x.limit ω).source a = some u})) =
      ν (f ⁻¹' A) * volume (B ∩ Ioo 0 1)
    rw [hout, hout]
    apply h.2.2.2.2.2 a A hA
    · intro ω hω
      obtain ⟨ω', rfl⟩ := hsurj ω
      exact hactive ω' hω
    · exact hB

theorem primary_encoding_pullback (x : PrimaryData Ω) (ν : Measure Ω')
    (f : Ω' → Ω) (hf : Measurable f) (hν : ν.map f = x.law)
    (h : S12.L7_2_encoding_repaired (primaryExperiment x)) :
    S12.L7_2_encoding_repaired (primaryExperiment (pullPrimary x ν f)) := by
  refine ⟨ae_pullback x.law ν f hf hν h.1, ?_⟩
  obtain ⟨read, hm, hr⟩ := h.2
  exact ⟨read, hm, ae_pullback x.law ν f hf hν hr⟩

theorem restrict_map_pullback {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure Ω') (f : Ω' → Ω) (hf : Measurable f)
    (hν : ν.map f = μ) (A : Set Ω) (hA : MeasurableSet A)
    (g : Ω → E) (hg : Measurable g) :
    (ν.restrict (f ⁻¹' A)).map (g ∘ f) = (μ.restrict A).map g := by
  rw [← Measure.map_map hg hf, ← Measure.restrict_map hf hA, hν]

theorem primary_joint_pullback (x : PrimaryData Ω) (ν : Measure Ω')
    (f : Ω' → Ω) (hf : Measurable f) (hν : ν.map f = x.law)
    (h : S12.L7_2_joint_repaired (primaryExperiment x)) :
    S12.L7_2_joint_repaired (primaryExperiment (pullPrimary x ν f)) := by
  rcases h with ⟨⟨hfinite, htree, harea, hlimarea, hjoint⟩, hread, hlimread, hs, hc⟩
  have hread' : ∀ j, Measurable
      ((primaryExperiment (pullPrimary x ν f)).finiteRead j) := by
    intro j
    simpa only [primaryExperiment, finiteRead_pullback]
      using (hread j).comp hf
  refine ⟨⟨fun j => (hfinite j).comp hf, htree.comp hf,
    fun j => (harea j).comp hf, hlimarea.comp hf, ?_⟩,
    hread', hlimread.comp hf, fun k => hf (hs k), hc⟩
  intro k
  let g j ω :=
    (S12.primaryCylinder (cylinderAddress k) (cylinderHorizon k)
      ((primaryExperiment x).finiteTree j ω),
      (fun i : Fin (k + 1) => S12.scaledTriangleArea (primaryExperiment x) j ω
        (cylinderAddress k i)),
      (fun i : Fin (k + 1) => (primaryExperiment x).finiteRead j ω i))
  let l ω :=
    (S12.primaryCylinder (cylinderAddress k) (cylinderHorizon k) ((x.limit ω).tree),
      (fun i : Fin (k + 1) => (x.limit ω).area (cylinderAddress k i)),
      (fun i : Fin (k + 1) => (x.limit ω).read i))
  have hg j : Measurable (g j) :=
    ((hc k).comp (hfinite j)).prodMk
      ((Measurable.of_eval fun i => (measurable_pi_apply _).comp (harea j)).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply _).comp (hread j)))
  have hl : Measurable l :=
    ((hc k).comp htree).prodMk
      ((Measurable.of_eval fun i => (measurable_pi_apply _).comp hlimarea).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply _).comp hlimread))
  have eg j := restrict_map_pullback x.law ν f hf hν
    (primarySurvival x k) (hs k) (g j) (hg j)
  have el := restrict_map_pullback x.law ν f hf hν
    (primarySurvival x k) (hs k) l hl
  have htarget : S12.WeakLimit
    (fun j => (ν.restrict (f ⁻¹' primarySurvival x k)).map (g j ∘ f))
    ((ν.restrict (f ⁻¹' primarySurvival x k)).map (l ∘ f)) := by
    simp_rw [eg, el]
    exact hjoint k
  simp only [primaryExperiment, finiteRead_pullback]
  convert htarget using 1 <;> rfl

theorem primary_pullback (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hsurj : Function.Surjective f) (hν : ν.map f = x.law)
    (hout : ∀ A : Set Ω, ν (f ⁻¹' A) = x.law A)
    (h : IsPrimaryExtraction x) : IsPrimaryExtraction (pullPrimary x ν f) := by
  have hcell : PrimaryCellComparison (pullPrimary x ν f) := by
    unfold PrimaryCellComparison
    simp only [finiteCell_pullback]
    exact ae_pullback x.law ν f hf hν h.2.2.2.2.2.2.1
  refine ⟨h.1, ?_, primary_coding_pullback x ν f hf hsurj hν hout h.2.2.1,
    primary_encoding_pullback x ν f hf hν h.2.2.2.1,
    ae_pullback x.law ν f hf hν h.2.2.2.2.1,
    primary_joint_pullback x ν f hf hν h.2.2.2.2.2.1,
    hcell,
    ae_pullback x.law ν f hf hν h.2.2.2.2.2.2.2.1,
    ae_pullback x.law ν f hf hν h.2.2.2.2.2.2.2.2.1,
    ae_pullback x.law ν f hf hν h.2.2.2.2.2.2.2.2.2.1,
    ae_pullback x.law ν f hf hν h.2.2.2.2.2.2.2.2.2.2.1,
    fun k => ae_pullback x.law ν f hf hν (h.2.2.2.2.2.2.2.2.2.2.2 k)⟩
  intro j
  refine ⟨(h.2.1 j).1, (h.2.1 j).2.1.comp hf, ?_⟩
  change ν.map (x.finite j ∘ f) = _
  rw [← Measure.map_map (h.2.1 j).2.1 hf, hν, (h.2.1 j).2.2]
  rfl

theorem mosaic_pullback (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hν : ν.map f = x.law) (h : HasMosaicLimits x) :
    HasMosaicLimits (pullPrimary x ν f) :=
  fun k => ae_of_ae_map hf.aemeasurable (hν.symm ▸ h k)

end CriticalFK.P534
