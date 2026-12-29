import CriticalFK.P1602Moved

/-! P1602: general facts on atom laws and pools, and the coordinate of the first cost label. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1602
open I01 P557 P599

/-- The vector of a sample from an atom law is one of the listed values. -/
theorem atomLaw_mem {V L Y : Type} [MeasurableSpace V] [MeasurableSpace L] [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure V} {l : V → L} {y : V → Y} {C : S14.AtomCatalogue L Y} (h : IsAtomLaw μ l y C) :
    MeasurableSet {p : L × Y | ∃ k < C.count p.1, p.2 = C.value p.1 k} ∧
      ∀ᵐ v ∂μ, ∃ k < C.count (l v), y v = C.value (l v) k := by
  have hm : MeasurableSet {p : L × Y | ∃ k < C.count p.1, p.2 = C.value p.1 k} := by
    have : {p : L × Y | ∃ k < C.count p.1, p.2 = C.value p.1 k} =
        ⋃ k, {p | k < C.count p.1} ∩ {p | p.2 = C.value p.1 k} := by ext; simp
    rw [this]
    exact .iUnion fun k => (measurableSet_lt measurable_const (h.1.1.comp measurable_fst)).inter
      (measurableSet_eq_fun measurable_snd ((h.1.2.1 k).comp measurable_fst))
  refine ⟨hm, ae_iff.2 ?_⟩
  have h1 := h.2.2 _ hm.compl
  refine h1.trans ?_
  rw [← lintegral_zero (μ := μ)]
  refine lintegral_congr fun v => ?_
  rw [S14.AtomCatalogue.law, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hs : MeasurableSet {z : Y | (l v,z) ∈ {p : L × Y | ∃ k < C.count p.1, p.2 = C.value p.1 k}ᶜ} :=
    measurable_prodMk_left hm.compl
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, indicator_of_notMem, smul_zero]
  exact fun hn => hn ⟨j, Finset.mem_range.1 hj, rfl⟩

/-- An atom law may be scaled. -/
theorem atomLaw_smul {V L Y : Type} [MeasurableSpace V] [MeasurableSpace L] [MeasurableSpace Y] {μ : Measure V}
    {l : V → L} {y : V → Y} {C : S14.AtomCatalogue L Y} (h : IsAtomLaw μ l y C) (a : ℝ≥0∞) : IsAtomLaw (a • μ) l y C :=
  ⟨h.1, Measure.ae_smul_measure h.2.1 a, fun A hA => by
    rw [Measure.smul_apply, h.2.2 A hA, lintegral_smul_measure]⟩

/-- The empty list serves the law zero. -/
theorem atomLaw_zero {V L Y : Type} [MeasurableSpace V] [MeasurableSpace L] [MeasurableSpace Y] [Nonempty Y]
    {l : V → L} {y : V → Y} : ∃ C : S14.AtomCatalogue L Y, IsAtomLaw (0 : Measure V) l y C ∧ ∀ a, C.count a = 0 :=
  ⟨⟨fun _ => 0,fun _ _ => Classical.arbitrary Y,fun _ _ => 0⟩,
    ⟨⟨measurable_const,fun _ => measurable_const,fun _ => measurable_const⟩, by simp, fun A _ => by simp⟩, fun _ => rfl⟩

/-- The list may be emptied where the law does not look: then its support is carried by the law. -/
theorem atomLaw_support {V L Y : Type} [MeasurableSpace V] [MeasurableSpace L] [MeasurableSpace Y] [Nonempty Y]
    {ρ ν : Measure V} [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (hρ : ρ ≪ ν) {l : V → L} (hl : Measurable l) {y : V → Y}
    {C : S14.AtomCatalogue L Y} (h : IsAtomLaw ρ l y C) :
    ∃ C' : S14.AtomCatalogue L Y, IsAtomLaw ρ l y C' ∧ (ν.map l).restrict {a | 0 < C'.count a} ≪ ρ.map l := by
  let f := (ρ.map l).rnDeriv (ν.map l)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hd : (ν.map l).withDensity f = ρ.map l := Measure.withDensity_rnDeriv_eq _ _ (hρ.map hl)
  let S : Set L := {a | f a ≠ 0}
  have hS : MeasurableSet S := (hf (measurableSet_singleton 0)).compl
  have hSae : ∀ᵐ v ∂ρ, l v ∈ S := by
    refine ae_of_ae_map hl.aemeasurable (p := fun a => a ∈ S) ?_
    rw [← hd, ae_withDensity_iff hf]
    exact ae_of_all _ fun a ha => ha
  refine ⟨⟨fun a => if a ∈ S then C.count a else 0,C.value,C.weight⟩, ⟨⟨h.1.1.ite hS measurable_const,h.1.2⟩, ?_, ?_⟩, ?_⟩
  · filter_upwards [h.2.1, hSae] with v h1 h2
    simpa [S14.AtomCatalogue.ValidAt, h2] using h1
  · intro A hA
    rw [h.2.2 A hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hSae] with v h2
    simp [S14.AtomCatalogue.law, h2]
  · refine (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (fun a ha => ?_) le_rfl)).trans (?_ :
      (ν.map l).restrict S ≪ ρ.map l)
    · by_contra hn
      have hn' : a ∉ S := hn
      simp [hn'] at ha
    · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      rw [Measure.restrict_apply hA, inter_comm]
      rw [← hd] at h0
      exact (withDensity_apply_eq_zero hf).1 h0

/-- An almost sure statement under a restricted input law. -/
theorem ae_restrict_pool {V P : Type} [MeasurableSpace V] [MeasurableSpace P] {μ : Measure V} [IsProbabilityMeasure μ]
    {k : Kernel V P} [IsMarkovKernel k] {R : Set V} (hR : MeasurableSet R) {G : Set (V × P)} (hG : MeasurableSet G) :
    (∀ᵐ t ∂μ.restrict R ⊗ₘ k, t ∈ G) ↔ ∀ᵐ t ∂μ ⊗ₘ k, t.1 ∈ R → t ∈ G := by
  have hG' : MeasurableSet {t : V × P | t.1 ∈ R → t ∈ G} := (measurable_fst hR).imp hG
  refine (Measure.ae_compProd_iff (p := fun t => t ∈ G) hG).trans (Iff.trans ?_
    (Measure.ae_compProd_iff (p := fun t => t.1 ∈ R → t ∈ G) hG').symm)
  rw [ae_restrict_iff' hR]
  refine eventually_congr (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ R <;> simp [hv]

theorem seeds_unit : seedsLaw.map (fun p (_ : Unit) => p) = Measure.pi fun _ : Unit => seedsLaw :=
  (measurePreserving_funUnique seedsLaw Unit).symm.map_eq

variable {Ω : Type} [MeasurableSpace Ω]

/-- The conditional law of the first cost label is read from the conditional law of all. -/
theorem read_zero (hF : FieldInputMeasurable) {x : RawSurfaceData Ω} (hx : IsSurface .free x) {T : CostUnits}
    (hl : HasSurfaceLimits x T) [IsFiniteMeasure (surfaceLaw .marks x)] {G : SurfaceProfiles → SurfaceProfiles}
    (hG : Measurable G) :
    ∀ᵐ v ∂fieldInputLaw .marks x, condDistrib (fun s : Ω × S10.WallSample => G (surfaceProfiles .marks x T s.1) 0)
      (fieldInput x) (surfaceLaw .marks x) v =
        (condDistrib (fun s : Ω × S10.WallSample => G (surfaceProfiles .marks x T s.1)) (fieldInput x)
          (surfaceLaw .marks x) v).map fun w => w 0 := by
  have m0 : Measurable fun w : SurfaceProfiles => w 0 := measurable_pi_apply 0
  have h1 := condDistrib_comp (μ := surfaceLaw .marks x) (X := fieldInput x)
    (Y := fun s : Ω × S10.WallSample => G (surfaceProfiles .marks x T s.1)) (hF .free Ω x hx .marks marks_ok).2.2.1
    ((hG.comp (hl .marks).2.1).comp measurable_fst).aemeasurable m0
  filter_upwards [h1] with v h3
  rw [← Kernel.map_apply _ m0, ← h3]; rfl

end CriticalFK.P1602
