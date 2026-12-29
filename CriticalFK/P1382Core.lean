import CriticalFK.P1382Codes

/-! P1382: the coupling of whole stages on a space of uniform variables. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1382

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The coupling on the space of uniform variables.** `g` is the intrinsic part, `x` the bits of all the rest,
`a` the whole finite stage. The bits of the rest settle; and given all intrinsic parts the bits `x j` keep their
conditional law given `g j` alone. -/
theorem couple_stages (P : Measure Ω) [IsProbabilityMeasure P] {G A : Type} [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableSpace A] [StandardBorelSpace A] {g : ℕ → Ω → G}
    (hg : ∀ j, Measurable (g j)) {x : ℕ → Ω → Bits} (hx : ∀ j, Measurable (x j)) {a : ℕ → Ω → A}
    (ha : ∀ j, Measurable (a j)) {c : G → Bits} (hc : Measurable c) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ (S : Type) (_ : MeasurableSpace S) (N : Measure S)
      (g' : ℕ → S → G) (x' : ℕ → S → Bits) (a' : ℕ → S → A), IsProbabilityMeasure N ∧
      (∀ j, Measurable (g' j) ∧ Measurable (x' j) ∧ Measurable (a' j)) ∧
      (∀ j, N.map (fun s => ((g' j s, x' j s), a' j s)) =
        P.map (fun ω => ((g (r j) ω, x (r j) ω), a (r j) ω))) ∧
      (∀ᵐ s ∂N, Settles (fun j => c (g' j s)) ∧ Settles fun j => x' j s) ∧
      ∀ D : Set (ℕ → G), MeasurableSet D → ∀ j, ∀ F : Set Bits, MeasurableSet F →
        N {s | (fun i => g' i s) ∈ D ∧ x' j s ∈ F} =
          ∫⁻ s in {s | (fun i => g' i s) ∈ D}, condDistrib (x (r j)) (g (r j)) P (g' j s) F ∂N := by
  let κ : ℕ → Kernel G Bits := fun j => condDistrib (x j) (g j) P
  let C : ℕ → G → Bits := fun j u => mix (c u) (tst (mass (κ j u)))
  have hC : ∀ j, Measurable (C j) := fun j =>
    Measurable.mix hc (measurable_tst.comp (measurable_mass_kernel _))
  obtain ⟨r, hr, g₀, hg₀, hlaw, hset⟩ := couple_codes P hg hC
  have : Nonempty A := (nonempty_of_isProbabilityMeasure P).map (a 0)
  choose f hf hfl using fun j => Kernel.exists_measurable_map_eq_unitInterval
    (condDistrib (a j) (fun ω => (g j ω, x j ω)) P)
  let R : ℕ → G → I → Bits := fun j u v => rep (mass (κ (r j) u)) v
  have hR : ∀ j, Measurable (Function.uncurry (R j)) := fun j =>
    measurable_rep.comp (((measurable_mass_kernel _).comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))
  let x₀ : ℕ → Noise × I → Bits := fun j z => R j (g₀ j z.1) z.2
  have hx₀ : ∀ j, Measurable (x₀ j) := fun j =>
    (hR j).comp (((hg₀ j).comp measurable_fst).prodMk measurable_snd)
  have hgx : ∀ j, Measurable fun z : Noise × I => (g₀ j z.1, x₀ j z) := fun j =>
    ((hg₀ j).comp measurable_fst).prodMk (hx₀ j)
  have law₀ : ∀ j, (noiseLaw.prod (volume : Measure I)).map (fun z => (g₀ j z.1, x₀ j z)) =
      P.map (fun ω => (g (r j) ω, x (r j) ω)) := fun j =>
    law_lift (compProd_map_condDistrib (hg (r j)).aemeasurable (hx (r j)).aemeasurable).symm (hR j)
      (fun u => lawOf_mass _) (hg₀ j) (hlaw j)
  let N : Measure ((Noise × I) × (ℕ → I)) := (noiseLaw.prod (volume : Measure I)).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
  let a' : ℕ → (Noise × I) × (ℕ → I) → A := fun j s => f (r j) (g₀ j s.1.1, x₀ j s.1) (s.2 j)
  have ha' : ∀ j, Measurable (a' j) := fun j =>
    (hf (r j)).comp (((hgx j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  refine ⟨r, hr, (Noise × I) × (ℕ → I), inferInstance, N, fun j s => g₀ j s.1.1, fun j s => x₀ j s.1,
    a', inferInstance, fun j => ⟨(hg₀ j).comp (measurable_fst.comp measurable_fst),
      (hx₀ j).comp measurable_fst, ha' j⟩, fun j => ?_, ?_, ?_⟩
  · rw [← law_lift (compProd_map_condDistrib ((hg (r j)).prodMk (hx (r j))).aemeasurable
      (ha (r j)).aemeasurable).symm (hf (r j)) (hfl (r j)) (hgx j) (law₀ j),
      ← map_eval (noiseLaw.prod (volume : Measure I)) j, Measure.map_map]
    · rfl
    · exact ((hgx j).comp measurable_fst).prodMk
        ((hf (r j)).comp (((hgx j).comp measurable_fst).prodMk measurable_snd))
    · exact measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  · have h1 : ∀ᵐ z ∂noiseLaw.prod (volume : Measure I),
        Settles (fun j => c (g₀ j z.1)) ∧ Settles fun j => x₀ j z := by
      have hae : ∀ᵐ z ∂noiseLaw, ∀ᵐ u : I, Settles (fun j => c (g₀ j z)) ∧
          Settles fun j => x₀ j (z, u) := by
        filter_upwards [hset] with z hz
        have e1 : Settles fun j => c (g₀ j z) := by simpa only [C, evn_mix] using hz.evn
        have e2 : Settles fun j => tst (mass (κ (r j) (g₀ j z))) := by
          simpa only [C, odd_mix] using hz.odd
        obtain ⟨m', hm'⟩ := Settles.masses (fun j => masses_mass (κ (r j) (g₀ j z))) e2
        filter_upwards [ae_ne_low m'] with u hu
        exact ⟨e1, fun n => ⟨rep m' u n, rep_eventually hm' hu n⟩⟩
      have hm : MeasurableSet {z : Noise × I | Settles (fun j => c (g₀ j z.1)) ∧
          Settles fun j => x₀ j z} := by
        have aux : ∀ {y : ℕ → Noise × I → Bits}, (∀ j, Measurable (y j)) →
            MeasurableSet {z | Settles fun j => y j z} := by
          intro y hy
          simp only [Settles, eventually_atTop, ofPred_forall, ofPred_exists]
          exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun b =>
            MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
              ((measurable_pi_apply n).comp (hy j)) (measurableSet_singleton b)
        exact (aux fun j => hc.comp ((hg₀ j).comp measurable_fst)).inter (aux hx₀)
      exact (Measure.ae_prod_iff_ae_ae hm).2 hae
    exact Measure.quasiMeasurePreserving_fst.ae h1
  · intro D hD j F hF
    have hD' : MeasurableSet {z : Noise | (fun i => g₀ i z) ∈ D} :=
      (measurable_pi_iff.2 fun i => hg₀ i) hD
    have hm : MeasurableSet {z : Noise × I | (fun i => g₀ i z.1) ∈ D ∧ x₀ j z ∈ F} :=
      (measurable_fst hD').inter (hx₀ j hF)
    have hk : Measurable fun z : Noise => κ (r j) (g₀ j z) F :=
      ((κ (r j)).measurable_coe hF).comp (hg₀ j)
    have e1 : N {s | (fun i => g₀ i s.1.1) ∈ D ∧ x₀ j s.1 ∈ F} =
        (noiseLaw.prod (volume : Measure I)) {z | (fun i => g₀ i z.1) ∈ D ∧ x₀ j z ∈ F} := by
      have := Measure.map_fst_prod (μ := noiseLaw.prod (volume : Measure I))
        (ν := Measure.infinitePi fun _ : ℕ => (volume : Measure I))
      rw [measure_univ, one_smul] at this
      conv_rhs => rw [← this]
      rw [Measure.map_apply measurable_fst hm]
      rfl
    have e2 : N.map (fun s => s.1.1) = noiseLaw := by
      have h3 : N.map Prod.fst = noiseLaw.prod (volume : Measure I) := by
        have := Measure.map_fst_prod (μ := noiseLaw.prod (volume : Measure I))
          (ν := Measure.infinitePi fun _ : ℕ => (volume : Measure I))
        rwa [measure_univ, one_smul] at this
      have h4 : (noiseLaw.prod (volume : Measure I)).map Prod.fst = noiseLaw := by
        have := Measure.map_fst_prod (μ := noiseLaw) (ν := (volume : Measure I))
        rwa [measure_univ, one_smul] at this
      rw [← h4, ← h3, Measure.map_map measurable_fst measurable_fst]
      rfl
    have e3 : ∫⁻ s in {s : (Noise × I) × (ℕ → I) | (fun i => g₀ i s.1.1) ∈ D},
        κ (r j) (g₀ j s.1.1) F ∂N = ∫⁻ z in {z | (fun i => g₀ i z) ∈ D}, κ (r j) (g₀ j z) F ∂noiseLaw := by
      have k : Measurable fun s : (Noise × I) × (ℕ → I) => s.1.1 := measurable_fst.fst
      conv_rhs => rw [← e2]
      rw [setLIntegral_map hD' hk k]
      rfl
    refine e1.trans (Eq.trans ?_ e3.symm)
    rw [Measure.prod_apply hm, ← lintegral_indicator hD']
    refine lintegral_congr fun z => ?_
    by_cases hz : (fun i => g₀ i z) ∈ D
    · have h5 : Prod.mk z ⁻¹' {z : Noise × I | (fun i => g₀ i z.1) ∈ D ∧ x₀ j z ∈ F} =
          (fun u : I => rep (mass (κ (r j) (g₀ j z))) u) ⁻¹' F := by
        ext u; simp [hz, x₀, R]
      rw [indicator_of_mem (by exact hz), h5, ← Measure.map_apply (measurable_rep_right _) hF]
      exact congrArg (fun μ : Measure Bits => μ F) (lawOf_mass _)
    · have h5 : Prod.mk z ⁻¹' {z : Noise × I | (fun i => g₀ i z.1) ∈ D ∧ x₀ j z ∈ F} = ∅ := by
        ext u; simp [hz]
      rw [indicator_of_notMem (by exact hz), h5, measure_empty]

end CriticalFK.P1382
