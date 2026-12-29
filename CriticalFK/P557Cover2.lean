import CriticalFK.P557Assembly

/-! P557: the repaired advance from the four statements of `P557Kernels` and FieldInputMeasurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P571

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The bad profiles of the ring c. -/
def profBad (q : ℕ) (c : GridCode) : Set SurfaceProfiles :=
  {v | (movedProfiles ((ringAt c).center - (ringAt c).radius * 10) (ringAt c).radius protoBand v 0 q).2.1 ≤ 1/4}

theorem profBad_measurable (q : ℕ) (c : GridCode) : MeasurableSet (profBad q c) := by
  refine measurableSet_le ?_ measurable_const
  simp only [movedProfiles, movedTest, Prod.snd_iSup, Prod.fst_iSup]
  exact Measurable.iSup fun q' => Measurable.iSup fun _ =>
    ((measurable_pi_apply q').comp (measurable_pi_apply 0)).snd.fst

/-- What `AlignedRings` concludes, on the sample space of the maps. -/
def CodeCover (b : GridCode → Set Ω) (K : Set ℂ) (β a : ℝ) (M : ℕ) (ω : Ω) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ S : Finset GridCode, OverlapAtMost ringGeometry M (S.image ringAt) ∧
    ShellCoverage ringGeometry K β a N (Finset.Icc (N : ℤ) (2 * N))
      (fun t => ∃ c, ringAt c = t ∧ ω ∉ b c) (S.image ringAt)

theorem codeCover_measurable {b : GridCode → Set Ω} (hb : ∀ c, MeasurableSet (b c)) (K : Set ℂ) (β a : ℝ) (M : ℕ) :
    MeasurableSet {ω | CodeCover b K β a M ω} := by
  have h0 : ∀ (p : Prop) {A : Set Ω}, MeasurableSet A → MeasurableSet {ω | p ∧ ω ∈ A} := fun p A hA => by
    by_cases h : p <;> simp [h, hA]
  have h1 : ∀ (N : ℕ) (S : Finset GridCode), MeasurableSet {ω | OverlapAtMost ringGeometry M (S.image ringAt) ∧
      ShellCoverage ringGeometry K β a N (Finset.Icc (N : ℤ) (2 * N))
        (fun t => ∃ c, ringAt c = t ∧ ω ∉ b c) (S.image ringAt)} := by
    intro N S
    let W : Shell → Set Ω := fun t => {ω | (t.label ∈ Finset.Icc (N : ℤ) (2 * N) ∧ 0 < t.radius ∧
        t.radius ≤ Real.exp (-a * N)) ∧ ω ∈ ⋃ c, {ω | ringAt c = t ∧ ω ∈ (b c)ᶜ}}
    have hW : ∀ t, MeasurableSet (W t) := fun t => h0 _ (MeasurableSet.iUnion fun c => h0 _ (hb c).compl)
    have h2 := h0 (OverlapAtMost ringGeometry M (S.image ringAt) ∧ ∀ x ∈ K, β * N ≤
      (((S.image ringAt).filter (fun s => x ∈ shellHole ringGeometry s)).card : ℝ))
      (Finset.measurableSet_biInter (S.image ringAt) fun t _ => hW t)
    convert h2 using 1
    ext ω
    simp only [ShellCoverage, W, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_compl_iff]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨h3, h5⟩, fun t ht => ⟨⟨(h4 t ht).1, (h4 t ht).2.1, (h4 t ht).2.2.1⟩, (h4 t ht).2.2.2⟩⟩
    · rintro ⟨⟨h3, h5⟩, h4⟩
      exact ⟨h3, fun t ht => ⟨(h4 t ht).1.1, (h4 t ht).1.2.1, (h4 t ht).1.2.2, (h4 t ht).2⟩, h5⟩
  have h2 := MeasurableSet.iUnion fun N₀ : ℕ => MeasurableSet.iInter fun N : ℕ => MeasurableSet.iInter fun _ : N₀ ≤ N =>
    MeasurableSet.iUnion fun S : Finset GridCode => h1 N S
  convert h2 using 1
  ext ω
  simp only [CodeCover, eventually_atTop, mem_ofPred_eq, mem_iUnion, mem_iInter]

theorem RingTest.goodCover {c₀ c₁ c : RegionCode} {k₀ : ℕ} (h : RingTest c₀ c₁ c k₀) {x : RawSurfaceData Ω}
    {T : CostUnits} {K : Set ℂ} {β a : ℝ} {M : ℕ} {ω : Ω}
    (hc : CodeCover (profBad (portTest c₀ c₁ c)) K β a M (surfaceProfiles .sphere x T ω)) : GoodCover x T ω K β a M := by
  filter_upwards [hc] with N ⟨S, h1, h2, h3⟩
  refine ⟨S.image ringAt, h1, fun t ht => ?_, h3⟩
  obtain ⟨h4, h5, h6, d, rfl, h7⟩ := h2 t ht
  exact ⟨h4, h5, h6, h.good h5 h7⟩

end

/-- From conditional independence given the full input to a bound by functions of the local fields. -/
theorem bound_transfer {Z V Φ L E G : Type} [MeasurableSpace Z] [MeasurableSpace V] [MeasurableSpace Φ]
    [MeasurableSpace L] [MeasurableSpace E] {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure E}
    [IsProbabilityMeasure ν] {X : Z → V} (hX : AEMeasurable X P) {φ : V → Φ} (hφ : AEMeasurable φ (P.map X))
    {s : Finset G} {κ : Kernel V (s → E)} [IsMarkovKernel κ]
    (hp : ((P.map X) ⊗ₘ κ).map (fun v => (φ v.1, v.2)) = ((P.map X).map φ).prod (Measure.pi fun _ => ν))
    {k : G → V → ℝ≥0∞} (hk : ∀ c, Measurable (k c)) {S : G → L × E → ℝ≥0∞} (hS : ∀ c, Measurable (S c))
    {ψ : G → Φ → L} (hψ : ∀ c, Measurable (ψ c))
    (hle : ∀ c : s, ∀ᵐ v ∂(P.map X) ⊗ₘ κ, k c v.1 ≤ S c (ψ c (φ v.1), v.2 c)) {bad : G → Set Z}
    (hprod : ∀ A : Set V, MeasurableSet A → P {z | X z ∈ A ∧ ∀ c ∈ s, z ∈ bad c} = ∫⁻ v in A, ∏ c ∈ s, k c v ∂P.map X)
    {A : Set Φ} (hA : MeasurableSet A) :
    P {z | φ (X z) ∈ A ∧ ∀ c ∈ s, z ∈ bad c} ≤
      ∫⁻ z in (fun z => φ (X z)) ⁻¹' A, ∏ c ∈ s, ∫⁻ p, S c (ψ c (φ (X z)), p) ∂ν ∂P := by
  have hPX : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  let A' : Set V := hφ.mk φ ⁻¹' A
  have hA' : MeasurableSet A' := hφ.measurable_mk hA
  have hae : ∀ᵐ v ∂P.map X, φ v = hφ.mk φ v := hφ.ae_eq_mk
  have hae' : ∀ᵐ z ∂P, φ (X z) = hφ.mk φ (X z) := ae_of_ae_map hX hae
  have hR : Measurable fun f : Φ => A.indicator 1 f * ∏ c : s, ∫⁻ p, S c (ψ c f, p) ∂ν :=
    (measurable_one.indicator hA).mul (Finset.measurable_fun_prod _ fun c _ =>
      ((hS c).comp (((hψ c).comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right')
  have h1 : P {z | φ (X z) ∈ A ∧ ∀ c ∈ s, z ∈ bad c} ≤ P {z | X z ∈ A' ∧ ∀ c ∈ s, z ∈ bad c} := by
    refine measure_mono_ae ?_
    filter_upwards [hae'] with z h1 h2
    exact ⟨show hφ.mk φ (X z) ∈ A from h1 ▸ h2.1, h2.2⟩
  have h2 : ∫⁻ v in A', ∏ c ∈ s, k c v ∂P.map X = ∫⁻ v, A.indicator 1 (φ v) * ∏ c : s, k c v ∂P.map X := by
    rw [← lintegral_indicator hA']
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with v hv
    rw [Finset.prod_coe_sort s fun c => k c v]
    by_cases h1 : φ v ∈ A
    · rw [indicator_of_mem (show v ∈ A' from show hφ.mk φ v ∈ A from hv ▸ h1), indicator_of_mem h1]; simp
    · rw [indicator_of_notMem (show v ∉ A' from fun h2 => h1 (show φ v ∈ A from hv ▸ h2)), indicator_of_notMem h1]
      simp
  have h3 := pools_bound (k := fun (c : s) v => k c v) (S := fun c : s => S c) (ψ := fun c : s => ψ c) hφ hp
    (fun c => hk c) (fun c => hS c) (fun c => hψ c) hle hA
  have hnull : NullMeasurableSet ((fun z => φ (X z)) ⁻¹' A) P :=
    (AEMeasurable.comp_aemeasurable (g := φ) hφ hX).nullMeasurable hA
  refine (h1.trans (hprod A' hA').le).trans ((h2.le.trans h3).trans (le_of_eq ?_))
  rw [← lintegral_indicator₀ hnull]
  refine (lintegral_map' (hR.comp_aemeasurable hφ) hX).trans ?_
  refine lintegral_congr fun z => ?_
  change A.indicator 1 (φ (X z)) * ∏ c : s, ∫⁻ p, S c (ψ c (φ (X z)), p) ∂ν = _
  rw [Finset.prod_coe_sort s fun c => ∫⁻ p, S c (ψ c (φ (X z)), p) ∂ν]
  by_cases h1 : φ (X z) ∈ A
  · rw [indicator_of_mem h1, indicator_of_mem (show z ∈ (fun z => φ (X z)) ⁻¹' A from h1)]; simp
  · rw [indicator_of_notMem h1, indicator_of_notMem (show z ∉ (fun z => φ (X z)) ⁻¹' A from h1)]; simp

end CriticalFK.P557
