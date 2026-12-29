import CriticalFK.P570Basic

/-! U9.5b, pp.168--169, on the actual maps. Domination: the density of the law against the reference measure falls
at most by the factor 2 on a hit, so Λ = 2 * likelihood works for all tolerances. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- A kernel that is dominated for the reference measure is dominated for a law whose density drops at most by 2. -/
theorem bind_le_of_density {X : Type*} [MeasurableSpace X] {μ ρ : Measure X} [SigmaFinite ρ] [SigmaFinite μ]
    (hμ : μ ≪ ρ) (T : Kernel X X) {S H : Set X} (hH : MeasurableSet H) (hHS : H ⊆ S) {l : ℝ≥0∞}
    (hl : (ρ.restrict S).bind T ≤ l • ρ)
    (hd : ∀ᵐ ω ∂μ.restrict H, ∀ᵐ ω' ∂T ω, μ.rnDeriv ρ ω ≤ 2 * μ.rnDeriv ρ ω') :
    (μ.restrict H).bind T ≤ (2 * l) • μ := by
  set φ := μ.rnDeriv ρ with hφ
  have hφm : Measurable φ := Measure.measurable_rnDeriv _ _
  have hμe : ρ.withDensity φ = μ := Measure.withDensity_rnDeriv_eq μ ρ hμ
  refine Measure.le_iff.2 fun B hB => ?_
  have hTB : Measurable fun ω => T ω B := T.measurable_coe hB
  rw [Measure.bind_apply hB T.measurable.aemeasurable, Measure.smul_apply, smul_eq_mul]
  have hd' : ∀ᵐ ω ∂ρ.restrict H, φ ω ≠ 0 → ∀ᵐ ω' ∂T ω, φ ω ≤ 2 * φ ω' := by
    have h := (ae_restrict_iff' hH).1 hd
    rw [← hμe, ae_withDensity_iff hφm] at h
    exact (ae_restrict_iff' hH).2 (h.mono fun ω hω hm hn => hω hn hm)
  calc ∫⁻ ω in H, T ω B ∂μ = ∫⁻ ω in H, φ ω * T ω B ∂ρ := by
        conv_lhs => rw [← hμe]
        rw [restrict_withDensity hH, lintegral_withDensity_eq_lintegral_mul _ hφm hTB]
        rfl
    _ ≤ ∫⁻ ω in H, ∫⁻ ω' in B, 2 * φ ω' ∂T ω ∂ρ := by
        refine lintegral_mono_ae (hd'.mono fun ω hω => ?_)
        by_cases h0 : φ ω = 0
        · simp [h0]
        rw [← setLIntegral_const]
        exact lintegral_mono_ae (ae_restrict_of_ae (hω h0))
    _ ≤ ∫⁻ ω in S, ∫⁻ ω' in B, 2 * φ ω' ∂T ω ∂ρ := lintegral_mono_set hHS
    _ = ∫⁻ ω' in B, 2 * φ ω' ∂(ρ.restrict S).bind T := by
        rw [← lintegral_indicator hB, Measure.lintegral_bind T.measurable.aemeasurable
          ((hφm.const_mul 2).indicator hB).aemeasurable]
        exact lintegral_congr fun ω => (lintegral_indicator hB _).symm
    _ ≤ ∫⁻ ω' in B, 2 * φ ω' ∂(l • ρ) := lintegral_mono' (Measure.restrict_mono_measure hl _) le_rfl
    _ = 2 * l * μ B := by
        rw [Measure.restrict_smul, lintegral_smul_measure, lintegral_const_mul _ hφm,
          ← withDensity_apply _ hB, hμe, smul_eq_mul]
        ring

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)}
  {D : ST2.DGMetric} {η₀ : ℝ}

/-- Everything true under the law is true for almost every output of a dominated transport. -/
theorem ae_of_bind_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {T : Kernel X X} {l : ℝ≥0∞}
    (hle : ν.bind T ≤ l • μ) {p : X → Prop} (h : ∀ᵐ ω ∂μ, p ω) : ∀ᵐ ω ∂ν, ∀ᵐ ω' ∂T ω, p ω' := by
  have h1 : ν.bind T ≪ μ := (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
  obtain ⟨s, hs, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h2 := h1 h0
  rw [Measure.bind_apply hm T.measurable.aemeasurable, lintegral_eq_zero_iff (T.measurable_coe hm)] at h2
  exact h2.mono fun ω hω => measure_mono_null hs hω

theorem transport_entry (k : Known x ξ D η₀) (N e : ℕ) (he : e ∈ (visitFamily x ξ D η₀).entries N) :
    S18.RetainedTransport (visitFamily x ξ D η₀).inputLaw (visitFamily x ξ D η₀).outputLaw
      ((visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e)
      (visitRetained x ξ η₀ N e) (visitRetained x ξ η₀ N e) (visitTransport x ξ D e)
      (2 * (modification x ξ D).1.likelihood) ((visitFamily x ξ D η₀).eligible N e) := by
  have := k.prob
  obtain ⟨hpos, ⟨hsf, hac, hca⟩, hrec, hsys, hdia, heff, -⟩ := k.valid
  obtain ⟨hSm, hT⟩ := hsys (entryOf e).1
  obtain ⟨hTm, hTd, hTa⟩ := hT (Fin.ofNat _ (entryOf e).2)
  have herr := k.errors.2.2.2.2.1 N e he
  have hGm := (k.errors.1 N).2
  have hHm : MeasurableSet ((visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e) :=
    (measurableCore_measurable _ _).inter ((measurableCore_measurable _ _).inter hGm)
  have hHhit : (visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e ⊆
      visitHit x ξ D η₀ (entryOf e).1 (entryOf e).2 := fun ω hω => measurableCore_subset _ _ hω.2.1
  have hHE : (visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e ⊆ visitEvent x ξ D η₀ :=
    fun ω hω => measurableCore_subset _ _ hω.1
  have hHS : (visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e ⊆
      (modification x ξ D).1.success x (entryOf e).1 := fun ω hω => (hHhit hω).1.1.1
  have hle : ((visitFamily x ξ D η₀).inputLaw.restrict
      ((visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e)).bind (visitTransport x ξ D e) ≤
      (2 * ((modification x ξ D).1.likelihood : ℝ≥0∞)) • (visitFamily x ξ D η₀).outputLaw :=
    bind_le_of_density hac _ hHm hHS hTd (herr.mono fun ω h => h.2.mono fun ω' h' => h'.2.2.2.2.2)
  refine ⟨hTm, hle, ?_⟩
  by_cases hdet : (∀ z : prototypeChart.1, z.1 ∈ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1) →
      z ∈ (visitWitness x ξ D η₀).U) ∧
      (visitWitness x ξ D η₀).p₀.1 ∉ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1) ∧
      (visitWitness x ξ D η₀).p₁.1 ∉ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1)
  swap
  · exact herr.mono fun ω h => (hdet h.1).elim
  obtain ⟨hUo, hWo, -, hUW, hKc, hKU, -⟩ := k.safe
  have hex := heff (entryOf e).1 _ _ _ hWo (fun z hz => hUW (subset_closure (hdet.1 z hz))) hdet.2.1 hdet.2.2
  have hpick : visitRecipe x ξ D η₀ (entryOf e).1 = hex.choose := by rw [visitRecipe]; exact dite_eq_left hex
  have hgain := hex.choose_spec.2
  rw [← hpick] at hgain
  have hal := field_ae k.ext (k.covers.2.2.2.2.2.1 (entryOf e).1 _ (hrec (Fin.ofNat _ (entryOf e).2)))
  have hel := ae_of_bind_le hle ((P569.core_ae (k.eligible_null
    ((visitErrors x ξ D η₀).1 N) (entryOf e).1)).mem_iff)
  filter_upwards [herr, ae_restrict_mem hHm, ae_restrict_of_ae hgain, ae_restrict_of_ae hal, hel,
    ae_restrict_of_ae_restrict_of_subset hHS hTa, ae_restrict_of_ae k.geod] with ω h1 h2 h3 h4 h5 h6 h7
  obtain ⟨hgeo, hgK⟩ := h7 (hHE h2)
  obtain ⟨⟨⟨hsuc, hali⟩, t, ht, hhole⟩, hrecω⟩ := hHhit h2
  have hL0 := hgeo.1
  have h3' := h3 hsuc ⟨_, _, hgeo, t, ⟨(by positivity : (0:ℝ) ≤ _).trans ht.1, ht.2.trans (by linarith)⟩, hhole⟩
  have hae : Fin.ofNat _ (entryOf e).2 = visitRecipe x ξ D η₀ (entryOf e).1 ω :=
    Fin.ext ((congrArg (· % _) hrecω.symm).trans (Nat.mod_eq_of_lt (Fin.is_lt _)))
  rw [← hae] at h3'
  filter_upwards [h1.2, h3', h5, h6] with ω' g1 g3 g5 g6
  refine ⟨g6.2, g5.2 ⟨measurableCore_subset _ _ g1.2.2.2.1, ?_, ?_⟩, g1.2.2.2.1⟩
  · show ordinaryFields x ω'.1 ∈ _
    rw [g6.1]; exact h4 hali
  · obtain ⟨L, γ, hγ, hγK⟩ := g1.2.2.2.2.1
    exact ⟨L, γ, hγ, hγK, g3 _ L γ hUo (fun z hz => hdet.1 z hz) hγ ⟨_, hKc, hKU, hγK⟩⟩

/-- U9.5b for the actual visits. The extra input U9_5a_actual says that the selected curve is a minimizing path. -/
theorem U9_5b_actual_of (h6 : CriticalFK.I01.L9_6_actual) (hj : CriticalFK.I01.U9_5c_joint_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual) : CriticalFK.I01.U9_5b_actual := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg
  refine ⟨2 * (modification x.val ξ D).1.likelihood, ?_, by finiteness, fun η hη N e he =>
    ⟨_, transport_entry (known h6 hj hv ha ξ D hD Ω x hu h0 h1 hg η hη) N e he⟩⟩
  have := (h6 ξ D hD Ω x hu h0 h1 hg).1.1.2.2.2.2.2
  exact ENNReal.mul_pos (by simp) (by exact_mod_cast this.ne')

end CriticalFK.P570
