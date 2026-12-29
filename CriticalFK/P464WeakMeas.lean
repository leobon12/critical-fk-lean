import CriticalFK.P464Weak

/-! P464, `Q13_grid`, 2: random weak charts are measurable (as in `P25Meas`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE (hittingSigma)
open scoped ENNReal
namespace CriticalFK.P464
open P25 (Kn Kn_compact Kn_sub Kn_mono Kn_nhds)

variable {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}

/-- The chart is jointly measurable. -/
theorem w_joint (hF : ∀ ω, Wk (F ω)) (hm : ∀ z ∈ H, Measurable fun ω => F ω z) :
    Measurable fun p : Ω × H => F p.1 p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (ι := H) (α := Ω)
    (u := fun z ω => F ω z)
    (fun ω => continuousOn_iff_continuous_restrict.1 (hF ω).diff.continuousOn)
    (fun z => hm z z.2)
  exact h.comp measurable_swap

variable [StandardBorelSpace Ω]

/-- The image of a measurable set under a random chart. -/
theorem w_image (hF : ∀ ω, Wk (F ω)) (hm : ∀ z ∈ H, Measurable fun ω => F ω z) {B : Set ℂ}
    (hB : MeasurableSet B) (hBH : B ⊆ H) :
    MeasurableSet {p : Ω × ℂ | p.2 ∈ F p.1 '' B} := by
  have : StandardBorelSpace H := QuantumZipper.isOpen_H.measurableSet.standardBorel
  set T : Ω × H → Ω × ℂ := fun p => (p.1, F p.1 p.2)
  have hT : Measurable T := measurable_fst.prodMk (w_joint hF hm)
  have hi : Function.Injective T := by
    rintro ⟨ω, z⟩ ⟨ω', z'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Subtype.ext ((hF ω).injOn z.2 z'.2 h2))
  have hS : MeasurableSet {p : Ω × H | (p.2 : ℂ) ∈ B} :=
    (measurable_subtype_coe.comp measurable_snd) hB
  have e : {p : Ω × ℂ | p.2 ∈ F p.1 '' B} = T '' {p : Ω × H | (p.2 : ℂ) ∈ B} := by
    ext ⟨ω, z⟩
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨(ω, ⟨w, hBH hw⟩), hw, Prod.ext rfl h⟩
    · rintro ⟨⟨ω', w⟩, hw, h⟩
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact ⟨w, hw, h2⟩
  rw [e]
  exact hS.image_of_measurable_injOn hT hi.injOn

/-- The mean in a random cell. -/
theorem w_mean (hF : ∀ ω, Wk (F ω)) (hm : ∀ z ∈ H, Measurable fun ω => F ω z) {u : ℂ → ℝ}
    (hu : Measurable u) :
    Measurable fun p : Ω × ℂ => (Vw (F p.1)).indicator (fun z => u (ivw (F p.1) z)) p.2 := by
  refine measurable_of_Iio fun t => ?_
  have hV := w_image hF hm QuantumZipper.isOpen_H.measurableSet subset_rfl
  have hB := w_image hF hm (QuantumZipper.isOpen_H.measurableSet.inter (hu measurableSet_Iio))
    (B := H ∩ u ⁻¹' Iio t) inter_subset_left
  have e : (fun p : Ω × ℂ => (Vw (F p.1)).indicator (fun z => u (ivw (F p.1) z)) p.2) ⁻¹' Iio t =
      {p : Ω × ℂ | p.2 ∈ F p.1 '' (H ∩ u ⁻¹' Iio t)} ∪
        ({p : Ω × ℂ | p.2 ∈ F p.1 '' H}ᶜ ∩ {_p | (0 : ℝ) < t}) := by
    ext ⟨ω, z⟩
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases hz : z ∈ Vw (F ω)
    · rw [indicator_of_mem hz]
      constructor
      · intro h; exact Or.inl ⟨ivw (F ω) z, ⟨(ivw_mem hz).1, h⟩, (ivw_mem hz).2⟩
      · rintro (⟨w, hw, rfl⟩ | h)
        · rw [(hF ω).iv_co hw.1]; exact hw.2
        · exact absurd hz h.1
    · rw [indicator_of_notMem hz]
      constructor
      · intro h; exact Or.inr ⟨hz, h⟩
      · rintro (⟨w, hw, rfl⟩ | h)
        · exact absurd ⟨w, hw.1, rfl⟩ hz
        · exact h.2
  rw [e]
  exact hB.union (hV.compl.inter (MeasurableSet.const _))

/-- The integral of a test against the mean in a random cell. -/
theorem w_int (hF : ∀ ω, Wk (F ω)) (hm : ∀ z ∈ H, Measurable fun ω => F ω z) {u : ℂ → ℝ}
    (hu : Measurable u) (Φ : HTest) :
    Measurable fun ω => ∫ z in Vw (F ω), u (ivw (F ω) z) * Φ z := by
  have h := (w_mean hF hm hu).mul (Φ.continuous.measurable.comp measurable_snd)
  have h2 := (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have e : (fun ω => ∫ z in Vw (F ω), u (ivw (F ω) z) * Φ z) = fun ω =>
      ∫ z, (Vw (F ω)).indicator (fun z => u (ivw (F ω) z)) z * Φ z := by
    funext ω
    rw [← integral_indicator (hF ω).V_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Vw (F ω)
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, zero_mul]
  rw [e]; exact h2

/-- A compact set in a union of random cells. -/
theorem w_compact {ι : Type} [Countable ι] {F : ι → Ω → ℂ → ℂ} (hF : ∀ i ω, Wk (F i ω))
    (hm : ∀ i, ∀ z ∈ H, Measurable fun ω => F i ω z) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {ω | K ⊆ ⋃ i, ⋃ _ : ω ∈ A i, Vw (F i ω)} := by
  classical
  obtain ⟨Q, hQK, hQc, hQd⟩ := (IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have key : {ω | K ⊆ ⋃ i, ⋃ _ : ω ∈ A i, Vw (F i ω)} = ⋃ s : Finset ι, ⋃ n : ℕ, ⋂ z ∈ Q,
      ⋃ i ∈ s, (A i ∩ {ω | z ∈ F i ω '' Kn n}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop]
    constructor
    · intro h
      have hcov : K ⊆ ⋃ p : {i // ω ∈ A i} × ℕ, F p.1 ω '' interior (Kn p.2) := by
        intro z hz
        obtain ⟨i, hi, w, hw, rfl⟩ : ∃ i, ω ∈ A i ∧ z ∈ Vw (F i ω) := by simpa using h hz
        obtain ⟨n, hn⟩ := Kn_nhds hw
        exact mem_iUnion.2 ⟨(⟨i, hi⟩, n), w, mem_interior_iff_mem_nhds.2 hn, rfl⟩
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun p : {i // ω ∈ A i} × ℕ => (hF p.1.1 ω).open_image isOpen_interior
        (interior_subset.trans (Kn_sub _))) hcov
      refine ⟨s.image fun p : {i // ω ∈ A i} × ℕ => p.1.1, s.sup fun p : {i // ω ∈ A i} × ℕ => p.2, fun z hz => ?_⟩
      obtain ⟨p, hp, w, hw, rfl⟩ : ∃ p ∈ s, z ∈ F p.1 ω '' interior (Kn p.2) := by
        simpa using hs (hQK hz)
      exact ⟨p.1.1, Finset.mem_image_of_mem (fun p : {i // ω ∈ A i} × ℕ => p.1.1) hp, p.1.2, w,
        Kn_mono (Finset.le_sup (f := fun p : {i // ω ∈ A i} × ℕ => p.2) hp) (interior_subset hw), rfl⟩
    · rintro ⟨s, n, h⟩
      set R : Set ℂ := ⋃ i ∈ s, ⋃ _ : ω ∈ A i, F i ω '' Kn n
      have hR : IsClosed R := by
        refine Set.Finite.isClosed_biUnion s.finite_toSet fun i _ => isClosed_iUnion_of_finite fun _ => ?_
        exact ((Kn_compact n).image_of_continuousOn
          ((hF i ω).diff.continuousOn.mono (Kn_sub n))).isClosed
      have hQR : Q ⊆ R := fun z hz => by
        obtain ⟨i, hi, hA, hz⟩ := h z hz
        exact mem_iUnion₂.2 ⟨i, hi, mem_iUnion.2 ⟨hA, hz⟩⟩
      intro z hz
      obtain ⟨i, -, hz'⟩ := mem_iUnion₂.1 (hR.closure_subset_iff.2 hQR (hQd hz))
      obtain ⟨hA, w, hw, rfl⟩ := mem_iUnion.1 hz'
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hA, w, Kn_sub n hw, rfl⟩⟩
  rw [key]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun n => MeasurableSet.biInter hQc
    fun z _ => MeasurableSet.biUnion s.countable_toSet fun i _ => (hA i).inter ?_
  exact (measurable_id.prodMk measurable_const) (w_image (hF i) (hm i)
    (Kn_compact n).measurableSet (Kn_sub n))

/-- The Green energy of a random cell. -/
theorem w_green (hF : ∀ ω, Wk (F ω)) (hm : ∀ z ∈ H, Measurable fun ω => F ω z) (Φ : HTest) :
    Measurable fun ω => zeroGFFTestCov (Vw (F ω)) Φ Φ := by
  refine InteractingSLE.LocalExt.measurable_zeroGFFTestCov_random (ψ₁ := fun _ => Φ) (ψ₂ := fun _ => Φ)
    (fun ω => ⟨(hF ω).V_open, (hF ω).V_sub⟩) (fun j => ?_) (fun _ => measurable_const)
    fun _ => measurable_const
  have h := w_compact (ι := Unit) (F := fun _ => F) (fun _ => hF) (fun _ => hm) (A := fun _ => univ)
    (fun _ => MeasurableSet.univ) (K := tsupport (QuantumZipper.K3.testFamily j)) (QuantumZipper.K3.testFamily_mem j).2.1
  simp only [mem_univ, iUnion_const] at h
  exact h

end CriticalFK.P464
