import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import CriticalFK.I01DefsFinite

/-! P661: a number which is independent of a variable `X` is independent of every event which is a function of `X` up to
a null set, however wild the function is (Lusin separation). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P661

/-- A set which cannot separate points with the same value of `X` is read from `X` by a Borel set. -/
theorem exists_read {Z α : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace α] [StandardBorelSpace α]
    {X : Z → α} (hX : Measurable X) {S Z0 : Set Z} (hS : MeasurableSet S) (h0 : MeasurableSet Z0)
    (h : ∀ z ∈ Z0, ∀ z' ∈ Z0, X z = X z' → z ∈ S → z' ∈ S) :
    ∃ C, MeasurableSet C ∧ ∀ z ∈ Z0, (z ∈ S ↔ X z ∈ C) := by
  let := upgradeStandardBorel α
  have h1 : AnalyticSet (X '' (S ∩ Z0)) := (hS.inter h0).analyticSet_image hX
  have h2 : AnalyticSet (X '' (Sᶜ ∩ Z0)) := (hS.compl.inter h0).analyticSet_image hX
  have h3 : Disjoint (X '' (S ∩ Z0)) (X '' (Sᶜ ∩ Z0)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact hz'.1 (h z hz.2 z' hz'.2 he.symm hz.1)
  obtain ⟨C, hC1, hC2, hC⟩ := h1.measurablySeparable h2 h3
  refine ⟨C, hC, fun z hz => ⟨fun hs => hC1 ⟨z, ⟨hs, hz⟩, rfl⟩, fun hc => ?_⟩⟩
  by_contra hs
  exact Set.disjoint_left.1 hC2 ⟨z, ⟨hs, hz⟩, rfl⟩ hc

/-- `t` is uniform and independent of `X`. -/
def Free {Z α : Type*} [MeasurableSpace Z] [MeasurableSpace α] (μ : Measure Z) (X : Z → α) (t : Z → ℝ) : Prop :=
  ∀ (C : Set α) (B : Set ℝ), MeasurableSet C → MeasurableSet B → μ (X ⁻¹' C ∩ t ⁻¹' B) = μ (X ⁻¹' C) * I01.seedLaw B

theorem Free.comp {Z α γ : Type*} [MeasurableSpace Z] [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure Z} {X : Z → α}
    {t : Z → ℝ} (h : Free μ X t) {f : α → γ} (hf : Measurable f) : Free μ (fun z => f (X z)) t :=
  fun C B hC hB => h (f ⁻¹' C) B (hf hC) hB

theorem Free.congr {Z α : Type*} [MeasurableSpace Z] [MeasurableSpace α] {μ : Measure Z} {X X' : Z → α}
    {t : Z → ℝ} (h : Free μ X t) (e : ∀ z, X z = X' z) : Free μ X' t := by
  have : X = X' := funext e
  exact this ▸ h

theorem Free.of_map {Y Z α : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace α] {ρ : Measure Y} {g : Y → Z}
    (hg : Measurable g) {X : Z → α} {t : Z → ℝ} (hX : Measurable X) (ht : Measurable t) (h : Free (ρ.map g) X t) :
    Free ρ (fun y => X (g y)) (fun y => t (g y)) := by
  intro C B hC hB
  have h1 := h C B hC hB
  rw [Measure.map_apply hg ((hX hC).inter (ht hB)), Measure.map_apply hg (hX hC)] at h1
  exact h1

/-- Events which are functions of `X` almost surely. -/
theorem Free.event {Z α : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure Z} {X : Z → α} {t : Z → ℝ} (h : Free μ X t) (hX : Measurable X) {S Z0 : Set Z}
    (hS : MeasurableSet S) (h0 : ∀ᵐ z ∂μ, z ∈ Z0) (hs : ∀ z ∈ Z0, ∀ z' ∈ Z0, X z = X z' → z ∈ S → z' ∈ S)
    {B : Set ℝ} (hB : MeasurableSet B) : μ (S ∩ t ⁻¹' B) = μ S * I01.seedLaw B := by
  obtain ⟨Z1, h1, h2, h3⟩ : ∃ Z1 ⊆ Z0, MeasurableSet Z1 ∧ ∀ᵐ z ∂μ, z ∈ Z1 := by
    refine ⟨(toMeasurable μ Z0ᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · rw [compl_subset_comm]; exact subset_toMeasurable _ _
    · rw [ae_iff]
      simp only [mem_compl_iff, not_not, Set.ofPred_mem_eq, measure_toMeasurable]
      exact h0
  obtain ⟨C, hC, h4⟩ := exists_read hX hS h2 fun z hz z' hz' => hs z (h1 hz) z' (h1 hz')
  have e1 : μ S = μ (X ⁻¹' C) := measure_congr (by
    filter_upwards [h3] with z hz
    exact propext (h4 z hz))
  have e2 : μ (S ∩ t ⁻¹' B) = μ (X ⁻¹' C ∩ t ⁻¹' B) := measure_congr (by
    filter_upwards [h3] with z hz
    exact propext (and_congr_left' (h4 z hz)))
  rw [e2, h C B hC hB, e1]

/-- Any further variable which is a function of `X` almost surely may be added. -/
theorem Free.add {Z α γ : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace γ] {μ : Measure Z} {X : Z → α} {t : Z → ℝ} (h : Free μ X t) (hX : Measurable X) {W : Z → γ}
    (hW : Measurable W) {Z0 : Set Z} (h0 : ∀ᵐ z ∂μ, z ∈ Z0) (hs : ∀ z ∈ Z0, ∀ z' ∈ Z0, X z = X z' → W z = W z') :
    Free μ (fun z => (X z, W z)) t := by
  intro C B hC hB
  refine h.event hX ((hX.prodMk hW) hC) h0 (fun z hz z' hz' he hm => ?_) hB
  simp only [mem_preimage] at hm ⊢
  rwa [← he, ← hs z hz z' hz' he]

instance seed_probability : IsProbabilityMeasure I01.seedLaw := by
  constructor
  simp [I01.seedLaw]

/-- One step: a new variable whose law, given `X` and `t`, is a function of `X`. -/
theorem Free.step {Z α γ δ : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure Z} [IsProbabilityMeasure μ] {X : Z → α} {t : Z → ℝ} (h : Free μ X t)
    (hX : Measurable X) (ht : Measurable t) {W : Z → γ} (hW : Measurable W) {Z0 : Set Z} (h0 : ∀ᵐ z ∂μ, z ∈ Z0)
    (hs : ∀ z ∈ Z0, ∀ z' ∈ Z0, X z = X z' → W z = W z') {N : Z → δ} (hN : Measurable N) {κ : Kernel γ δ}
    (hκ : ∀ (C : Set α) (B : Set ℝ) (D : Set δ), MeasurableSet C → MeasurableSet B → MeasurableSet D →
      μ (X ⁻¹' C ∩ t ⁻¹' B ∩ N ⁻¹' D) = ∫⁻ z in X ⁻¹' C ∩ t ⁻¹' B, κ (W z) D ∂μ) :
    Free μ (fun z => (X z, N z)) t := by
  have hA := h.add hX hW h0 hs
  have hu : μ.map t = I01.seedLaw := by
    ext B hB
    rw [Measure.map_apply ht hB]
    simpa using h univ B .univ hB
  have hI : IndepFun (fun z => (X z, W z)) t μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro C B hC hB
    rw [hA C B hC hB, ← hu, Measure.map_apply ht hB]
  have key : ∀ (C : Set α) (B : Set ℝ) (D : Set δ), MeasurableSet C → MeasurableSet B → MeasurableSet D →
      μ (X ⁻¹' C ∩ t ⁻¹' B ∩ N ⁻¹' D) = (∫⁻ z in X ⁻¹' C, κ (W z) D ∂μ) * I01.seedLaw B := by
    intro C B D hC hB hD
    rw [hκ C B D hC hB hD, ← lintegral_indicator ((hX hC).inter (ht hB)), ← lintegral_indicator (hX hC)]
    let f : α × γ → ℝ≥0∞ := (Prod.fst ⁻¹' C).indicator fun p => κ p.2 D
    let g : ℝ → ℝ≥0∞ := B.indicator fun _ => 1
    have hf : Measurable f := ((κ.measurable_coe hD).comp measurable_snd).indicator (measurable_fst hC)
    have hg : Measurable g := measurable_const.indicator hB
    have e := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf.comp (hX.prodMk hW)) (hg.comp ht) (hI.comp hf hg)
    have e1 : ∫⁻ z, (g ∘ t) z ∂μ = I01.seedLaw B := by
      rw [← hu, Measure.map_apply ht hB, ← lintegral_indicator_one (ht hB)]
      rfl
    rw [e1] at e
    rw [show (∫⁻ z, (X ⁻¹' C).indicator (fun z => κ (W z) D) z ∂μ) = ∫⁻ z, (f ∘ fun z => (X z, W z)) z ∂μ from rfl, ← e]
    refine lintegral_congr fun z => ?_
    by_cases h1 : X z ∈ C <;> by_cases h2 : t z ∈ B <;> simp [f, g, h1, h2, indicator]
  intro E B hE hB
  have hXN : Measurable fun z => (X z, N z) := hX.prodMk hN
  have e : (μ.restrict (t ⁻¹' B)).map (fun z => (X z, N z)) = I01.seedLaw B • μ.map fun z => (X z, N z) := by
    refine Measure.ext_prod fun {C D} hC hD => ?_
    rw [Measure.map_apply hXN (hC.prod hD), Measure.restrict_apply (hXN (hC.prod hD)), Measure.smul_apply,
      Measure.map_apply hXN (hC.prod hD), smul_eq_mul]
    have a1 := key C B D hC hB hD
    have a2 := key C univ D hC .univ hD
    rw [measure_univ, mul_one] at a2
    rw [show (fun z => (X z, N z)) ⁻¹' C ×ˢ D ∩ t ⁻¹' B = X ⁻¹' C ∩ t ⁻¹' B ∩ N ⁻¹' D by ext; simp; tauto, a1, ← a2, mul_comm]
    congr 2
    ext; simp
  have e2 := congrArg (fun ρ => ρ E) e
  rw [Measure.map_apply hXN hE, Measure.restrict_apply (hXN hE), Measure.smul_apply, Measure.map_apply hXN hE, smul_eq_mul] at e2
  rw [e2, mul_comm]

/-- One coordinate of independent uniform numbers is free of all others. -/
theorem free_coordinate {ι : Type*} (i : ι) :
    Free (Measure.infinitePi fun _ : ι => I01.seedLaw) (fun m (j : {j // j ≠ i}) => m j.1) (fun m => m i) := by
  have hI : iIndepFun (fun (j : ι) (m : ι → ℝ) => m j) (Measure.infinitePi fun _ : ι => I01.seedLaw) :=
    iIndepFun_infinitePi (P := fun _ : ι => I01.seedLaw) (X := fun _ x => x) fun _ => measurable_id
  have h2 := indep_iSup_of_disjoint (m := fun j : ι => MeasurableSpace.comap (fun m : ι → ℝ => m j) inferInstance)
    (fun j => (measurable_pi_apply j).comap_le) hI (S := {i}ᶜ) (T := {i}) disjoint_compl_left
  rw [Indep_iff] at h2
  intro C B hC hB
  rw [h2 _ _ ?_ ?_]
  · have h5 := Measure.infinitePi_map_eval (fun _ : ι => I01.seedLaw) i
    have h6 : (Measure.infinitePi fun _ : ι => I01.seedLaw) ((fun m : ι → ℝ => m i) ⁻¹' B) = I01.seedLaw B := by
      rw [← Measure.map_apply (measurable_pi_apply i) hB, h5]
    rw [h6]
  · have hm : Measurable[⨆ j ∈ ({i}ᶜ : Set ι), MeasurableSpace.comap (fun m : ι → ℝ => m j) inferInstance]
        (fun (m : ι → ℝ) (j : {j // j ≠ i}) => m j.1) := by
      refine @Measurable.of_eval _ _ _ (_) _ _ fun j => ?_
      exact (comap_measurable _).mono (le_iSup₂_of_le j.1 j.2 le_rfl) le_rfl
    exact hm hC
  · have hm : Measurable[⨆ j ∈ ({i} : Set ι), MeasurableSpace.comap (fun m : ι → ℝ => m j) inferInstance]
        (fun (m : ι → ℝ) => m i) := (comap_measurable _).mono (le_iSup₂_of_le i rfl le_rfl) le_rfl
    exact hm hB

end CriticalFK.P661
