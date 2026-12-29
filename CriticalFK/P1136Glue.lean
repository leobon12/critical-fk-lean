import CriticalFK.P801Defs
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N29_8PlaneGreen
import CriticalFK.P1136Mean

/-! P1136: completing a record by null sets, and revealing the whole field on
the failure event. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1136
open IGBlueprint.Lib P801

/-- The measurable events which agree almost surely with an event of the record. -/
@[instance_reducible]
def compl {Ω : Type} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) :
    MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet A ∧ ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty _ 𝒢, ae_eq_refl _⟩
  measurableSet_compl A := by
    rintro ⟨h, B, hB, he⟩
    exact ⟨h.compl, Bᶜ, hB.compl, he.compl⟩
  measurableSet_iUnion A hA := by
    choose h B hB he using hA
    exact ⟨MeasurableSet.iUnion h, ⋃ i, B i, MeasurableSet.iUnion hB, EventuallyEqSet.countable_iUnion he⟩

section Compl
variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem compl_le : compl 𝒢 P ≤ mΩ := fun _ h => h.1

theorem le_compl (h : 𝒢 ≤ mΩ) : 𝒢 ≤ compl 𝒢 P := fun A hA => ⟨h A hA, A, hA, ae_eq_refl _⟩

/-- A success event minus a null event is known from the completed record. -/
theorem compl_sdiff (h : 𝒢 ≤ mΩ) {G Z : Set Ω} (hG : MeasurableSet[𝒢] G) (hZ : MeasurableSet Z)
    (h0 : P Z = 0) : MeasurableSet[compl 𝒢 P] (G \ Z) :=
  ⟨(h G hG).diff hZ, G, hG, sdiff_null_ae_eq_self h0⟩

theorem compl_cond {V : Window} {G : Set Ω} {h g : Ω → Fld V} {O : Ω → Window}
    (hr : FullRecordOn 𝒢 P V G h g O) {E : Set Ω} (hE : MeasurableSet[compl 𝒢 P] E) (hEG : E ⊆ G)
    (φ : Test V) : (∫ ω in E, cis (h ω φ) ∂P) =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) ∂P := by
  obtain ⟨-, B, hB, he⟩ := hE
  have h1 : E =ᵐ[P] (B ∩ G : Set Ω) := by
    have h2 := he.inter (ae_eq_refl (μ := P) G)
    rwa [inter_eq_left.2 hEG] at h2
  rw [setIntegral_congr_set h1, setIntegral_congr_set h1]
  exact hr.cond _ (hB.inter hr.success) inter_subset_right φ

end Compl

/-- On `G` the events are those of `𝒢`, off `G` everything is revealed. -/
@[instance_reducible]
def glue {E : Type} (𝒢 : MeasurableSpace E) [mE : MeasurableSpace E] (G : Set E) :
    MeasurableSpace E where
  MeasurableSet' A := MeasurableSet A ∧ ∃ B, MeasurableSet[𝒢] B ∧ A ∩ G = B ∩ G
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty _ 𝒢, rfl⟩
  measurableSet_compl A := by
    rintro ⟨h, B, hB, he⟩
    refine ⟨h.compl, Bᶜ, hB.compl, ?_⟩
    ext x
    have := Set.ext_iff.1 he x
    simp only [mem_inter_iff, mem_compl_iff] at this ⊢
    tauto
  measurableSet_iUnion A hA := by
    choose h B hB he using hA
    refine ⟨MeasurableSet.iUnion h, ⋃ i, B i, MeasurableSet.iUnion hB, ?_⟩
    rw [iUnion_inter, iUnion_inter]
    exact iUnion_congr he

section Glue
variable {E : Type} {𝒢 : MeasurableSpace E} [mE : MeasurableSpace E] {G : Set E}

theorem glue_le : glue 𝒢 G ≤ mE := fun _ h => h.1

theorem le_glue (h : 𝒢 ≤ mE) : 𝒢 ≤ glue 𝒢 G := fun A hA => ⟨h A hA, A, hA, rfl⟩

theorem measurable_glue {T : Type} [MeasurableSpace T] (h : 𝒢 ≤ mE) (hG : MeasurableSet[𝒢] G)
    {F₁ F₂ : E → T} (h1 : Measurable[𝒢] F₁) (h2 : Measurable F₂) :
    Measurable[glue 𝒢 G] fun z => if z ∈ G then F₁ z else F₂ z := by
  intro s hs
  refine ⟨Measurable.ite (h G hG) (h1.mono h le_rfl) h2 hs, F₁ ⁻¹' s, h1 hs, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h3, h4⟩; rw [ite_eq_left h4] at h3; exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩; rw [ite_eq_left h4]; exact ⟨h3, h4⟩

/-- **A record on the success event extends to a full record.** -/
theorem fullRecord_glue {Q : Measure E} [IsProbabilityMeasure Q] {U : Window}
    (hU : S43.BoundedDisk U) (h : 𝒢 ≤ mE) (hG : MeasurableSet[𝒢] G) {k M : E → Fld U}
    {O : E → Window} (hk : Measurable k) (hM : Measurable[𝒢] M) (hO : Measurable[𝒢] O)
    (hOU : ∀ z, O z ≤ U)
    (hc : ∀ B, MeasurableSet[𝒢] B → ∀ φ : Test U, (∫ z in B, cis (k z φ) ∂Q.restrict G) =
      ∫ z in B, charGaussian (M z φ) (greenCov (points (O z)) φ φ) ∂Q.restrict G) :
    FullRecord (glue 𝒢 G) Q U k (fun z => if z ∈ G then M z else k z)
      (fun z => if z ∈ G then O z else ⊥) := by
  have hGm := h G hG
  have hu := bdd_adm hU
  have hg1 := measurable_glue h hG hM hk
  have ho1 : Measurable[glue 𝒢 G] fun z => if z ∈ G then O z else ⊥ :=
    measurable_glue h hG hO measurable_const
  have hsub : ∀ z, (if z ∈ G then O z else ⊥) ≤ U := fun z => by
    by_cases hz : z ∈ G
    · rw [ite_eq_left hz]; exact hOU z
    · rw [ite_eq_right hz]; exact bot_le
  refine ⟨glue_le, hk, hg1, ho1, ae_of_all _ hsub, ?_⟩
  rintro A ⟨hA, B, hB, he⟩ φ
  have hcont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    unfold charGaussian; fun_prop
  have m1 : Measurable fun z => cis (k z φ) :=
    N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp hk)
  have m2 : Measurable fun z => charGaussian ((if z ∈ G then M z else k z) φ)
      (greenCov (points (if z ∈ G then O z else ⊥)) φ φ) :=
    hcont.measurable.comp (((measurable_distOn_apply φ).comp (hg1.mono glue_le le_rfl)).prodMk
      (measurable_green hU (ho1.mono glue_le le_rfl) hsub φ))
  have i1 : Integrable (fun z => cis (k z φ)) Q := Integrable.of_bound m1.aestronglyMeasurable 1
    (ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have i2 : Integrable (fun z => charGaussian ((if z ∈ G then M z else k z) φ)
      (greenCov (points (if z ∈ G then O z else ⊥)) φ φ)) Q :=
    Integrable.of_bound m2.aestronglyMeasurable 1
      (ae_of_all _ fun z => P201.norm_charG (N26_1Fin.greenCov_nonneg hu (hsub z) φ))
  rw [← integral_inter_add_sdiff hGm i1.integrableOn, ← integral_inter_add_sdiff hGm i2.integrableOn]
  congr 1
  · rw [he]
    have h1 := hc B hB φ
    rw [Measure.restrict_restrict (h B hB)] at h1
    rw [h1]
    refine setIntegral_congr_fun ((h B hB).inter hGm) fun z hz => ?_
    simp only [ite_eq_left hz.2]
  · refine setIntegral_congr_fun (hA.diff hGm) fun z hz => ?_
    simp only [ite_eq_right hz.2]
    change cis (k z φ) = charGaussian (k z φ) (greenCov ∅ φ φ)
    rw [N29_8Plane.greenCov_empty]
    simp [cis, charGaussian, mul_comm]

end Glue

/-- Restriction of the base restricts the joint law. -/
theorem compProd_restrict_base {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (κ : Kernel A B) [IsMarkovKernel κ] {G : Set A}
    (hG : MeasurableSet G) :
    (μ.restrict G) ⊗ₘ κ = (μ ⊗ₘ κ).restrict (Prod.fst ⁻¹' G) := by
  ext s hs
  have hG' : MeasurableSet (Prod.fst ⁻¹' G : Set (A × B)) := measurable_fst hG
  rw [Measure.compProd_apply hs, Measure.restrict_apply hs, Measure.compProd_apply (hs.inter hG'),
    ← lintegral_indicator hG]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ G
  · rw [indicator_of_mem ha]; congr 1; ext b; simp [ha]
  · rw [indicator_of_notMem ha]
    have : Prod.mk a ⁻¹' (s ∩ Prod.fst ⁻¹' G : Set (A × B)) = ∅ := by ext b; simp [ha]
    rw [this, measure_empty]

end CriticalFK.P1136
