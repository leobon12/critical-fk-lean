import CriticalFK.P968Stable
import CriticalFK.P551Basic
import CriticalFK.P551Marks

/-! Counting measure on rank lists, the fresh tape, and arbitrary (also nonmeasurable) events
of the base after a product extension. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical unitInterval BoundedContinuousFunction
namespace CriticalFK.P968
open I01

instance seeds_prob : IsProbabilityMeasure seedsLaw := P551.seeds_probability
instance marks_sfinite : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance

/-- One uniform variable read from a tape. -/
def uniformOf (u : Seeds) : I := projIcc 0 1 zero_le_one (u (0, [], 0))

theorem uniformOf_measurable : Measurable uniformOf :=
  continuous_projIcc.measurable.comp (measurable_pi_apply _)

theorem uniformOf_law : seedsLaw.map uniformOf = (volume : Measure I) := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have h1 : seedsLaw.map (fun u : Seeds => u (0, [], 0)) = seedLaw :=
    Measure.infinitePi_map_eval (fun _ : SeedKey => seedLaw) _
  have h2 : Measurable (projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  have h3 : seedLaw = (volume : Measure I).map Subtype.val := by
    exact restrict_Ico_eq_restrict_Icc.trans unitInterval.measurePreserving_coe.map_eq.symm
  have h4 : (projIcc (0:ℝ) 1 zero_le_one) ∘ (Subtype.val : I → ℝ) = id := by
    funext x; exact projIcc_val zero_le_one x
  rw [show uniformOf = projIcc (0:ℝ) 1 zero_le_one ∘
    (fun u : Seeds => u (0, [], 0)) from rfl, ← Measure.map_map h2 (measurable_pi_apply _), h1, h3,
    Measure.map_map h2 measurable_subtype_coe, h4, Measure.map_id]

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- Sample and mark with the rank list l. -/
def withList (l : List ℕ) (y : Ω × Seeds) : Ω × MosaicMarks := (y.1, (y.2, l))

theorem withList_measurable (l : List ℕ) : Measurable (withList (Ω := Ω) l) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

theorem withList_law (μ : Measure Ω) [SFinite μ] (l : List ℕ) :
    (μ.prod seedsLaw).map (withList l) = (μ.prod mosaicMarkLaw).restrict {z | z.2.2 = l} := by
  have h1 : (Measure.count : Measure (List ℕ)).restrict {l} = Measure.dirac l := by
    rw [Measure.restrict_singleton, Measure.count_singleton, one_smul]
  have h2 : {z : Ω × MosaicMarks | z.2.2 = l} = univ ×ˢ (univ ×ˢ {l}) := by ext z; simp
  have h3 : Measurable fun s : Seeds => (s, l) := measurable_id.prodMk measurable_const
  rw [h2, ← Measure.prod_restrict, mosaicMarkLaw, ← Measure.prod_restrict, h1, Measure.prod_dirac,
    Measure.restrict_univ, Measure.restrict_univ]
  conv_rhs => rw [← Measure.map_id (μ := μ), Measure.map_prod_map _ _ measurable_id h3]
  rfl

theorem withList_quasi (μ : Measure Ω) [SFinite μ] (l : List ℕ) :
    Measure.QuasiMeasurePreserving (withList l) (μ.prod seedsLaw) (μ.prod mosaicMarkLaw) :=
  ⟨withList_measurable l, by rw [withList_law]; exact Measure.restrict_le_self.absolutelyContinuous⟩

/-- An integral over an event with finitely many rank lists is a finite sum. -/
theorem integral_box' (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset (List ℕ))
    {S : Set (Ω × MosaicMarks)} (hS : MeasurableSet S)
    (hB : ∀ z ∈ S, z.2.2 ∈ B) {h : Ω × MosaicMarks → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    ∫ z in S, h z ∂(μ.prod mosaicMarkLaw) =
      ∑ l ∈ B, ∫ y in withList l ⁻¹' S, h (withList l y) ∂(μ.prod seedsLaw) := by
  have hm (l : List ℕ) : MeasurableSet {z : Ω × MosaicMarks | z.2.2 = l} :=
    (measurable_snd.comp measurable_snd) (measurableSet_singleton l)
  have hr (l : List ℕ) : (μ.prod mosaicMarkLaw).restrict (S ∩ {z | z.2.2 = l}) =
      ((μ.prod seedsLaw).restrict (withList l ⁻¹' S)).map (withList l) := by
    rw [← Measure.restrict_restrict hS, ← withList_law,
      Measure.restrict_map (withList_measurable l) hS]
  have hu : S = ⋃ l ∈ B, S ∩ {z | z.2.2 = l} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun hz => ⟨z.2.2, hB z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
  have hi (l : List ℕ) : IntegrableOn h (S ∩ {z | z.2.2 = l}) (μ.prod mosaicMarkLaw) := by
    rw [IntegrableOn, hr]
    have : IsFiniteMeasure (((μ.prod seedsLaw).restrict (withList l ⁻¹' S)).map (withList l)) :=
      inferInstance
    exact Integrable.of_bound hh.aestronglyMeasurable C (Eventually.of_forall hC)
  have hsum := integral_biUnion_finset (μ := μ.prod mosaicMarkLaw) (f := h) B
    (s := fun l => S ∩ {z | z.2.2 = l}) (fun l _ => hS.inter (hm l))
    (fun a _ b _ hab => Set.disjoint_left.2 fun z hz hz' => hab (hz.2.symm.trans hz'.2))
    (fun l _ => hi l)
  rw [← hu] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hr, integral_map (withList_measurable l).aemeasurable hh.aestronglyMeasurable]

theorem integral_box (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset (List ℕ))
    {S : Set (Ω × MosaicMarks)} (hS : NullMeasurableSet S (μ.prod mosaicMarkLaw))
    (hB : ∀ z ∈ S, z.2.2 ∈ B) {h : Ω × MosaicMarks → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) :
    ∫ z in S, h z ∂(μ.prod mosaicMarkLaw) =
      ∑ l ∈ B, ∫ y in withList l ⁻¹' S, h (withList l y) ∂(μ.prod seedsLaw) := by
  obtain ⟨T, hTS, hT, he⟩ := hS.exists_measurable_subset_ae_eq
  rw [← setIntegral_congr_set he, integral_box' μ B hT (fun z hz => hB z (hTS hz)) hh hC]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact setIntegral_congr_set ((withList_quasi μ l).preimage_ae_eq he)

theorem shuffle {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure D) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun z : (A × B) × D => ((z.1.1, z.2), z.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h1 := measurePreserving_prodAssoc μ ν ρ
  have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))
  have h3 := (measurePreserving_prodAssoc μ ρ ν).symm
  exact h3.comp (h2.comp h1)

/-- The base point below a point of the extension. -/
def below (z : (Ω × Seeds) × MosaicMarks) : Ω × MosaicMarks := (z.1.1, z.2)

def shuffleEquiv : (Ω × MosaicMarks) × Seeds ≃ᵐ (Ω × Seeds) × MosaicMarks where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  measurable_invFun := by
    exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)

theorem below_measurable : Measurable (below (Ω := Ω)) := by unfold below; fun_prop

theorem lifted_eq (μ : Measure Ω) [SFinite μ] : (μ.prod seedsLaw).prod mosaicMarkLaw =
    ((μ.prod mosaicMarkLaw).prod seedsLaw).map shuffleEquiv :=
  (shuffle μ mosaicMarkLaw seedsLaw).map_eq.symm

theorem below_quasi (μ : Measure Ω) [SFinite μ] : Measure.QuasiMeasurePreserving below
    ((μ.prod seedsLaw).prod mosaicMarkLaw) (μ.prod mosaicMarkLaw) := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := μ.prod mosaicMarkLaw) (ν := seedsLaw)).comp
    (shuffle μ seedsLaw mosaicMarkLaw).quasiMeasurePreserving
  exact h

/-- A nonmeasurable event of the base acts on the extension as its measurable hull. -/
theorem restrict_below (μ : Measure Ω) [SFinite μ] {S : Set (Ω × MosaicMarks)}
    (hS : NullMeasurableSet S (μ.prod mosaicMarkLaw)) (A : Set (Ω × MosaicMarks)) :
    (((μ.prod seedsLaw).prod mosaicMarkLaw).restrict (below ⁻¹' S)).restrict (below ⁻¹' A) =
      ((μ.prod seedsLaw).prod mosaicMarkLaw).restrict
        (below ⁻¹' (S ∩ toMeasurable (μ.prod mosaicMarkLaw) A)) := by
  have hS' := hS.preimage (below_quasi μ)
  have hn (T : Set ((Ω × Seeds) × MosaicMarks)) : NullMeasurableSet (below ⁻¹' S)
      (((μ.prod seedsLaw).prod mosaicMarkLaw).restrict T) :=
    hS'.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have key : ((μ.prod seedsLaw).prod mosaicMarkLaw).restrict (below ⁻¹' A) =
      ((μ.prod seedsLaw).prod mosaicMarkLaw).restrict
        (below ⁻¹' (toMeasurable (μ.prod mosaicMarkLaw) A)) := by
    have h (T : Set (Ω × MosaicMarks)) :
        ((μ.prod seedsLaw).prod mosaicMarkLaw).restrict (below ⁻¹' T) =
          (((μ.prod mosaicMarkLaw).restrict T).prod seedsLaw).map shuffleEquiv := by
      rw [lifted_eq, MeasurableEquiv.restrict_map]
      conv_rhs => rw [← Measure.restrict_univ (μ := seedsLaw), Measure.prod_restrict]
      congr 2
      ext z; simp [below, shuffleEquiv]
    rw [h, h, Measure.restrict_toMeasurable_of_sFinite]
  rw [Measure.restrict_restrict₀' hS', inter_comm, ← Measure.restrict_restrict₀ (hn _), key,
    Measure.restrict_restrict₀ (hn _)]
  rfl

theorem box_finite (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset (List ℕ)) :
    (μ.prod mosaicMarkLaw) {z | z.2.2 ∈ B} < ∞ := by
  have e : {z : Ω × MosaicMarks | z.2.2 ∈ B} = ⋃ l ∈ B, {z | z.2.2 = l} := by ext z; simp
  rw [e]
  refine (measure_biUnion_finset_le B _).trans_lt (ENNReal.sum_lt_top.2 fun l _ => ?_)
  rw [← Measure.restrict_apply_univ, ← withList_law, Measure.map_apply (withList_measurable l)
    MeasurableSet.univ]
  exact measure_lt_top _ _

theorem setIntegral_preimage {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {ψ : A → B} (h : MeasurePreserving ψ μ ν) {S : Set B}
    (hS : NullMeasurableSet S ν) {g : B → ℝ} (hg : Measurable g) :
    ∫ y in ψ ⁻¹' S, g (ψ y) ∂μ = ∫ z in S, g z ∂ν := by
  rw [← integral_indicator₀ (hS.preimage h.quasiMeasurePreserving), ← integral_indicator₀ hS,
    ← h.map_eq, integral_map h.measurable.aemeasurable]
  · rfl
  · rw [h.map_eq]; exact hg.aestronglyMeasurable.indicator₀ hS

theorem uniform_preserving : MeasurePreserving uniformOf seedsLaw (volume : Measure I) :=
  ⟨uniformOf_measurable, uniformOf_law⟩

end
end CriticalFK.P968
