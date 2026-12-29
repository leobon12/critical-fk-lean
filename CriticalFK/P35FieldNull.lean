import CriticalFK.P35Window
import CriticalFK.P50Transfer
import CriticalFK.P44CouplingFields
import CriticalFK.S16StatementsGaussian

/-! P35: null sets of the maximum sampler, read on the paths. A set of fields becomes the set of the radial paths for
which it has positive probability with respect to the lateral field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S24_N7

/-- The paths for which the field is in `N` with positive probability. -/
def pathNull (N : Set S01.CylinderField) : Set C(ℝ, ℝ) := {X | ¬ ∀ᵐ Y ∂S01.lateralLaw, P50.fieldOf X Y ∉ N}

theorem notMem_pathNull {N : Set S01.CylinderField} {X : C(ℝ, ℝ)} :
    X ∉ pathNull N ↔ ∀ᵐ Y ∂S01.lateralLaw, P50.fieldOf X Y ∉ N := not_not

theorem measurableSet_pathNull {N : Set S01.CylinderField} (hN : MeasurableSet N) : MeasurableSet (pathNull N) := by
  have h := measurable_measure_prodMk_left (ν := S01.lateralLaw) (P50.measurable_fieldOf hN)
  have e : (pathNull N)ᶜ = (fun X => S01.lateralLaw (Prod.mk X ⁻¹' (Function.uncurry P50.fieldOf ⁻¹' N))) ⁻¹' {0} := by
    ext X
    change X ∉ pathNull N ↔ S01.lateralLaw _ = 0
    rw [notMem_pathNull, ae_iff]
    simp only [not_not]
    rfl
  exact MeasurableSet.of_compl (by rw [e]; exact h (measurableSet_singleton 0))

/-- `N` is a null set for the path with Lebesgue height and position of its maximum. -/
def NullAll (N : Set C(ℝ, ℝ)) : Prop :=
  ∀ᵐ m : ℝ, ∀ᵐ s : ℝ, ∀ᵐ b ∂twoSided, shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m) ∉ N

theorem nullAll_iff (N : Set C(ℝ, ℝ)) : NullAll N ↔ ∀ n : ℕ, NullB ((n : ℝ) + 1) N := by
  constructor
  · exact fun h n => h.mono fun m hm _ => hm
  · intro h
    filter_upwards [ae_all_iff.2 h] with m hm
    obtain ⟨n, hn⟩ := exists_nat_gt m
    exact hm n (by linarith)

theorem ae_congr_class {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : S14.SameFieldClass μ ν) {p : α → Prop} :
    (∀ᵐ a ∂μ, p a) ↔ ∀ᵐ a ∂ν, p a := ⟨fun h' => h.2.ae_le h', fun h' => h.1.ae_le h'⟩

/-- Shift and translation of a measurable field. -/
theorem measurable_moved {α : Type*} [MeasurableSpace α] {f : α → S01.CylinderField} {c s : α → ℝ} (hf : Measurable f)
    (hc : Measurable c) (hs : Measurable s) : Measurable fun a => S01.translateCylinder (s a) (shift (f a) (c a)) := by
  have h1 : Measurable fun p : S01.CylinderField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have h2 := h1.comp (hf.prodMk hc)
  have h3 := P50.measurable_translate.comp (h2.prodMk hs)
  exact h3

theorem measurable_sampler : Measurable fun s : (S01.ShapeSample × ℝ) × ℝ =>
    S01.translateCylinder s.2 (shift (S01.cylinderShape 0 s.1.1) s.1.2) := by
  have g1 : Measurable fun s : (S01.ShapeSample × ℝ) × ℝ => s.1.1 := measurable_fst.fst
  have g2 : Measurable fun s : (S01.ShapeSample × ℝ) × ℝ => s.1.2 := measurable_fst.snd
  have g3 : Measurable fun s : (S01.ShapeSample × ℝ) × ℝ => s.2 := measurable_snd
  have h1 := (P44.measurable_cylinderShape_fixed 0).comp g1
  have h2 := measurable_moved h1 g2 g3
  exact h2

instance prob_maximumSampler (height position : Measure ℝ) [IsProbabilityMeasure height] [IsProbabilityMeasure position] :
    IsProbabilityMeasure (S16.maximumSampler height position) :=
  (Measure.isProbabilityMeasure_map_iff measurable_sampler.aemeasurable).2 inferInstance

theorem ae_neg_iff {p : ℝ → Prop} : (∀ᵐ s : ℝ, p (-s)) ↔ ∀ᵐ s : ℝ, p s := by
  constructor
  · intro h
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
    simpa only [neg_neg] using this
  · exact fun h => (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

theorem ae_dil_iff (s : ℝ) {A : Set PlaneField} (hA : MeasurableSet A) :
    (∀ᵐ Y ∂S01.lateralLaw, S04L4.dil ⊤ s Y ∈ A) ↔ ∀ᵐ Y ∂S01.lateralLaw, Y ∈ A := by
  have h : MeasurePreserving (S04L4.dil ⊤ s) S01.lateralLaw S01.lateralLaw := S04L4.mp_dil .cylinder s
  conv_rhs => rw [← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable hA).symm

/-- Fubini for null sets with four variables. -/
theorem ae_prod4 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (η : Measure γ) (π : Measure δ) [SFinite μ] [SFinite ν] [SFinite η] [SFinite π]
    {A : Set (((α × β) × γ) × δ)} (hA : MeasurableSet A) :
    (∀ᵐ q ∂((μ.prod ν).prod η).prod π, q ∈ A) ↔ ∀ᵐ d ∂π, ∀ᵐ c ∂η, ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (((a, b), c), d) ∈ A := by
  have h1 := Measure.ae_prod_iff_ae_ae (μ := (μ.prod ν).prod η) (ν := π) (p := fun q => q ∈ A) hA
  have h2 := Measure.ae_ae_comm (μ := (μ.prod ν).prod η) (ν := π) (p := fun q d => (q, d) ∈ A) hA
  rw [h1, h2]
  refine eventually_congr (ae_of_all _ fun d => ?_)
  have hd : MeasurableSet {q : (α × β) × γ | (q, d) ∈ A} := (measurable_id.prodMk measurable_const) hA
  have h3 := Measure.ae_prod_iff_ae_ae (μ := μ.prod ν) (ν := η) (p := fun q => (q, d) ∈ A) hd
  have h4 := Measure.ae_ae_comm (μ := μ.prod ν) (ν := η) (p := fun q c => ((q, c), d) ∈ A) hd
  rw [h3, h4]
  refine eventually_congr (ae_of_all _ fun c => ?_)
  have hc : MeasurableSet {q : α × β | ((q, c), d) ∈ A} := (measurable_id.prodMk measurable_const) hd
  exact Measure.ae_prod_iff_ae_ae (μ := μ) (ν := ν) (p := fun q => ((q, c), d) ∈ A) hc

/-- Exchange of the two Lebesgue variables. -/
theorem ae_swap3 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (η : Measure γ) [SFinite μ] [SFinite ν] [SFinite η]
    {A : Set ((α × β) × γ)} (hA : MeasurableSet A) :
    (∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂η, ((a, b), c) ∈ A) ↔ ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, ∀ᵐ c ∂η, ((a, b), c) ∈ A := by
  have h := measurable_measure_prodMk_left (ν := η) hA.compl
  have e : {p : α × β | ∀ᵐ c ∂η, (p, c) ∈ A} = (fun p => η (Prod.mk p ⁻¹' Aᶜ)) ⁻¹' {0} := by
    ext p
    change (∀ᵐ c ∂η, (p, c) ∈ A) ↔ η _ = 0
    rw [ae_iff]
    rfl
  have hB : MeasurableSet {p : α × β | ∀ᵐ c ∂η, (p, c) ∈ A} := by rw [e]; exact h (measurableSet_singleton 0)
  exact Measure.ae_ae_comm (p := fun a b => ∀ᵐ c ∂η, ((a, b), c) ∈ A) hB

/-- The field of a sample with its height and position. -/
def moved (q : ((TwoSided × PlaneField) × ℝ) × ℝ) : S01.CylinderField :=
  S01.translateCylinder q.2 (shift (P50.fieldOf (P50.shapePath 0 q.1.1.1) q.1.1.2) q.1.2)

theorem measurable_movedField : Measurable moved := by
  have g1 : Measurable fun q : ((TwoSided × PlaneField) × ℝ) × ℝ => q.1.1 := measurable_fst.fst
  have g2 : Measurable fun q : ((TwoSided × PlaneField) × ℝ) × ℝ => q.1.2 := measurable_fst.snd
  have g3 : Measurable fun q : ((TwoSided × PlaneField) × ℝ) × ℝ => q.2 := measurable_snd
  have h1 := P50.measurable_fieldOf.comp (((P50.measurable_shapePath 0).comp g1.fst).prodMk g1.snd)
  have h2 := measurable_moved h1 g2 g3
  exact h2

theorem sampler_eq (height position : Measure ℝ) [IsProbabilityMeasure height] [IsProbabilityMeasure position] :
    S16.maximumSampler height position = (((twoSided.prod S01.lateralLaw).prod height).prod position).map moved := by
  have hm := (P50.mp_sampleOf.prod (MeasurePreserving.id height)).prod (MeasurePreserving.id position)
  rw [S16.maximumSampler, ← hm.map_eq, Measure.map_map measurable_sampler hm.measurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (P50.shape_fieldOf_ae 0))] with q hq
  change S01.translateCylinder q.2 (shift (S01.cylinderShape 0 (P50.sampleOf q.1.1)) q.1.2) = moved q
  rw [hq]; rfl

/-- The lateral average for a fixed path, height and position. -/
theorem moved_lateral {N : Set S01.CylinderField} (hN : MeasurableSet N) (b : TwoSided) (m s : ℝ) :
    (∀ᵐ Y ∂S01.lateralLaw, moved (((b, Y), m), s) ∉ N) ↔
      shiftC (-s) (P50.shapePath 0 b + ContinuousMap.const ℝ m) ∉ pathNull N := by
  have hA : MeasurableSet {Y | P50.fieldOf (shiftC (-s) (P50.shapePath 0 b + ContinuousMap.const ℝ m)) Y ∉ N} := by
    have g : Measurable fun Y : PlaneField => P50.fieldOf (shiftC (-s) (P50.shapePath 0 b + ContinuousMap.const ℝ m)) Y :=
      P50.measurable_fieldOf.comp measurable_prodMk_left
    exact g hN.compl
  rw [notMem_pathNull]
  refine Iff.trans ?_ (ae_dil_iff (-s) hA)
  refine eventually_congr (ae_of_all _ fun Y => ?_)
  have e : moved (((b, Y), m), s) =
      P50.fieldOf (shiftC (-s) (P50.shapePath 0 b + ContinuousMap.const ℝ m)) (S04L4.dil ⊤ (-s) Y) := by
    rw [← P50.translate_fieldOf, P50.fieldOf_add_const]; rfl
  rw [e]; rfl

theorem measurable_heightPath : Measurable fun q : (ℝ × ℝ) × TwoSided =>
    shiftC q.1.1 (P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.2) := by
  have h : Measurable fun q : (ℝ × ℝ) × TwoSided => P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.2 :=
    ContinuousMap.measurable_iff_eval.2 fun t =>
      ((continuous_eval_const t).measurable.comp ((P50.measurable_shapePath 0).comp measurable_snd)).add measurable_fst.snd
  have g : Measurable fun q : (ℝ × ℝ) × TwoSided => q.1.1 := measurable_fst.fst
  have h2 := MoT.S24N8A.measurable_shift2.comp (h.prodMk g)
  exact h2

theorem heightPath_swap {P : Set C(ℝ, ℝ)} (hP : MeasurableSet P) :
    (∀ᵐ s : ℝ, ∀ᵐ m : ℝ, ∀ᵐ b ∂twoSided, shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m) ∉ P) ↔ NullAll P := by
  let f : (ℝ × ℝ) × TwoSided → C(ℝ, ℝ) := fun q => shiftC q.1.1 (P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.2)
  have hf : Measurable f := measurable_heightPath
  have hA : MeasurableSet {q | f q ∉ P} := hf hP.compl
  have h := ae_swap3 (volume : Measure ℝ) (volume : Measure ℝ) twoSided hA
  simp only [mem_setOf_eq] at h
  exact h

/-- **The null sets of the maximum sampler.** -/
theorem maximum_null {height position : Measure ℝ} [IsProbabilityMeasure height] [IsProbabilityMeasure position]
    (hh : S14.SameFieldClass height volume) (hp : S14.SameFieldClass position volume)
    {N : Set S01.CylinderField} (hN : MeasurableSet N) :
    S16.maximumSampler height position N = 0 ↔ NullAll (pathNull N) := by
  have h4 := ae_prod4 twoSided S01.lateralLaw height position (A := moved ⁻¹' Nᶜ) (measurable_movedField hN.compl)
  have h5 : (∀ᵐ q ∂((twoSided.prod S01.lateralLaw).prod height).prod position, moved q ∉ N) ↔
      ∀ᵐ s ∂position, ∀ᵐ m ∂height, ∀ᵐ b ∂twoSided,
        shiftC (-s) (P50.shapePath 0 b + ContinuousMap.const ℝ m) ∉ pathNull N := by
    refine h4.trans ?_
    refine eventually_congr (ae_of_all _ fun s => eventually_congr (ae_of_all _ fun m => eventually_congr (ae_of_all _ fun b => ?_)))
    exact moved_lateral hN b m s
  rw [sampler_eq, ae_not_mem_map measurable_movedField hN, h5, ae_congr_class hp]
  simp only [ae_congr_class hh]
  rw [ae_neg_iff (p := fun s => ∀ᵐ m : ℝ, ∀ᵐ b ∂twoSided, shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m) ∉ pathNull N)]
  exact heightPath_swap (measurableSet_pathNull hN)

end CriticalFK.P35
