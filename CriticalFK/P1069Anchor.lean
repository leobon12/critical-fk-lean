import IGBlueprint.Lib.N22_1PlaneExteriorGlue
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N22_1GivenSum

/-! P1069: a common conditional kernel passes from the unpinned field, and from all period shifts of a law, to the
lifts which are normalized to have the value of one test in `[0, r)`. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open IGBlueprint IGBlueprint.Lib InteractingSLE.GFF LQGMetric
open scoped ENNReal
namespace CriticalFK.P1069

theorem given_restrict {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G) (K : Kernel X Y)
    [IsMarkovKernel K] (h : Given P F G K) {E : Set X} (hE : MeasurableSet E) :
    Given (P.restrict (F ⁻¹' E)) F G K := by
  refine ⟨hF.aemeasurable, hG.aemeasurable, K.measurable.aemeasurable, ae_of_all _ fun _ => inferInstance, ?_⟩
  intro A B hA hB
  have h1 := h.2.2.2.2 (A ∩ E) B (hA.inter hE) hB
  have e : (F ⁻¹' A ∩ G ⁻¹' B) ∩ F ⁻¹' E = F ⁻¹' (A ∩ E) ∩ G ⁻¹' B := by
    ext x; simp only [mem_inter_iff, mem_preimage]; tauto
  show (P.restrict (F ⁻¹' E)) (F ⁻¹' A ∩ G ⁻¹' B) = _
  rw [Measure.restrict_apply ((hF hA).inter (hG hB)), e, Measure.restrict_restrict (hF hA)]
  exact h1

variable {r : ℝ} (hr : 0 < r) {φ : PlaneTest} (hφ : mass φ = 1) {A : Window}

/-- The fields with the value of the test in the first period. -/
def cellSet (r : ℝ) (φ : PlaneTest) : Set PlaneField := {T | T φ ∈ Ico 0 r}

theorem measurableSet_cell : MeasurableSet (cellSet r φ) :=
  (measurable_distOn_apply φ) measurableSet_Ico

/-- The cell is seen in every window which contains the support of the test. -/
theorem cell_local (hA : tsupport (φ : ℂ → ℝ) ⊆ points A) :
    ∃ E : Set (Fld A), MeasurableSet E ∧ cellSet r φ = restrictDist A ⁻¹' E := by
  let ψ : Test A := ⟨φ, φ.contDiff, φ.hasCompactSupport, hA⟩
  refine ⟨{S | S ψ ∈ Ico 0 r}, (measurable_distOn_apply ψ) measurableSet_Ico, ?_⟩
  ext T
  have e : testIncl A ⊤ ψ = φ := TestFunction.ext fun z => by rw [coe_testIncl le_top]; rfl
  show T φ ∈ Ico 0 r ↔ restrictDist A T ψ ∈ Ico 0 r
  rw [restrictDist_apply, e]

theorem measurable_shift (c : ℝ) : Measurable fun T : PlaneField => shift T c :=
  N25_2.measurable_add_fld _

include hr hφ in
theorem shift_mem_cell (T : PlaneField) (n : ℤ) :
    shift T (n * r) ∈ cellSet r φ ↔ n = -⌊T φ / r⌋ := by
  show shift T (n * r) φ ∈ Ico 0 r ↔ _
  rw [N21_2.shift_apply, hφ, mul_one, mem_Ico]
  have e : T φ = T φ / r * r := by field_simp
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ⌊T φ / r⌋ = -n := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ hr]; linarith
      · rw [div_lt_iff₀ hr]; linarith
    omega
  · rintro rfl
    have h1 := (le_div_iff₀ hr).1 (Int.floor_le (T φ / r))
    have h2 := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one (T φ / r))
    push_cast
    constructor <;> linarith

include hr hφ in
/-- The normalized law is the sum over the periods. -/
theorem anchored_sum (μ : Measure PlaneField) :
    μ.map (N21_2.anchorField r φ) =
      Measure.sum fun n : ℤ => (μ.map fun T => shift T (n * r)).restrict (cellSet r φ) := by
  ext S hS
  rw [Measure.map_apply (N21_2.measurable_anchorField r φ) hS, Measure.sum_apply _ hS]
  have h1 : ∀ n : ℤ, ((μ.map fun T => shift T (n * r)).restrict (cellSet r φ)) S =
      μ ((fun T => shift T (n * r)) ⁻¹' (S ∩ cellSet r φ)) := fun n => by
    rw [Measure.restrict_apply hS, Measure.map_apply (measurable_shift _) (hS.inter measurableSet_cell)]
  simp only [h1]
  rw [← measure_iUnion]
  · congr 1
    ext T
    simp only [mem_iUnion, mem_preimage, mem_inter_iff, shift_mem_cell hr hφ]
    constructor
    · intro h
      exact ⟨-⌊T φ / r⌋, h, rfl⟩
    · rintro ⟨n, h, rfl⟩
      exact h
  · intro m n hmn
    refine disjoint_left.2 fun T h1 h2 => hmn ?_
    exact ((shift_mem_cell hr hφ T m).1 h1.2).trans ((shift_mem_cell hr hφ T n).1 h2.2).symm
  · exact fun n => measurable_shift _ (hS.inter measurableSet_cell)

include hr hφ in
/-- All period shifts with one kernel give the normalized law with that kernel. -/
theorem anchored_given (hA : tsupport (φ : ℂ → ℝ) ⊆ points A) {μ : Measure PlaneField}
    (K : Kernel (Fld A) PlaneField) [IsMarkovKernel K]
    (h : ∀ n : ℤ, Given (μ.map fun T => shift T (n * r)) (restrictDist A) id K) :
    Given (μ.map (N21_2.anchorField r φ)) (restrictDist A) id K := by
  obtain ⟨E, hE, he⟩ := cell_local (r := r) hA
  rw [anchored_sum hr hφ, he]
  exact N22_1.given_sum (measurable_restrictDist A) measurable_id K fun n =>
    given_restrict (measurable_restrictDist A) measurable_id K (h n) hE

/-- The normalized lift of the periodic field has the kernel of the unpinned field. -/
theorem anchored_base (hA : tsupport (φ : ℂ → ℝ) ⊆ points A) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → PlaneField} (hh : IsWholePlaneGFF h P)
    (K : Kernel (Fld A) PlaneField) [IsMarkovKernel K]
    (hK : Given ((P.prod volume).map (N25_2.model 1 h)) (restrictDist A) id K) :
    Given ((wpField r).map (N21_2.anchorLift hr hφ)) (restrictDist A) id K := by
  obtain ⟨E, hE, he⟩ := cell_local (r := r) hA
  have h1 := given_restrict (measurable_restrictDist A) measurable_id K hK hE
  rw [← N22_1.unpinned_eq_model hh hr hφ, ← he, Measure.restrict_smul,
    Measure.restrict_sum _ measurableSet_cell] at h1
  have hm := N21_2.measurable_anchorLift hr hφ
  have h2 : ∀ n : ℤ, ((wpField r).map fun g => shift (N21_2.anchorLift hr hφ g) (n * r)).restrict (cellSet r φ) =
      if n = 0 then (wpField r).map (N21_2.anchorLift hr hφ) else 0 := by
    intro n
    have hm' : Measurable fun g => shift (N21_2.anchorLift hr hφ g) (n * r) := (measurable_shift _).comp hm
    have hfl : ∀ g, ⌊N21_2.anchorLift hr hφ g φ / r⌋ = 0 := fun g => by
      have h3 := N21_2.anchorLift_mem hr hφ g
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg h3.1 hr.le, (div_lt_one hr).2 h3.2⟩
    split_ifs with hn
    · subst hn
      rw [Measure.restrict_eq_self_of_ae_mem]
      · congr 1
        funext g
        refine N25_2.fld_ext fun ψ => ?_
        rw [N21_2.shift_apply]
        push_cast
        ring
      · refine (ae_map_iff hm'.aemeasurable measurableSet_cell).2 (ae_of_all _ fun g => ?_)
        exact (shift_mem_cell hr hφ _ _).2 (by rw [hfl]; rfl)
    · rw [Measure.restrict_eq_zero, Measure.map_apply hm' measurableSet_cell]
      convert measure_empty (μ := wpField r)
      refine eq_empty_of_forall_notMem fun g hg => hn ?_
      rw [(shift_mem_cell hr hφ _ _).1 hg, hfl]; rfl
  have h3 : (Measure.sum fun n : ℤ =>
      ((wpField r).map fun g => shift (N21_2.anchorLift hr hφ g) (n * r)).restrict (cellSet r φ)) =
      (wpField r).map (N21_2.anchorLift hr hφ) := by
    ext S hS
    rw [Measure.sum_apply _ hS, tsum_eq_single 0 fun n hn => by rw [h2, ite_eq_right hn]; rfl, h2, ite_eq_left rfl]
  rw [h3] at h1
  have h4 := N22_1.given_scale (measurable_restrictDist A) measurable_id K h1 (ENNReal.ofReal r)⁻¹
  rwa [smul_smul, ENNReal.inv_mul_cancel (by simpa using hr) ENNReal.ofReal_ne_top, one_smul] at h4

#print axioms anchored_given
#print axioms anchored_base
end CriticalFK.P1069
