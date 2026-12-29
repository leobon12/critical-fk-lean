import CriticalFK.P511Plan
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! P1265: joint extraction from coordinate tightness (`P511.Gap5`).
Only the J1 windows need compact sets; offsets and oscillations live in
compact spaces. A countable product of compact sets with a summable error
budget gives joint tightness, and Prokhorov plus metrizability of the space
of probability measures gives the convergent subsequence. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Classical ENNReal
namespace CriticalFK.P1265

abbrev Coordinates :=
  (ℕ → Bool → S08.VectorPath) × (ℕ → Bool → Fin 2 → EReal) × (ℕ → ℝ≥0∞)

def ofCoordinates (x : Coordinates) : S20.TangentRecord := ⟨x.1, x.2.1, x.2.2⟩

lemma continuous_ofCoordinates : Continuous ofCoordinates :=
  P511.tangentCoordinates_inducing.continuous_iff.mpr continuous_id

/-- Records all of whose windows lie in prescribed compact sets. -/
lemma isCompact_windows {d : ℕ} (K : ℤ → Fin d → ℕ → Bool → Set S08.VectorPath)
    (hK : ∀ h a j b, IsCompact (K h a j b)) :
    IsCompact {w : I01.MainTangentArray d | ∀ h a j b, (w h a).windows j b ∈ K h a j b} := by
  have hc : ∀ h a, IsCompact {w : S20.TangentRecord | ∀ j b, w.windows j b ∈ K h a j b} := by
    intro h a
    have h1 : IsCompact {x : ℕ → Bool → S08.VectorPath | ∀ j, x j ∈
        {y : Bool → S08.VectorPath | ∀ b, y b ∈ K h a j b}} :=
      isCompact_pi_infinite fun j => isCompact_pi_infinite fun b => hK h a j b
    have h2 := (h1.prod (isCompact_univ (X := (ℕ → Bool → Fin 2 → EReal) × (ℕ → ℝ≥0∞)))).image
      continuous_ofCoordinates
    convert h2 using 1
    ext w
    constructor
    · intro hw
      exact ⟨(w.windows, w.offsets, w.oscillation), ⟨hw, mem_univ _⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1
  exact isCompact_pi_infinite fun h => isCompact_pi_infinite fun a => hc h a

/-- Tightness of every window coordinate implies tightness of the whole array. -/
theorem tight_of_windowTight {d : ℕ} {ν : ℕ → Measure (I01.MainTangentArray d)}
    (ht : P511.WindowTight ν) : IsTightMeasureSet (range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' hε.ne' (ℤ × Fin d × ℕ × Bool)
  have hex : ∀ i : ℤ × Fin d × ℕ × Bool, ∃ K : Set S08.VectorPath, IsCompact K ∧
      ∀ n, ν n {w | (w i.1 i.2.1).windows i.2.2.1 i.2.2.2 ∉ K} ≤ δ i := by
    intro i
    obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (ht i.1 i.2.1 i.2.2.1 i.2.2.2) (δ i) (hδ i)
    refine ⟨K, hK, fun n => ?_⟩
    have hm : Measurable (fun w : I01.MainTangentArray d =>
        (w i.1 i.2.1).windows i.2.2.1 i.2.2.2) := by
      have h0 : Continuous fun w : S20.TangentRecord => w.windows i.2.2.1 i.2.2.2 :=
        (continuous_apply i.2.2.2).comp ((continuous_apply i.2.2.1).comp
          (continuous_fst.comp P511.tangentCoordinates_inducing.continuous))
      exact h0.measurable.comp ((measurable_pi_apply i.2.1).comp (measurable_pi_apply i.1))
    exact (Measure.le_map_apply hm.aemeasurable Kᶜ).trans (hle _ ⟨n, rfl⟩)
  choose K hK hle using hex
  refine ⟨_, isCompact_windows (fun h a j b => K (h, a, j, b)) fun h a j b => hK _, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc ν n _ ≤ ν n (⋃ i : ℤ × Fin d × ℕ × Bool,
        {w | (w i.1 i.2.1).windows i.2.2.1 i.2.2.2 ∉ K i}) := by
        refine measure_mono fun w hw => ?_
        simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hw
        obtain ⟨h, a, j, b, hw⟩ := hw
        exact mem_iUnion.2 ⟨(h, a, j, b), hw⟩
    _ ≤ ∑' i, ν n {w | (w i.1 i.2.1).windows i.2.2.1 i.2.2.2 ∉ K i} := measure_iUnion_le _
    _ ≤ ∑' i, δ i := ENNReal.tsum_le_tsum fun i => hle i n
    _ ≤ ε := hsum.le

/-- Sequential Prokhorov for eventually-probability sequences of finite measures. -/
theorem extract {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    {ν : ℕ → Measure X} (hf : ∀ n, IsFiniteMeasure (ν n))
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) (ht : IsTightMeasureSet (range ν))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (μ : Measure X), StrictMono ψ ∧ IsProbabilityMeasure μ ∧
      S03.WeakLimit (fun n => ν (φ (ψ n))) μ := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hp
  let P : ℕ → ProbabilityMeasure X := fun n =>
    ⟨ν (φ (n + n₀)), hn₀ _ ((Nat.le_add_left n₀ n).trans (hφ.id_le _))⟩
  have hS : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ range P} := by
    refine ht.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨φ (n + n₀), rfl⟩
  have : MetrizableSpace X := MetrizableSpace.mk
  obtain ⟨μ, -, θ, hθ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hS).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  refine ⟨fun n => θ n + n₀, μ, fun _ _ h => Nat.add_lt_add_right (hθ h) n₀, μ.2,
    fun n => hf _, inferInstance, fun f => ?_⟩
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f

theorem Gap5_of : CriticalFK.P511.Gap5 := fun _ _ hf hp ht _ hφ =>
  extract hf hp (tight_of_windowTight ht) hφ

end CriticalFK.P1265
