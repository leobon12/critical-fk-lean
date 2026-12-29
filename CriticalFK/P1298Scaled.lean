import CriticalFK.P1298Vanish
import CriticalFK.P1298Support

/-! The completion stage at its own scale: rows, records, normalizers, and the four
quantitative statements about it from which conditional independence follows. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

abbrev RowNumbers (c : FiniteChartCode) := (b : Fin c.blocks) → Fin (c.dim b) → ℝ

def rowsOf (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) : RowNumbers c :=
  fun b i => ((a b).1.2 i : ℝ) / P

/-- Scaled discrepancies, first integers, and (duration, path) of every sweep. -/
abbrev NuisanceRecord (c : FiniteChartCode) :=
  (Fin c.key.schema.chunks → ℝ) × (Fin c.firsts → ℝ) ×
    (Fin c.key.schema.sweeps → ℝ × S12.SidePath)

def nuisanceRecord (c : FiniteChartCode) (P : ℝ) (n : NuisanceStage c) : NuisanceRecord c :=
  (fun j => (n.1 j : ℝ) / Real.sqrt P, fun i => (n.2.1 i : ℝ) / P,
    fun i => (((n.2.2 i).length : ℝ) / F05.peelingTime P, stepWordPath P (n.2.2 i)))

/-- Rank of the completion lattice. -/
def completionRank (c : FiniteChartCode) : ℕ :=
  Module.finrank ℤ (LinearMap.ker (compiledProgram c).compile.M)

/-- P^(-rank) for the integers, P^(-1/2) for a nuisance chunk, P²/T_P for a nuisance sweep. -/
def completionScale (c : FiniteChartCode) (P : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((P ^ completionRank c)⁻¹ *
    (Real.sqrt P ^ Fintype.card {j : Fin c.key.schema.chunks // ¬ c.chunkRetained j})⁻¹ *
    (P ^ 2 / F05.peelingTime P) ^
      Fintype.card {i : Fin c.key.schema.sweeps // ¬ c.sweepRetained i.val})

/-- Duration cutoff in the nuisance record. -/
def recordCut (c : FiniteChartCode) (m : ℕ) (n : NuisanceRecord c) : ℝ :=
  ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then 1 else timeCut m (n.2.2 i).1

/-- The scaled completion mass with its duration cutoff; no normalization. -/
def scaledNuisance (c : FiniteChartCode) (m : ℕ) (P : ℝ) (a : BlockAtoms c) :
    Measure (NuisanceRecord c) :=
  ((completionScale c P • S13.atomicLaw (nuisanceMass c P a)).map
    (nuisanceRecord c P)).withDensity fun n => ENNReal.ofReal (recordCut c m n)

/-- Local limit of the scaled completion masses. Only the row numbers enter the limit. -/
def NuisanceLimit (c : FiniteChartCode) : Prop :=
  ∀ m : ℕ, ∃ K : RowNumbers c → Measure (NuisanceRecord c),
    (∀ y, K y univ ≠ 0) ∧
    (∀ (y : ℕ → RowNumbers c) (y₀ : RowNumbers c), Tendsto y atTop (𝓝 y₀) →
      S03.WeakLimit (fun j => K (y j)) (K y₀)) ∧
    ∀ (P : ℕ → ℝ) (a : ℕ → BlockAtoms c) (y : RowNumbers c),
      (∀ j, 1 < P j) → Tendsto P atTop atTop → (∀ j, a j ∈ supported c) →
      Tendsto (fun j => discrepancySize c (P j) (a j)) atTop (𝓝 0) →
      Tendsto (fun j => rowsOf c (P j) (a j)) atTop (𝓝 y) →
      S03.WeakLimit (fun j => scaledNuisance c m (P j) (a j)) (K y)

/-- Scaled mass of the completions whose sweep number i is short. -/
def shortTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (i : Fin c.key.schema.sweeps) (δ : ℝ) : ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c,
    if ((n.2.2 i).length : ℝ) < δ * F05.peelingTime P then nuisanceMass c P a n else 0

/-- On average over the blocks, short nuisance durations carry little scaled mass. -/
def ShortMass (c : FiniteChartCode) : Prop :=
  ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val → ∀ ε : ℝ, 0 < ε →
    ∃ δ P₀ : ℝ, 0 < δ ∧ ∀ P ≥ P₀, 1 < P →
      (Measure.pi fun b => referenceBlockLaw c b P)
        {a | ENNReal.ofReal ε ≤ shortTotal c P a i δ} ≤ ENNReal.ofReal ε

/-- The scaled normalizer stays away from zero for bounded rows. -/
def LowerMass (c : FiniteChartCode) : Prop :=
  ∀ B : ℝ, ∃ κ P₀ : ℝ, 0 < κ ∧ ∀ P ≥ P₀, 1 < P → ∀ a ∈ supported c,
    (∀ b i, |rowsOf c P a b i| ≤ B) → discrepancySize c P a ≤ κ →
    ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n

theorem peelingTime_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos hP
  have : 0 < P := by linarith
  unfold F05.peelingTime
  positivity

theorem completionScale_ne_zero (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) :
    completionScale c P ≠ 0 := by
  have h1 := peelingTime_pos hP
  have h2 : 0 < P := by linarith
  have h3 := Real.sqrt_pos.2 h2
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem nuisanceRecord_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable (nuisanceRecord c P) := measurable_of_countable _

theorem recordCut_continuous (c : FiniteChartCode) (m : ℕ) : Continuous (recordCut c m) := by
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases h : c.sweepRetained i.val
  · simp only [h, ite_true]; exact continuous_const
  · simp only [h, ite_false]
    exact (timeCut_continuous m).comp ((continuous_apply i).comp continuous_snd.snd).fst

theorem recordCut_mem (c : FiniteChartCode) (m : ℕ) (n : NuisanceRecord c) :
    recordCut c m n ∈ Icc (0:ℝ) 1 := by
  have h : ∀ i : Fin c.key.schema.sweeps,
      (if c.sweepRetained i.val then (1:ℝ) else timeCut m (n.2.2 i).1) ∈ Icc (0:ℝ) 1 := by
    intro i; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact timeCut_mem m _
  exact ⟨Finset.prod_nonneg fun i _ => (h i).1, Finset.prod_le_one₀ (fun i _ => (h i).1)
    fun i _ => (h i).2⟩

/-- Integration against the scaled completion mass. -/
theorem scaled_integral (c : FiniteChartCode) (m : ℕ) (P : ℝ) (a : BlockAtoms c)
    (g : NuisanceRecord c → ℝ) (hg : Measurable g) :
    ∫ n, g n ∂scaledNuisance c m P a = (completionScale c P).toReal *
      ∫ n, recordCut c m (nuisanceRecord c P n) * g (nuisanceRecord c P n)
        ∂S13.atomicLaw (nuisanceMass c P a) := by
  have hcut := (recordCut_continuous c m).measurable
  rw [scaledNuisance, integral_withDensity_eq_integral_toReal_smul hcut.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_map (f := fun n => (ENNReal.ofReal (recordCut c m n)).toReal • g n)
      (nuisanceRecord_measurable c P).aemeasurable
      ((hcut.ennreal_ofReal.ennreal_toReal.smul hg).aestronglyMeasurable),
    integral_smul_measure, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (recordCut_mem c m _).1]

end CriticalFK.P1298
