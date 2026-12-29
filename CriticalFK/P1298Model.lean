import CriticalFK.P563Plan
import CriticalFK.P562Records
import CriticalFK.P1298Kernel

/-! The completion kernel of the raw keys: parameters, discrepancies, duration cutoffs, and
the disintegration of the finite completed record law over the independent blocks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298
open I01

/-- The shared macro coordinates (S,Z). -/
abbrev Macro := ChartScales × (ℕ → ℝ)

/-- A trapezoid: 0 outside (1/(m+1), 2(m+1)), and tending to 1 at every positive time. -/
def timeCut (m : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (((m : ℝ) + 1) * t - 1)) * max 0 (min 1 (2 - t / ((m : ℝ) + 1)))

/-- Cutoff in the durations of the nuisance sweeps only. -/
def durationCut (c : FiniteChartCode) (m : ℕ) (s : Macro) : ℝ :=
  ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then 1 else timeCut m (s.1.2.1 i.val)

/-- (S_P,Z_P) of a raw key. -/
def macroOf (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : Macro :=
  (keyScales c P k, keyNuisance c P k)

/-- All block parameters S_b. -/
def paramsOf (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) : Fin c.blocks → BlockParameter :=
  fun b => blockParameter (a b) P

/-- Total chunk discrepancy of the retained blocks at the perimeter scale. -/
def discrepancySize (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) : ℝ :=
  ∑ b, ∑ i, |(rawDiscrepancy (a b).1.1 i : ℝ)| / |P|

/-- Block atoms whose integers lie in the exact local fibre. -/
def supported (c : FiniteChartCode) : Set (BlockAtoms c) :=
  {a | ∀ b, (a b).1.2 ∈ localReferenceFiber (compiledProgram c).compile b
    (compiledLayout c b) (a b).1.1}

/-- Conditional mean of a macro reading given the blocks. -/
def kernelMean (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (g : Macro → ℝ) : ℝ :=
  ∫ n, g (macroOf c P (a, n)) ∂nuisanceLaw c P a

theorem timeCut_continuous (m : ℕ) : Continuous (timeCut m) := by unfold timeCut; fun_prop

theorem timeCut_mem (m : ℕ) (t : ℝ) : timeCut m t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (le_max_left _ _) (le_max_left _ _),
    (mul_le_of_le_one_right (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))).trans
      (max_le zero_le_one (min_le_left _ _))⟩

theorem timeCut_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m => timeCut m t) atTop (𝓝 1) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / t)
  obtain ⟨n', hn'⟩ := exists_nat_ge t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop n'] with m h1 h2
  have h1' : (n : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (n' : ℝ) ≤ m := by exact_mod_cast h2
  have h3 : 2 ≤ m * t := (div_le_iff₀ ht).1 (hn.trans h1')
  have h4 : t / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h5 : (1:ℝ) ≤ ((m:ℝ)+1) * t - 1 := by nlinarith
  rw [timeCut, min_eq_left h5, min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]

theorem durationCut_continuous (c : FiniteChartCode) (m : ℕ) : Continuous (durationCut c m) := by
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases h : c.sweepRetained i.val
  · simp only [h, ite_true]; exact continuous_const
  · simp only [h, ite_false]
    exact (timeCut_continuous m).comp
      ((continuous_apply i.val).comp continuous_fst.snd.fst)

theorem durationCut_mem (c : FiniteChartCode) (m : ℕ) (s : Macro) :
    durationCut c m s ∈ Icc (0:ℝ) 1 := by
  have h : ∀ i : Fin c.key.schema.sweeps,
      (if c.sweepRetained i.val then 1 else timeCut m (s.1.2.1 i.val)) ∈ Icc (0:ℝ) 1 := fun i => by
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact timeCut_mem _ _
  exact ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one₀ (fun i _ => (h i).1) fun i _ => (h i).2⟩

theorem durationCut_tendsto (c : FiniteChartCode) (s : Macro)
    (h : ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val → 0 < s.1.2.1 i.val) :
    Tendsto (fun m => durationCut c m s) atTop (𝓝 1) := by
  have : (1:ℝ) = ∏ _i : Fin c.key.schema.sweeps, (1:ℝ) := by simp
  rw [this]
  refine tendsto_finsetProd _ fun i _ => ?_
  by_cases hi : c.sweepRetained i.val
  · simp only [hi, ite_true]; exact tendsto_const_nhds
  · simp only [hi, ite_false]; exact timeCut_tendsto (h i hi)

theorem discrepancySize_nonneg (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) :
    0 ≤ discrepancySize c P a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The independent blocks with their private tapes. -/
def blockTapeLaw (c : FiniteChartCode) (P : ℝ) :
    Measure (BlockAtoms c × (Fin c.blocks → BlockSeeds)) :=
  (Measure.pi fun b => referenceBlockLaw c b P).prod (Measure.pi fun _ => blockSeedsLaw)

theorem blockLaw_probability (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    IsProbabilityMeasure (referenceBlockLaw c b P) :=
  I01.D7_14_actual_of S13.reference_probability c b P

instance blockTapeLaw_probability (c : FiniteChartCode) (P : ℝ) :
    IsProbabilityMeasure (blockTapeLaw c P) := by
  have := fun b => blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  unfold blockTapeLaw; infer_instance

/-- Parameters and payloads, all blocks. -/
def blocksOf (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (t : BlockAtoms c × (Fin c.blocks → BlockSeeds)) :
    (Fin c.blocks → BlockParameter) × (Fin c.blocks → BlockPayload) :=
  (paramsOf c P t.1, fun b => blockPayload (t.1 b) (t.2 b) P (r b))

def recordParams {c : FiniteChartCode} (e : ChartRecord c) : Fin c.blocks → BlockParameter :=
  fun b => (e.2 b).1
def recordPayloads {c : FiniteChartCode} (e : ChartRecord c) : Fin c.blocks → BlockPayload :=
  fun b => (e.2 b).2

theorem recordParams_continuous (c : FiniteChartCode) :
    Continuous (recordParams (c := c)) :=
  continuous_pi fun b => ((continuous_apply b).comp continuous_snd).fst
theorem recordPayloads_continuous (c : FiniteChartCode) :
    Continuous (recordPayloads (c := c)) :=
  continuous_pi fun b => ((continuous_apply b).comp continuous_snd).snd


end CriticalFK.P1298
