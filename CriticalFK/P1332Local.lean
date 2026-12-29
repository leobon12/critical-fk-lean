import CriticalFK.P1332Blocks

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1332
open I01 P1297 P1298

/-- Attach the scalar nuisance record to the entire block reading. -/
def joinScalar (c : FiniteChartCode) (x : BlockReadings c) (n : NuisanceRecord c) :
    ScalarRecord c := scalarRecord c (joinMacro c (fun b => (x b).1) n, x)

theorem joinScalar_continuous (c : FiniteChartCode) :
    Continuous fun z : BlockReadings c × NuisanceRecord c => joinScalar c z.1 z.2 := by
  apply (scalarRecord_continuous c).comp
  refine Continuous.prodMk ?_ continuous_fst
  have hp : Continuous (fun z : BlockReadings c × NuisanceRecord c =>
      (fun b => (z.1 b).1)) := by fun_prop
  exact (joinMacro_continuous c).comp (hp.prodMk continuous_snd)

/-- Row coordinates of the complete block reading. -/
def readingRows (c : FiniteChartCode) (x : BlockReadings c) : RowNumbers c :=
  rowsFrom c (fun b => (x b).1)

theorem readingRows_continuous (c : FiniteChartCode) : Continuous (readingRows c) :=
  (rowsFrom_continuous c).comp (continuous_pi fun b => (continuous_apply b).fst)

/-- The localized ratio expressed with the unnormalized scaled nuisance mass. -/
def scalarRatio (c : FiniteChartCode) (m : ℕ) (P : ℝ) (a : BlockAtoms c)
    (x : BlockReadings c) (f : ScalarRecord c →ᵇ ℝ) : ℝ :=
  (∫ n, f (joinScalar c x n) ∂scaledNuisance c m P a) /
    ∫ _n, (1:ℝ) ∂scaledNuisance c m P a

/-- Exact identification on supported atoms. Both numerator and denominator use
one and the same endpoint-weighted mass. -/
theorem scalarRatio_exact (c : FiniteChartCode) (hc : c.Separable) (m : ℕ) (P : ℝ)
    (hP : 1 < P) (r : (b : Fin c.blocks) → LocalReading c b)
    (t : BlockAtoms c × (Fin c.blocks → BlockSeeds)) (ht : t.1 ∈ supported c)
    (f : ScalarRecord c →ᵇ ℝ) :
    (∫ n, f (scalarRecord c (recordOf c P r ((t.1,n),t.2))) *
      durationCut c m (macroOf c P (t.1,n)) ∂nuisanceLaw c P t.1) /
        kernelMean c P t.1 (durationCut c m) =
      scalarRatio c m P t.1 (blockRead c P r t) f := by
  let F : Macro →ᵇ ℝ := f.compContinuous
    ⟨fun s => scalarRecord c (s, blockRead c P r t),
      (scalarRecord_continuous c).comp (Continuous.prodMk_left _)⟩
  exact ratio_scaled c hc m P hP t.1 ht F

/-- The local mass limit supplies a continuous ratio for tests reading ALL block
payloads. In particular the conclusion is stronger than a macro-only ratio. -/
theorem scalarRatio_limit (c : FiniteChartCode) (h : NuisanceLimit c)
    (m : ℕ) (f : ScalarRecord c →ᵇ ℝ) :
    ∃ r : BlockReadings c → ℝ, Continuous r ∧
      ∀ (P : ℕ → ℝ) (a : ℕ → BlockAtoms c) (x : ℕ → BlockReadings c) (x₀ : BlockReadings c),
        (∀ j, 1 < P j) → Tendsto P atTop atTop → (∀ j, a j ∈ supported c) →
        Tendsto (fun j => discrepancySize c (P j) (a j)) atTop (𝓝 0) →
        (∀ j, readingRows c (x j) = rowsOf c (P j) (a j)) →
        Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun j => scalarRatio c m (P j) (a j) (x j) f) atTop (𝓝 (r x₀)) := by
  obtain ⟨K, hK0, hKc, hK⟩ := h m
  let G : BlockReadings c × NuisanceRecord c →ᵇ ℝ :=
    f.compContinuous ⟨_, joinScalar_continuous c⟩
  have hfin : ∀ y, IsFiniteMeasure (K y) :=
    fun y => (hKc (fun _ => y) y tendsto_const_nhds).2.1
  have hmass : ∀ y, ∫ _n, (1:ℝ) ∂K y ≠ 0 := by
    intro y
    have := hfin y
    rw [integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ne_zero.2 ⟨hK0 y, measure_ne_top _ _⟩
  have hone : ∀ {μ : ℕ → Measure (NuisanceRecord c)} {ν : Measure (NuisanceRecord c)},
      S03.WeakLimit μ ν → Tendsto (fun j => ∫ _n, (1:ℝ) ∂μ j) atTop (𝓝 (∫ _n, (1:ℝ) ∂ν)) :=
    fun hw => hw.2.2 (BoundedContinuousFunction.const _ 1)
  refine ⟨fun x => (∫ n, G (x,n) ∂K (readingRows c x)) / ∫ _n, (1:ℝ) ∂K (readingRows c x), ?_, ?_⟩
  · refine continuous_iff_seqContinuous.2 fun x x₀ hx => ?_
    have hw := hKc _ _ (((readingRows_continuous c).tendsto x₀).comp hx)
    exact (moving_limit _ _ hw (hK0 _) x x₀ hx G).div (hone hw) (hmass _)
  · intro P a x x₀ hP1 hP ha hd hr hx
    have hy : Tendsto (fun j => rowsOf c (P j) (a j)) atTop (𝓝 (readingRows c x₀)) :=
      (((readingRows_continuous c).tendsto x₀).comp hx).congr hr
    have hw := hK P a _ hP1 hP ha hd hy
    exact (moving_limit _ _ hw (hK0 _) x x₀ hx G).div (hone hw) (hmass _)

end CriticalFK.P1332
