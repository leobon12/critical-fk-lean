import CriticalFK.P1429Expand
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The limit kernel of all sweeps given the integers, and the convergence of the sweep means. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1429
open I01 P1298

def firstReal (c : FiniteChartCode) (y : Fin c.firsts → ℝ) (q : S12.CoordinateKey) : ℝ :=
  if h : ∃ i : Fin c.firsts, c.key.schema.first[i] = q then y h.choose else 0

def endsReal (c : FiniteChartCode) (y : Fin c.firsts → ℝ) (i : Fin c.key.schema.sweeps) :
    ℝ × ℝ := (firstReal c y (.sweepLeft i), firstReal c y (.sweepRight i))

theorem firstReal_continuous (c : FiniteChartCode) (q : S12.CoordinateKey) :
    Continuous fun y => firstReal c y q := by
  unfold firstReal
  by_cases h : ∃ i : Fin c.firsts, c.key.schema.first[i] = q
  · simp only [h, dite_true]; exact continuous_apply _
  · simp only [h, dite_false]; exact continuous_const

theorem endsReal_continuous (c : FiniteChartCode) (i : Fin c.key.schema.sweeps) :
    Continuous fun y => endsReal c y i :=
  (firstReal_continuous c _).prodMk (firstReal_continuous c _)

theorem firstReal_div (c : FiniteChartCode) (P : ℝ) (Y : Fin c.firsts → ℤ)
    (q : S12.CoordinateKey) :
    firstReal c (fun i => (Y i : ℝ) / P) q = (firstValue c Y q : ℝ) / P := by
  unfold firstReal firstValue
  split_ifs <;> simp

theorem ends_scaled (c : FiniteChartCode) (P : ℝ) (Y : Fin c.firsts → ℤ)
    (i : Fin c.key.schema.sweeps) :
    S12.scaledEndpoint P (ends c Y i) = endsReal c (fun i => (Y i : ℝ) / P) i :=
  Prod.ext (firstReal_div c P Y _).symm (firstReal_div c P Y _).symm

variable {c : FiniteChartCode} {m : ℕ} {κ : ℝ × ℝ → Measure (ℝ × S12.SidePath)}

def limitLayer (c : FiniteChartCode) (κ : ℝ × ℝ → Measure (ℝ × S12.SidePath))
    (y : Fin c.firsts → ℝ) (i : Fin c.key.schema.sweeps) : Measure (ℝ × S12.SidePath) :=
  if c.sweepRetained i.val then Measure.dirac nilPoint else κ (endsReal c y i)

theorem weak_const {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : S03.WeakLimit (fun _ => μ) μ :=
  ⟨fun _ => inferInstance, inferInstance, fun _ => tendsto_const_nhds⟩

theorem limitLayer_ne (hκ : IsSweepLimit m κ) (y) (i) : limitLayer c κ y i univ ≠ 0 := by
  unfold limitLayer
  split_ifs
  · simp
  · exact hκ.1 _

theorem limitLayer_weak (hκ : IsSweepLimit m κ) (y : ℕ → Fin c.firsts → ℝ)
    (y₀ : Fin c.firsts → ℝ) (hy : Tendsto y atTop (𝓝 y₀)) (i) :
    S03.WeakLimit (fun j => limitLayer c κ (y j) i) (limitLayer c κ y₀ i) := by
  unfold limitLayer
  by_cases hi : c.sweepRetained i.val
  · simp only [hi, ite_true]; exact weak_const _
  · simp only [hi, ite_false]
    exact hκ.2.1 _ _ (((endsReal_continuous c i).tendsto y₀).comp hy)

theorem layer_weak (hκ : IsSweepLimit m κ) (P : ℕ → ℝ) (Y : ℕ → Fin c.firsts → ℤ)
    (y₀ : Fin c.firsts → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hy : Tendsto (fun j i => (Y j i : ℝ) / P j) atTop (𝓝 y₀)) (i) :
    S03.WeakLimit (fun j => layer c m (P j) (Y j) i) (limitLayer c κ y₀ i) := by
  unfold limitLayer
  by_cases hi : c.sweepRetained i.val
  · simp only [hi, ite_true, layer_retained c m _ _ i hi]; exact weak_const _
  · simp only [hi, ite_false, layer_free c m _ _ i hi]
    refine hκ.2.2 P _ _ hP1 hP ?_
    simp only [ends_scaled]
    exact ((endsReal_continuous c i).tendsto y₀).comp hy

/-- The limit law of the sweeps, as a kernel of the coordinates. -/
def sweepKernel (c : FiniteChartCode) (hκ : IsSweepLimit m κ) : Kernel (Coord c) (Sweeps c) where
  toFun u := Measure.pi (limitLayer c κ u.2)
  measurable' := weak_measurable _ fun _ u₀ hu => weak_pi _ _
    (limitLayer_weak hκ _ _ ((continuous_snd.tendsto u₀).comp hu)) (limitLayer_ne hκ _)

theorem sweepKernel_apply (hκ : IsSweepLimit m κ) (u : Coord c) :
    sweepKernel c hκ u = Measure.pi (limitLayer c κ u.2) := rfl

theorem sweepKernel_weak (hκ : IsSweepLimit m κ) (u : ℕ → Coord c) (u₀ : Coord c)
    (hu : Tendsto u atTop (𝓝 u₀)) :
    S03.WeakLimit (fun j => sweepKernel c hκ (u j)) (sweepKernel c hκ u₀) :=
  weak_pi _ _ (limitLayer_weak hκ _ _ ((continuous_snd.tendsto u₀).comp hu))
    (limitLayer_ne hκ _)

theorem sweepKernel_ne (hκ : IsSweepLimit m κ) (u : Coord c) : sweepKernel c hκ u univ ≠ 0 := by
  have hf : ∀ i, IsFiniteMeasure (limitLayer c κ u.2 i) := fun i =>
    (limitLayer_weak hκ (fun _ => u.2) u.2 tendsto_const_nhds i).2.1
  rw [sweepKernel_apply, Measure.pi_univ]
  exact Finset.prod_ne_zero_iff.2 fun i _ => limitLayer_ne hκ _ i

/-- A product of layers of mass at most D has mass at most D^n. -/
theorem pi_bound {n : ℕ} {X : Type} [MeasurableSpace X] (μ : Fin n → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] {D : ℝ} (hD : 0 ≤ D) (h : ∀ i, μ i univ ≤ ENNReal.ofReal D) :
    Measure.pi μ univ ≤ ENNReal.ofReal (D ^ n) := by
  rw [Measure.pi_univ, ENNReal.ofReal_pow hD]
  exact (Finset.prod_le_prod fun i _ => h i).trans (by simp)

theorem layer_mass (P : ℝ) {D : ℝ} (hD : 1 ≤ D)
    (hB : ∀ z, sweepLayer m P z univ ≤ ENNReal.ofReal D) (Y) (i) :
    layer c m P Y i univ ≤ ENNReal.ofReal D := by
  by_cases hi : c.sweepRetained i.val
  · rw [layer_retained c m P Y i hi, measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hD
  · rw [layer_free c m P Y i hi]; exact hB _

theorem limitLayer_mass {D : ℝ} (hD : 1 ≤ D) (hB : ∀ ζ, κ ζ univ ≤ ENNReal.ofReal D) (y) (i) :
    limitLayer c κ y i univ ≤ ENNReal.ofReal D := by
  unfold limitLayer
  split_ifs
  · rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hD
  · exact hB _

theorem mean_bound {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf : ∀ x, |f x| ≤ A) (hμ : μ univ ≤ ENNReal.ofReal D) : |∫ x, f x ∂μ| ≤ A * D := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := A) (ae_of_all _ hf)).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hD hμ) hA

/-- The test g read through the record map. -/
def pulled (c : FiniteChartCode) (g : NuisanceRecord c →ᵇ ℝ) : Coord c × Sweeps c →ᵇ ℝ :=
  g.compContinuous ⟨join c, join_continuous c⟩

def limitMean (hκ : IsSweepLimit m κ) (g : NuisanceRecord c →ᵇ ℝ) (u : Coord c) : ℝ :=
  ∫ s, g (join c (u, s)) ∂sweepKernel c hκ u

theorem limitMean_continuous (hκ : IsSweepLimit m κ) (g : NuisanceRecord c →ᵇ ℝ) :
    Continuous (limitMean hκ g) :=
  continuous_iff_seqContinuous.2 fun u u₀ hu =>
    moving_limit _ _ (sweepKernel_weak hκ u u₀ hu) (sweepKernel_ne hκ u₀) u u₀ hu (pulled c g)

theorem layers_limit (hκ : IsSweepLimit m κ) (g : NuisanceRecord c →ᵇ ℝ) (P : ℕ → ℝ)
    (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) (e : ℕ → Free c → ℤ)
    (Y : ℕ → Fin c.firsts → ℤ) (u : Coord c)
    (h1 : Tendsto (fun j i => (e j i : ℝ) / Real.sqrt (P j)) atTop (𝓝 u.1))
    (h2 : Tendsto (fun j i => (Y j i : ℝ) / P j) atTop (𝓝 u.2)) :
    Tendsto (fun j => ∫ s, g (join c (coord c (P j) (e j) (Y j), s))
      ∂Measure.pi (layer c m (P j) (Y j))) atTop (𝓝 (limitMean hκ g u)) :=
  moving_limit _ _ (weak_pi _ _ (layer_weak hκ P Y u.2 hP1 hP h2) (limitLayer_ne hκ _))
    (sweepKernel_ne hκ u) _ u (h1.prodMk_nhds h2) (pulled c g)

end CriticalFK.P1429
