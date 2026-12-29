import CriticalFK.P1405Gauss
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1429
import CriticalFK.P1298Ratio
import CriticalFK.P1299Defs

/-! In the local limit of the completion stage the nuisance discrepancies are standard Gaussian,
independent of everything else; so the test of `P1299.Gap4` has limit zero. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1405
open I01 P1298 P1429 P1299

variable {c : FiniteChartCode}

/-- Scales and nuisance discrepancies of the macro coordinates. -/
def pairOf (c : FiniteChartCode) (s : Macro) : ChartScales × (Nuis c → ℝ) :=
  (s.1, fun i => s.2 i.1.val)

theorem pairOf_continuous (c : FiniteChartCode) : Continuous (pairOf c) :=
  continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)

theorem stdRatio_continuous {ι : Type} [Fintype ι] (h : ι → ℝ) :
    Continuous fun x : ι → ℝ => stdRatio h x := by unfold stdRatio; fun_prop

/-- The shifted and tilted test is bounded, since q has bounded support in the discrepancies. -/
theorem tilted_bound (h : Nuis c → ℝ) (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) (K : ℝ)
    (hq : ∀ p : ChartScales × (Nuis c → ℝ), (∃ i, K < |p.2 i|) → q p = 0) :
    ∃ B, 0 ≤ B ∧ ∀ p : ChartScales × (Nuis c → ℝ), |q (p.1, p.2 + h) * stdRatio h p.2| ≤ B := by
  let L : ℝ := K + ∑ i, |h i|
  refine ⟨‖q‖ * Real.exp (∑ i, L * |h i|), by positivity, fun p => ?_⟩
  by_cases hp : ∃ i, K < |(p.2 + h) i|
  · rw [hq _ hp, zero_mul, abs_zero]; positivity
  · push Not at hp
    have h0 : ∀ i, |p.2 i| ≤ L := fun i => by
      have h1 : |p.2 i| ≤ |(p.2 + h) i| + |h i| := by
        have := abs_sub ((p.2 + h) i) (h i)
        simpa using this
      have h2 := Finset.single_le_sum (f := fun i => |h i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      have h2' : |h i| ≤ ∑ i, |h i| := h2
      have h3 := hp i
      simp only [L]; linarith
    rw [abs_mul, abs_of_pos (show 0 < stdRatio h p.2 from Real.exp_pos _)]
    exact mul_le_mul (q.norm_coe_le_norm _) (stdRatio_le h0) (Real.exp_pos _).le (norm_nonneg _)

/-- q minus its shifted and tilted copy. -/
def diffTest (h : Nuis c → ℝ) (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) (K : ℝ)
    (hq : ∀ p : ChartScales × (Nuis c → ℝ), (∃ i, K < |p.2 i|) → q p = 0) :
    (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => q p - q (p.1, p.2 + h) * stdRatio h p.2)
    (q.continuous.sub ((q.continuous.comp (continuous_fst.prodMk
      (continuous_snd.add continuous_const))).mul ((stdRatio_continuous h).comp continuous_snd)))
    (‖q‖ + (tilted_bound h q K hq).choose) fun p =>
      (norm_sub_le _ _).trans (add_le_add (q.norm_coe_le_norm _)
        ((tilted_bound h q K hq).choose_spec.2 p))

theorem nuisance_limit' (c : FiniteChartCode) (hc : c.Separable) : NuisanceLimit c :=
  nuisance_limit P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc

/-- A record test, read at fixed block parameters. -/
def atParams (x : Fin c.blocks → BlockParameter)
    (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) : NuisanceRecord c →ᵇ ℝ :=
  q.compContinuous ⟨fun n => pairOf c (joinMacro c x n), (pairOf_continuous c).comp
    ((joinMacro_continuous c).comp (Continuous.prodMk_right x))⟩

theorem atParams_join (x : Fin c.blocks → BlockParameter)
    (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) (u : Coord c) (s : Sweeps c) :
    atParams x q (P1429.join c (u, s)) =
      q ((joinMacro c x (P1429.join c ((0, u.2), s))).1, u.1) := by
  change q (pairOf c (joinMacro c x (P1429.join c (u, s)))) = _
  congr 1
  refine Prod.ext rfl (funext fun i => ?_)
  have h1 : i.1.val < c.key.schema.chunks := i.1.isLt
  have h2 : ¬ c.chunkRetained i.1 := i.2
  simp only [pairOf, joinMacro, P1429.join, h1, dite_true, Fin.eta, h2, dite_false]

/-- The limiting means of the test cancel exactly. -/
theorem limit_cancel {m : ℕ} {κ : ℝ × ℝ → Measure (ℝ × S12.SidePath)} (hκ : IsSweepLimit m κ)
    {E : ℝ} (hE : 0 ≤ E) (hQ : ∀ u, sweepKernel c hκ u univ ≤ ENNReal.ofReal E)
    (h : Nuis c → ℝ) (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) (K : ℝ)
    (hq : ∀ p : ChartScales × (Nuis c → ℝ), (∃ i, K < |p.2 i|) → q p = 0)
    (x : Fin c.blocks → BlockParameter) {r : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ))
    (hL : Function.Injective L) (a : Fin c.firsts → ℝ) :
    ∫ u, limitMean hκ (atParams x (diffTest h q K hq)) u ∂P1428.nu (Free c) L a = 0 := by
  have hfin : ∀ u, IsFiniteMeasure (sweepKernel c hκ u) := fun u =>
    ⟨(hQ u).trans_lt ENNReal.ofReal_lt_top⟩
  have := P1428.nu_finite (ι := Free c) L hL a
  let φ : Coord c → ℝ := limitMean hκ (atParams x q)
  let g := atParams x (diffTest h q K hq)
  have hφ : Continuous φ := limitMean_continuous hκ _
  have hb : ∀ (f : NuisanceRecord c →ᵇ ℝ),
      Integrable (limitMean hκ f) (P1428.nu (Free c) L a) := fun f =>
    Integrable.of_bound (limitMean_continuous hκ f).measurable.aestronglyMeasurable (‖f‖ * E)
      (ae_of_all _ fun u => mean_bound _ _ (norm_nonneg _) hE (fun s => f.norm_coe_le_norm _) (hQ u))
  have e : ∀ u : Coord c, limitMean hκ g u =
      φ u - φ (u.1 + h, u.2) * stdRatio h u.1 := by
    intro u
    have h1 : ∀ s, g (P1429.join c (u, s)) = atParams x q (P1429.join c (u, s)) -
        atParams x q (P1429.join c ((u.1 + h, u.2), s)) * stdRatio h u.1 := fun s => by
      simp only [g, atParams_join]; rfl
    have h2 : sweepKernel c hκ (u.1 + h, u.2) = sweepKernel c hκ u := rfl
    simp only [φ, limitMean, h1, h2]
    have hi : ∀ v : Coord c, Integrable (fun s => atParams x q (P1429.join c (v, s)))
        (sweepKernel c hκ u) := fun v =>
      bdd_int _ ((pulled c (atParams x q)).compContinuous ⟨fun s => (v, s), Continuous.prodMk_right v⟩)
    rw [integral_sub (hi u) ((hi _).mul_const _), integral_mul_const]
  have hi2 : Integrable (fun u : Coord c => φ (u.1 + h, u.2) * stdRatio h u.1)
      (P1428.nu (Free c) L a) := by
    refine ((hb (atParams x q)).sub (hb g)).congr (ae_of_all _ fun u => ?_)
    simp only [Pi.sub_apply, e, φ]; ring
  change ∫ u, limitMean hκ g u ∂_ = 0
  simp only [e]
  rw [integral_sub (hb _) hi2, sub_eq_zero]
  exact nu_shift L a h hφ

/-- **Cancellation** along supported blocks with converging parameters. -/
theorem cancel (c : FiniteChartCode) (hc : c.Separable) (h : Nuis c → ℝ)
    (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) (K : ℝ)
    (hq : ∀ p : ChartScales × (Nuis c → ℝ), (∃ i, K < |p.2 i|) → q p = 0) (m : ℕ)
    (P : ℕ → ℝ) (a : ℕ → BlockAtoms c) (x : Fin c.blocks → BlockParameter)
    (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) (ha : ∀ j, a j ∈ supported c)
    (hd : Tendsto (fun j => discrepancySize c (P j) (a j)) atTop (𝓝 0))
    (hx : Tendsto (fun j => paramsOf c (P j) (a j)) atTop (𝓝 x)) :
    Tendsto (fun j => ∫ n, diffTest h q K hq (pairOf c (joinMacro c (paramsOf c (P j) (a j)) n))
      ∂scaledNuisance c m (P j) (a j)) atTop (𝓝 0) := by
  obtain ⟨Q, hQ0, -, hQ⟩ := nuisance_limit' c hc m
  have hy : Tendsto (fun j => rowsOf c (P j) (a j)) atTop (𝓝 (rowsFrom c x)) :=
    (((rowsFrom_continuous c).tendsto x).comp hx).congr fun j => rowsFrom_params c _ _
  have hw := hQ P a _ hP1 hP ha hd hy
  let G : (Fin c.blocks → BlockParameter) × NuisanceRecord c →ᵇ ℝ :=
    (diffTest h q K hq).compContinuous
      ⟨fun z => pairOf c (joinMacro c z.1 z.2), (pairOf_continuous c).comp (joinMacro_continuous c)⟩
  let g := atParams x (diffTest h q K hq)
  have l1 := moving_limit _ _ hw (hQ0 _) _ x hx G
  have l2 : Tendsto (fun j => ∫ n, g n ∂scaledNuisance c m (P j) (a j)) atTop
      (𝓝 (∫ n, G (x, n) ∂Q (rowsFrom c x))) := hw.2.2 g
  suffices l3 : Tendsto (fun j => ∫ n, g n ∂scaledNuisance c m (P j) (a j)) atTop (𝓝 0) by
    rw [tendsto_nhds_unique l2 l3] at l1
    exact l1
  -- the lattice sum
  obtain ⟨κ, hκ'⟩ := P1426.Gap1_of m
  have hκ : IsSweepLimit m κ := hκ'
  obtain ⟨B, P₀, hB0, hB⟩ := layer_bound P1427.Gap2_of m
  set n := c.key.schema.sweeps with hn
  let D : ℝ := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hBD : ENNReal.ofReal B ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  obtain ⟨r, L, A, hL, hlat⟩ := lattice_limit (Free c) c.firsts (rowCount c) (rowMap c) (freeMap c)
    (freeMap_range c hc)
  have hmu : ∀ u, sweepKernel c hκ u univ ≤ ENNReal.ofReal (D ^ n) := by
    intro u
    have : ∀ i, IsFiniteMeasure (limitLayer c κ u.2 i) := fun i =>
      (limitLayer_weak hκ (fun _ => u.2) u.2 tendsto_const_nhds i).2.1
    exact pi_bound _ hD0 (limitLayer_mass hD
      (fun ζ => (limit_bound hκ hB hB0 ζ).trans hBD) u.2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.eventually_ge_atTop (max P₀ 2))
  have hge : ∀ j, max P₀ 2 ≤ P (j + N) := fun j => hN _ (Nat.le_add_left _ _)
  have hs := tendsto_add_atTop_nat N
  have hlm : ∀ j Y i, layer c m (P (j + N)) Y i univ ≤ ENNReal.ofReal D := fun j Y i =>
    layer_mass _ hD (fun z => (hB _ ((le_max_left _ _).trans (hge j))
      ((le_max_right _ _).trans (hge j)) z).trans hBD) Y i
  have hlf : ∀ j Y i, IsFiniteMeasure (layer c m (P (j + N)) Y i) := fun j Y i =>
    ⟨(hlm j Y i).trans_lt ENNReal.ofReal_lt_top⟩
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hl := hlat (fun j => P (j + N)) (fun j => base c (a (j + N))) (flatReal c (rowsFrom c x))
    (fun j => sweepMean c m (P (j + N)) g) (limitMean hκ g) (‖g‖ * D ^ n)
    (fun j => hP1 _) (hP.comp hs) (fun j => base_range c hc _ (ha _))
    ((base_tendsto c P a _ hP1 hP hd hy).comp hs) (limitMean_continuous hκ g)
    (fun j e Y => by
      have := hlf j Y
      exact mean_bound _ _ (norm_nonneg _) (by positivity) (fun s => g.norm_coe_le_norm _)
        (pi_bound _ hD0 (hlm j Y)))
    (fun e Y u h1 h2 => layers_limit hκ g _ (fun j => hP1 _) (hP.comp hs) e Y u h1 h2)
  rw [limit_cancel hκ (by positivity) hmu h q K hq x L hL] at hl
  refine hl.congr fun j => ?_
  rw [scaled_expand c m (hP1 _) _ (hlf j) g, scaleReal, finrank_ker]

end CriticalFK.P1405
