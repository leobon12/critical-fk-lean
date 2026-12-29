import CriticalFK.P1754Close

/-! P1754: total scaled mass of the nuisance stage with the duration cutoff, along converging blocks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

/-- L: directions of the completion fibre; A: base point of given rows. -/
structure IsFibre (c : FiniteChartCode) {r : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ))
    (A : (Fin (rowCount c) → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)) : Prop where
  inj : Function.Injective L
  rel : ∀ Y : Fin c.firsts → ℤ, ∃ t, ic Y = A (ic (rowMap c Y)) + L t
  lim : ∀ (m : ℕ) (P : ℕ → ℝ) (a : ℕ → BlockAtoms c) (y : RowNumbers c), (∀ j, 1 < P j) →
    Tendsto P atTop atTop → (∀ j, a j ∈ supported c) →
    Tendsto (fun j => discrepancySize c (P j) (a j)) atTop (𝓝 0) →
    Tendsto (fun j => rowsOf c (P j) (a j)) atTop (𝓝 y) →
    Tendsto (fun j => (scaledNuisance c m (P j) (a j)).real univ) atTop
      (𝓝 (lowMass c L m (A (flatReal c y))).toReal)

theorem fibre_exists (c : FiniteChartCode) (hc : c.Separable) :
    ∃ (r : ℕ) (L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ))
      (A : (Fin (rowCount c) → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)), IsFibre c L A := by
  obtain ⟨r, L, A, hL, hrel, hlat⟩ := lattice_limit (Free c) c.firsts (rowCount c) (rowMap c)
    (freeMap c) (freeMap_range c hc)
  refine ⟨r, L, A, hL, hrel, fun m P a y hP1 hP ha hd hy => ?_⟩
  have hκ := sweepLimit m
  obtain ⟨B, P₀, hB0, hB⟩ := layer_bound P1427.Gap2_of m
  set n := c.key.schema.sweeps with hn
  let D : ℝ := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hBD : ENNReal.ofReal B ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let g := one c
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.eventually_ge_atTop (max P₀ 2))
  have hge : ∀ j, max P₀ 2 ≤ P (j + N) := fun j => hN _ (Nat.le_add_left _ _)
  have hs := tendsto_add_atTop_nat N
  have hlm : ∀ j Y i, layer c m (P (j + N)) Y i univ ≤ ENNReal.ofReal D := fun j Y i =>
    layer_mass _ hD (fun z => (hB _ ((le_max_left _ _).trans (hge j))
      ((le_max_right _ _).trans (hge j)) z).trans hBD) Y i
  have hlf : ∀ j Y i, IsFiniteMeasure (layer c m (P (j + N)) Y i) := fun j Y i =>
    ⟨(hlm j Y i).trans_lt ENNReal.ofReal_lt_top⟩
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hl := hlat (fun j => P (j + N)) (fun j => base c (a (j + N))) (flatReal c y)
    (fun j => sweepMean c m (P (j + N)) g) (limitMean hκ g) (‖g‖ * D ^ n)
    (fun j => hP1 _) (hP.comp hs) (fun j => base_range c hc _ (ha _))
    ((base_tendsto c P a _ hP1 hP hd hy).comp hs) (limitMean_continuous hκ g)
    (fun j e Y => by
      have := hlf j Y
      exact mean_bound _ _ (norm_nonneg _) (by positivity) (fun s => g.norm_coe_le_norm _)
        (pi_bound _ hD0 (hlm j Y)))
    (fun e Y u h1 h2 => layers_limit hκ g _ (fun j => hP1 _) (hP.comp hs) e Y u h1 h2)
  rw [mean_integral c L m] at hl
  refine hl.congr fun j => ?_
  have e1 : (scaledNuisance c m (P (j + N)) (a (j + N))).real univ =
      ∫ x, g x ∂scaledNuisance c m (P (j + N)) (a (j + N)) := by
    simp only [g, one, BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one]
  rw [e1, scaled_expand c m (hP1 _) _ (hlf j) g, scaleReal, finrank_ker]

end CriticalFK.P1754
