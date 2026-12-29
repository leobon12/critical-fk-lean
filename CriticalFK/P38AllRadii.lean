import CriticalFK.P38RoundDisks
import CriticalFK.P38S43WholeAssembly
import Mathlib.Analysis.SpecificLimits.Basic

/-! The S43 integer-radius definition already implies convergence along every
sequence of radii tending to infinity. Existence of that limit remains a
separate construction problem. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem radius_rounding_ratio {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => R n / ((⌊R n⌋₊ : ℝ) + 1)) atTop (𝓝 1) := by
  have hf : Tendsto (fun n => (⌊R n⌋₊ : ℝ) / R n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hR
  have hi : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hs : Tendsto (fun n => ((⌊R n⌋₊ : ℝ) + 1) / R n) atTop (𝓝 1) := by
    simpa only [add_div, one_div, add_zero] using hf.add hi
  simpa only [inv_div, inv_one] using hs.inv₀ one_ne_zero

theorem s43_wholePlane_all_radii (h : S43.U6_1a)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (htR : Tendsto R atTop atTop)
    (νR : ℕ → ProbabilityMeasure LoopCollection)
    (hνR : ∀ n, S43.IsNestedCLE4In (S43.disk (R n)) (νR n)) :
    Tendsto νR atTop (𝓝 ν) := by
  obtain ⟨μ, hμ, htμ⟩ := hν
  have hi : Tendsto (fun n => ⌊R n⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp htR
  have hp (n : ℕ) : 0 < (⌊R n⌋₊ : ℝ) + 1 := by positivity
  have ha (n : ℕ) : 0 < R n / ((⌊R n⌋₊ : ℝ) + 1) := div_pos (hR n) (hp n)
  have ht := collection_law_tendsto_dilation (htμ.comp hi)
    (fun n => R n / ((⌊R n⌋₊ : ℝ) + 1)) ha (radius_rounding_ratio htR)
  have he : (fun n => (μ ⌊R n⌋₊).map
      (mapCollection (dilationSphere (R n / ((⌊R n⌋₊ : ℝ) + 1)) (ha n)))) = νR := by
    funext n
    exact s43_roundDisk_ratio h (hp n) (hR n) (hμ _) (hνR n)
  simpa only [Function.comp_def, he] using ht

theorem s43_wholePlane_of_candidate (h : S43.U6_1a)
    (ν : ProbabilityMeasure LoopCollection) (hν : S43.IsWholePlaneNestedCLE4 ν)
    (hs : ∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint)
    (hn : ∀ᵐ Γ ∂(ν : Measure LoopCollection), Nonempty (Occurrence Γ)) :
    S43.WholePlane :=
  s43_wholePlane_assembly ν hν (s43_wholePlane_all_radii h hν) hs hn

theorem s43_wholePlane_dilation (h : S43.U6_1a)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    (a : ℝ) (ha : 0 < a) :
    ν.map (mapCollection (dilationSphere a ha)) = ν := by
  obtain ⟨μ, hμ, htμ⟩ := hν
  have hp (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have htR : Tendsto (fun n : ℕ => a * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop ha
  have ht := s43_wholePlane_all_radii h ⟨μ, hμ, htμ⟩
    (fun n => a * ((n : ℝ) + 1)) (fun n => mul_pos ha (hp n)) htR
    (fun n => (μ n).map (mapCollection (dilationSphere a ha)))
    (fun n => s43_roundDisk_scale h (hp n) ha (hμ n))
  exact tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map (mapCollection_continuous _)).continuousAt.tendsto.comp htμ) ht

#print axioms s43_wholePlane_all_radii
#print axioms s43_wholePlane_of_candidate
#print axioms s43_wholePlane_dilation

end CriticalFK.P38
