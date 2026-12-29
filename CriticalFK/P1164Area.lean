import CriticalFK.P1161Area
import CriticalFK.P594Pair
import CriticalFK.P70Units

/-! P1164: total tree area distinguishes the free and exact-size sources. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1164
open I01

/-- Normalizing and restricting the finite weighted source preserve its null sets.
This also covers an exact-size law whose normalizing mass is zero. -/
theorem exact_ac_pair (n : ℕ) {P : ℝ} (hP : 0 < P) :
    exactPalmLaw n P ≪ pairLaw P := by
  have hfin : (∫⁻ x, palmWeight P x ∂palmSource) ≠ ⊤ := by
    rw [P659.palmWeight_mass P505.ring_law]
    exact (P659.codeIntensity_finite P505.ring_law hP).ne
  unfold exactPalmLaw pairLaw S15.weightedPrototype
  apply Measure.AbsolutelyContinuous.smul_left
  apply Measure.AbsolutelyContinuous.smul_right _ (ENNReal.inv_ne_zero.mpr hfin)
  rw [← P594.palmSource_restrict, ← restrict_withDensity (P594.measurableSet_size n)]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- The Gaussian height measure class has no mass at height zero. -/
theorem free_height_ne_zero (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (hx : IsRawChartExtraction x) : ∀ᵐ ω ∂x.primary.law, x.height ω ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ z ∂pairContinuumClass, z.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae ((gaussianReal 0 1).ae_ne 0)
  exact ae_of_ae_map (hx.1.2.1.prodMk hx.1.2.2.1).aemeasurable
    (hx.1.2.2.2.1.ae_le h)

theorem free_total_ne_one (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (hx : IsRawChartExtraction x) :
    ∀ᵐ ω ∂x.primary.law, P594.total (x.primary.limit ω).tree ≠ 1 := by
  filter_upwards [P1161.area_split Ω x hx, free_height_ne_zero Ω x hx] with ω ha hh
  rw [P594.total_eq ha]
  intro h
  have hzero : 2 * x.height ω = 0 := Real.exp_injective (h.trans Real.exp_zero.symm)
  exact hh (by linarith)

/-- The central ring disappears in the area unit also under the exact-size law.
The finite identities are transferred by absolute continuity, before taking limits. -/
theorem unit_area_split (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsUnitChartExtraction n x) :
    ∀ᵐ ω ∂x.primary.law, ENNReal.ofReal (Real.exp (2 * x.height ω)) =
      (x.primary.limit ω).area [] + (x.primary.limit ω).area [0] := by
  obtain ⟨⟨hn, hseq, hlaw, hD, -, -, -, -, hlab, -⟩,
    -, -, -, -, -, -, hsp, -⟩ := hx
  have hscale : Tendsto x.primary.scale atTop atTop := by
    rw [hseq]
    exact (tendsto_atTop_mono (fun k => le_max_right (2 : ℝ) (S03.B (k + 1)))
      (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))).comp hn
  have hpos (j : ℕ) : 0 < x.primary.scale j := by
    rw [hseq]; exact unitScale_pos _
  have pull : ∀ {q : PalmSample → Prop}, (∀ P, ∀ᵐ z ∂pairLaw P, q z) →
      ∀ᵐ ω ∂x.primary.law, ∀ j, q (x.primary.finite j ω) := fun h => ae_all_iff.2 fun j => by
    have h1 := (exact_ac_pair (n j) (hpos j)).ae_le (h (x.primary.scale j))
    rw [← (hlaw j).2] at h1
    exact ae_of_ae_map (hlaw j).1.aemeasurable h1
  filter_upwards [hlab, hsp, hD.2.2.1, pull P1161.sphere_split, pull P1161.window_perimeters,
    pull (P505.pairLaw_cut P505.ring_law)] with ω hlab hsp hroot hsplit hwin hcut
  have harea := hsp.2.2.2.2.2.2.2
  obtain ⟨⟨root, hrt⟩, -, -⟩ := hroot
  set u : ℕ → ℝ := fun j => pairAreaUnit (x.primary.scale j) with hu
  have hblue : Tendsto (fun j => (palmBlue (x.primary.finite j ω) : ℝ) / x.primary.scale j) atTop
      (𝓝 ((x.primary.limit ω).perimeter [])) := by
    refine P874.length_limit hscale hrt (hlab []).2.2.2 (.of_forall fun j c hc => ?_)
    obtain ⟨pair, hp⟩ := hcut j
    have h1 : finiteCaller (x.primary.finite j ω) [] =
        some (freshCaller (x.primary.finite j ω).2.1 pair.1 true) := by simp [finiteCaller, hp]
    obtain rfl := Option.some.inj (h1.symm.trans hc)
    rw [← (P874.central_split _ hp).2.1]
    rfl
  have hring : Tendsto (fun j => u j * ((palmBlue (x.primary.finite j ω) +
      palmRed (x.primary.finite j ω) : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 := ((P1161.unit_small.comp hscale).mul hblue).const_mul 3
    rw [zero_mul, mul_zero] at h1
    refine squeeze_zero (fun j => mul_nonneg (P1161.unit_nonneg _) (Nat.cast_nonneg _))
      (fun j => ?_) h1
    have h2 : ((palmBlue (x.primary.finite j ω) + palmRed (x.primary.finite j ω) : ℕ) : ℝ) ≤
        3 * palmBlue (x.primary.finite j ω) := by
      exact_mod_cast (by have := hwin j; omega :
        palmBlue (x.primary.finite j ω) + palmRed (x.primary.finite j ω) ≤
          3 * palmBlue (x.primary.finite j ω))
    have h3 := (hpos j).ne'
    calc _ ≤ u j * (3 * palmBlue (x.primary.finite j ω)) :=
          mul_le_mul_of_nonneg_left h2 (P1161.unit_nonneg _)
      _ = _ := by simp only [Function.comp, hu]; field_simp
  have hdisk : ∀ a, Tendsto (fun j => ENNReal.ofReal (u j *
      (P594.diskSize a (x.primary.finite j ω) : ℝ))) atTop (𝓝 ((x.primary.limit ω).area a)) := by
    intro a
    rw [P594.limit_area]
    exact ((P594.continuous_nodeArea.tendsto _).comp (hlab a).2.2.2).congr fun j =>
      P594.finite_nodeArea _ _ _ _
  have hsum := (ENNReal.continuous_ofReal.tendsto _).comp (harea.sub hring)
  rw [sub_zero] at hsum
  refine tendsto_nhds_unique (hsum.congr fun j => ?_) ((hdisk []).add (hdisk [0]))
  have h1 := hsplit j
  have h2 : ((P594.diskSize [] (x.primary.finite j ω) : ℝ) +
      P594.diskSize [0] (x.primary.finite j ω)) +
        ((palmBlue (x.primary.finite j ω) + palmRed (x.primary.finite j ω) : ℕ) : ℝ) =
      2 * ((x.primary.finite j ω).1 + 1) := by exact_mod_cast h1
  rw [← ENNReal.ofReal_add (mul_nonneg (P1161.unit_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (P1161.unit_nonneg _) (Nat.cast_nonneg _))]
  simp only [Function.comp]
  congr 1
  rw [← h2]
  simp only [hu]
  ring

theorem unit_total_one (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsUnitChartExtraction n x) :
    ∀ᵐ ω ∂x.primary.law, P594.total (x.primary.limit ω).tree = 1 := by
  filter_upwards [unit_area_split n Ω x hx, hx.2.2.2.2.1] with ω ha hh
  rw [P594.total_eq ha, hh, mul_zero, Real.exp_zero]

end CriticalFK.P1164
