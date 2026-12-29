import CriticalFK.P30Conf
import CriticalFK.P30Clock
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! P30: the length of a plane curve for the line element `|dw|/|w|` is at least the displacement of
its logarithm. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

def half0 : C(Time, Time) := ⟨fun t => ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩,
  by fun_prop⟩
def half1 : C(Time, Time) := ⟨fun t => ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩,
  by fun_prop⟩

theorem two_halves {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (γ : Curve X) :
    arcMeasure (γ.comp half0) + arcMeasure (γ.comp half1) ≤ arcMeasure γ := by
  rw [arcMeasure, arcMeasure, ← withDensity_add_left (measurable_multiplicity _)]
  refine withDensity_mono ?_
  filter_upwards [ae_notMem_countable (X := X)
    (countable_singleton (γ ⟨1 / 2, by norm_num, by norm_num⟩))] with x hx
  have i0 : Function.Injective half0 := fun s t h => Subtype.ext (by
    have : (s : ℝ) / 2 = t / 2 := congrArg Subtype.val h
    linarith)
  have i1 : Function.Injective half1 := fun s t h => Subtype.ext (by
    have : ((s : ℝ) + 1) / 2 = (t + 1) / 2 := congrArg Subtype.val h
    linarith)
  have e0 : S15.multiplicity (γ.comp half0) x =
      ((half0 '' ((γ.comp half0) ⁻¹' {x})).encard : ℝ≥0∞) := by
    rw [i0.encard_image]; rfl
  have e1 : S15.multiplicity (γ.comp half1) x =
      ((half1 '' ((γ.comp half1) ⁻¹' {x})).encard : ℝ≥0∞) := by
    rw [i1.encard_image]; rfl
  have hd : Disjoint (half0 '' ((γ.comp half0) ⁻¹' {x})) (half1 '' ((γ.comp half1) ⁻¹' {x})) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have h1 : ((t : ℝ) + 1) / 2 = s / 2 := congrArg Subtype.val e
    refine hx ?_
    have h2 : (half0 s) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
      Subtype.ext (show (s : ℝ) / 2 = 1 / 2 by linarith [s.2.2, t.2.1])
    rw [mem_singleton_iff, ← h2]; exact (Eq.symm hs)
  show S15.multiplicity (γ.comp half0) x + S15.multiplicity (γ.comp half1) x ≤
    S15.multiplicity γ x
  rw [e0, e1, ← ENat.toENNReal_add, ← encard_union_eq hd]
  refine ENat.toENNReal_le.2 (encard_le_encard ?_)
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> exact hs

/-- The composition with the exponential map. -/
def expC (ζ : Curve ℂ) : Curve ℂ := ⟨fun t => Complex.exp (ζ t), by fun_prop⟩

/-- The line element of the logarithm. -/
def rlog (w : ℂ) : ℝ≥0∞ := ‖w‖ₑ⁻¹

theorem measurable_rlog : Measurable rlog := measurable_enorm.inv

theorem log_len_small {ζ : Curve ℂ} (h : ∀ t, dist (ζ t) (ζ ⟨0, by norm_num⟩) < 1) :
    edist (ζ ⟨1, by norm_num⟩) (ζ ⟨0, by norm_num⟩) ≤ lineIntegral rlog (expC ζ) := by
  set U := Metric.ball (ζ ⟨0, by norm_num⟩) 1 with hU
  have hi : InjOn Complex.exp U := by
    intro z hz w hw e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have hd : dist z w < 2 := by
      have h1 : dist z _ < 1 := hz
      have h2 : dist w _ < 1 := hw
      rw [dist_comm] at h2
      linarith [dist_triangle z (ζ ⟨0, by norm_num⟩) w]
    have h3 : z - w = (n : ℂ) * (2 * Real.pi * Complex.I) := by rw [hn]; ring
    rw [dist_eq_norm, h3, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast] at hd
    have hn0 : n = 0 := by
      by_contra hne
      have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h5 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h5] at hd
      nlinarith [Real.pi_gt_three]
    rw [hn, hn0]; simp
  have hf : DifferentiableOn ℂ Complex.exp U := Complex.differentiable_exp.differentiableOn
  set c := holoChart Metric.isOpen_ball hf hi
  have hcorr : c.Corr ζ (expC ζ) := fun t _ _ =>
    ⟨h t, (holoChart_g Metric.isOpen_ball hf hi (h t)).symm⟩
  rw [c.lineIntegral_eq hcorr measurable_rlog,
    lineIntegral_congr_on (σ := fun _ => 1) (U := U)
      (arcMeasure_compl_of_open_part ζ fun t _ _ => h t) (fun x hx => ?_), lineIntegral,
    lintegral_one, arcMeasure_univ_eq]
  · exact eVariationOn.edist_le ζ (mem_univ _) (mem_univ _)
  · have hx' : x ∈ U := hx
    rw [indicator_of_mem hx', holoChart_g Metric.isOpen_ball hf hi hx']
    show ‖Complex.exp x‖ₑ⁻¹ * ((‖deriv Complex.exp x‖₊ : ℝ≥0) : ℝ≥0∞) = 1
    rw [Complex.deriv_exp]
    exact ENNReal.inv_mul_cancel (enorm_ne_zero.2 (Complex.exp_ne_zero x)) enorm_ne_top

/-- **The logarithmic length is at least the displacement of the logarithm.** -/
theorem log_len (ζ : Curve ℂ) :
    edist (ζ ⟨1, by norm_num⟩) (ζ ⟨0, by norm_num⟩) ≤ lineIntegral rlog (expC ζ) := by
  have main : ∀ n : ℕ, ∀ ζ : Curve ℂ,
      (∀ s t : Time, |(s : ℝ) - t| ≤ 1 / 2 ^ n → dist (ζ s) (ζ t) < 1) →
      edist (ζ ⟨1, by norm_num⟩) (ζ ⟨0, by norm_num⟩) ≤ lineIntegral rlog (expC ζ) := by
    intro n
    induction n with
    | zero =>
      intro ζ h
      refine log_len_small fun t => h _ _ ?_
      rw [pow_zero, div_one, abs_le]
      constructor
      · show -1 ≤ (t : ℝ) - 0
        linarith [t.2.1]
      · show (t : ℝ) - 0 ≤ 1
        linarith [t.2.2]
    | succ n ih =>
      intro ζ h
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have k : ∀ s t : Time, |(s : ℝ) - t| ≤ 1 / 2 ^ n → |((s : ℝ) - t) / 2| ≤ 1 / 2 ^ (n + 1) := by
        intro s t hst
        rw [abs_div, abs_of_pos (zero_lt_two' ℝ), pow_succ, ← div_div]
        linarith
      have h0 := ih (ζ.comp half0) fun s t hst => h _ _ (by
        have e : ((half0 s : Time) : ℝ) - half0 t = ((s : ℝ) - t) / 2 := by
          show (s : ℝ) / 2 - t / 2 = _
          ring
        rw [e]; exact k s t hst)
      have h1 := ih (ζ.comp half1) fun s t hst => h _ _ (by
        have e : ((half1 s : Time) : ℝ) - half1 t = ((s : ℝ) - t) / 2 := by
          show ((s : ℝ) + 1) / 2 - (t + 1) / 2 = _
          ring
        rw [e]; exact k s t hst)
      have p0 : half0 ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := Subtype.ext (by simp [half0])
      have p1 : half1 ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩ := Subtype.ext (by
        show ((1 : ℝ) + 1) / 2 = 1
        norm_num)
      have pm : half0 ⟨1, by norm_num⟩ = half1 ⟨0, by norm_num⟩ := Subtype.ext (by
        show (1 : ℝ) / 2 = (0 + 1) / 2
        norm_num)
      have q0 : edist (ζ (half0 ⟨1, by norm_num⟩)) (ζ (half0 ⟨0, by norm_num⟩)) ≤
        lineIntegral rlog ((expC ζ).comp half0) := h0
      have q1 : edist (ζ (half1 ⟨1, by norm_num⟩)) (ζ (half1 ⟨0, by norm_num⟩)) ≤
        lineIntegral rlog ((expC ζ).comp half1) := h1
      rw [p0] at q0; rw [p1, ← pm] at q1
      calc edist (ζ ⟨1, by norm_num⟩) (ζ ⟨0, by norm_num⟩) ≤ _ := edist_triangle _
            (ζ (half0 ⟨1, by norm_num⟩)) _
        _ ≤ lineIntegral rlog ((expC ζ).comp half1) + lineIntegral rlog ((expC ζ).comp half0) :=
          add_le_add q1 q0
        _ = ∫⁻ x, rlog x ∂(arcMeasure ((expC ζ).comp half0) + arcMeasure ((expC ζ).comp half1)) := by
          rw [lintegral_add_measure, add_comm]; rfl
        _ ≤ _ := lintegral_mono' (two_halves (expC ζ)) le_rfl
  have hu := CompactSpace.uniformContinuous_of_continuous ζ.continuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu 1 one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine main n ζ fun s t hst => h ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  refine lt_of_le_of_lt hst ?_
  rwa [one_div_pow] at hn

/-- Continuous logarithm on a simply connected space. -/
theorem exists_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    ∃ F : C(X, ℂ), ∀ x, Complex.exp (F x) = f x := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let g : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, h x⟩, f.continuous.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g x₀
    (Complex.log (f x₀)) (Subtype.ext (Complex.exp_log (h x₀)))
  exact ⟨F, fun x => congrArg Subtype.val (congrFun hF x)⟩

instance : ContractibleSpace Time := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
instance : LocallyPathConnectedSpace Time := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

theorem exists_log_curve (γ : Curve ℂ) (h : ∀ t, γ t ≠ 0) : ∃ ζ : Curve ℂ, expC ζ = γ := by
  obtain ⟨F, hF⟩ := exists_log γ h
  exact ⟨F, ContinuousMap.ext hF⟩

theorem exists_log_square (H : C(Time × Time, ℂ)) (h : ∀ p, H p ≠ 0) :
    ∃ F : C(Time × Time, ℂ), ∀ p, Complex.exp (F p) = H p := exists_log H h

end CriticalFK.P30
