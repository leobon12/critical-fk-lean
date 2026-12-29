import CriticalFK.F03Arcsine
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma angleAverage_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angleAverage (fun θ => f θ + g θ) = angleAverage f + angleAverage g := by
  unfold angleAverage
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

lemma angleAverage_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    angleAverage (fun x => angleAverage (f x)) =
      angleAverage (fun y => angleAverage (fun x => f x y)) := by
  unfold angleAverage
  simp_rw [intervalIntegral.integral_const_mul]
  congr 2
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma angleAverage_linear_moments {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (a b c d : ℝ) :
    angleAverage (fun θ => a + b * arcSqrt A B θ + c * arcSqrt A B θ ^ 2 +
      d * (1 / arcSqrt A B θ)) =
      a + b * moment A B 1 + c * moment A B 2 + d * moment A B (-1) := by
  have hu := arcSqrt_continuous A B
  have hi := arcSqrt_inv_continuous hA hAB.le
  have hu2 : Continuous (fun θ => arcSqrt A B θ ^ 2) := by fun_prop
  have h1 : Continuous (fun θ => a + b * arcSqrt A B θ) := by fun_prop
  have h2 : Continuous (fun θ => a + b * arcSqrt A B θ + c * arcSqrt A B θ ^ 2) := by fun_prop
  rw [angleAverage_add h2 (hi.const_mul d),
    angleAverage_add h1 (hu2.const_mul c),
    angleAverage_add continuous_const (hu.const_mul b)]
  simp only [angleAverage_const, angleAverage_mul, moment, zpow_ofNat, zpow_neg_one,
    one_div, pow_one]

lemma h_kernel_continuous {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Continuous (fun p : ℝ × ℝ =>
      hPolynomial A B (arcSqrt A B p.1) / (arcSqrt A B p.1 + arcSqrt A B p.2)) := by
  have hu : Continuous (fun p : ℝ × ℝ => arcSqrt A B p.1) :=
    (arcSqrt_continuous A B).comp continuous_fst
  have hv : Continuous (fun p : ℝ × ℝ => arcSqrt A B p.2) :=
    (arcSqrt_continuous A B).comp continuous_snd
  have hn : Continuous (fun p : ℝ × ℝ => hPolynomial A B (arcSqrt A B p.1)) := by
    unfold hPolynomial
    apply Continuous.sub
    · fun_prop
    · exact continuous_const.div hu (fun p => ne_of_gt (arcSqrt_pos hA hAB.le p.1))
  exact hn.div (by fun_prop) (fun p =>
    ne_of_gt (add_pos (arcSqrt_pos hA hAB.le p.1) (arcSqrt_pos hA hAB.le p.2)))

/-- The expectation identity preceding the normalization equation in L3.3. -/
theorem averaged_h_symmetrization {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    angleAverage (fun θ => angleAverage (fun φ =>
      hPolynomial A B (arcSqrt A B θ) / (arcSqrt A B θ + arcSqrt A B φ))) =
      (moment A B 1 ^ 2 - A * B * moment A B (-1) ^ 2) / 2 := by
  let K : ℝ → ℝ → ℝ := fun θ φ =>
    hPolynomial A B (arcSqrt A B θ) / (arcSqrt A B θ + arcSqrt A B φ)
  have hu := arcSqrt_continuous A B
  have hpos := arcSqrt_pos hA hAB.le
  have hkc : Continuous (Function.uncurry K) := h_kernel_continuous hA hAB
  have hksc : Continuous (Function.uncurry (fun θ φ => K φ θ)) := by
    have he : Function.uncurry (fun θ φ => K φ θ) =
        (Function.uncurry K) ∘ Prod.swap := by
      funext p
      rfl
    rw [he]
    exact hkc.comp continuous_swap
  have havg (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
      Continuous (fun θ => angleAverage (f θ)) := by
    unfold angleAverage
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf 0 (π / 2)).const_mul _
  have hsum : 2 * angleAverage (fun θ => angleAverage (K θ)) =
      angleAverage (fun θ => angleAverage (fun φ => K θ φ + K φ θ)) := by
    have he : (fun θ => angleAverage (fun φ => K θ φ + K φ θ)) =
        (fun θ => angleAverage (K θ) + angleAverage (fun φ => K φ θ)) := by
      funext θ
      apply angleAverage_add
      · simpa only [Function.comp_def, Function.uncurry, id_eq] using
          hkc.comp (continuous_const.prodMk continuous_id : Continuous (fun φ : ℝ => (θ, φ)))
      · simpa only [Function.comp_def, Function.uncurry, id_eq] using
          hkc.comp (continuous_id.prodMk continuous_const : Continuous (fun φ : ℝ => (φ, θ)))
    rw [he, angleAverage_add (havg K hkc) (havg _ hksc), ← angleAverage_swap hkc]
    ring
  have inner (θ : ℝ) : angleAverage (fun φ => K θ φ + K φ θ) =
      (-arcSqrt A B θ ^ 2 + (A + B)) +
        moment A B 1 * arcSqrt A B θ + (-1) * moment A B 2 +
        (-A * B * moment A B (-1)) * (1 / arcSqrt A B θ) := by
    calc
      _ = angleAverage (fun φ => (-arcSqrt A B θ ^ 2 + (A + B)) +
          arcSqrt A B θ * arcSqrt A B φ + (-1) * arcSqrt A B φ ^ 2 +
          (-A * B / arcSqrt A B θ) * (1 / arcSqrt A B φ)) := by
        apply angleAverage_congr
        intro φ _
        dsimp [K]
        rw [add_comm (arcSqrt A B φ) (arcSqrt A B θ),
          ← add_div, h_symmetrization (hpos θ) (hpos φ)]
        ring
      _ = _ := by rw [angleAverage_linear_moments hA hAB]; ring
  have outer : angleAverage (fun θ => angleAverage (fun φ => K θ φ + K φ θ)) =
      moment A B 1 ^ 2 - A * B * moment A B (-1) ^ 2 := by
    simp_rw [inner]
    calc
      _ = angleAverage (fun θ => (A + B - moment A B 2) +
          moment A B 1 * arcSqrt A B θ + (-1) * arcSqrt A B θ ^ 2 +
          (-A * B * moment A B (-1)) * (1 / arcSqrt A B θ)) := by
        apply angleAverage_congr
        intros
        ring
      _ = _ := by
        rw [angleAverage_linear_moments hA hAB, moment_two hA.le hAB.le]
        ring
  change angleAverage (fun θ => angleAverage (K θ)) = _
  linarith

end CriticalFK.F03
