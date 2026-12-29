import CriticalFK.F03MeanSlopes

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def angularRootDerivative (A B θ : ℝ) : ℝ :=
  (cos θ ^ 2 - sin θ ^ 2) * arcSqrt A B θ +
    (B - A) * sin θ ^ 2 * cos θ ^ 2 / arcSqrt A B θ

lemma angularRootDerivative_continuous {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Continuous (angularRootDerivative A B) := by
  have hu := arcSqrt_continuous A B
  unfold angularRootDerivative
  exact ((by fun_prop : Continuous (fun θ : ℝ => cos θ ^ 2 - sin θ ^ 2)).mul hu).add
    (Continuous.div (by fun_prop) hu (fun θ => (arcSqrt_pos hA hAB.le θ).ne'))

lemma angleAverage_angularRootDerivative {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    angleAverage (angularRootDerivative A B) = 0 := by
  unfold angularRootDerivative
  simpa only [id_eq, mul_one] using
    angleAverage_angular_derivative hA hAB (G := id) (G' := fun _ => 1)
      continuousOn_id continuousOn_const (fun x _ => hasDerivAt_id x)

/-- Recurrence for the third arcsine square-root moment. -/
lemma moment_three_recurrence {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    3 * moment A B 3 = 2 * (A + B) * moment A B 1 - A * B * moment A B (-1) := by
  have hu := arcSqrt_continuous A B
  have hu3 : Continuous (fun θ => arcSqrt A B θ ^ 3) := hu.pow 3
  have hi := arcSqrt_inv_continuous hA hAB.le
  have hc : Continuous (fun θ => 2 * (A + B) * arcSqrt A B θ + (-3) * arcSqrt A B θ ^ 3) := by
    fun_prop
  have he : angleAverage (fun θ => 2 * (A + B) * arcSqrt A B θ +
      (-3) * arcSqrt A B θ ^ 3 - A * B * (1 / arcSqrt A B θ)) = 0 := by
    calc
      _ = (B - A) * angleAverage (angularRootDerivative A B) := by
        rw [← angleAverage_mul]
        apply angleAverage_congr
        intro θ _
        have hs := arcSqrt_sq hA.le hAB.le θ
        have ht := cos_sq_add_sin_sq θ
        have h4 : arcSqrt A B θ ^ 4 = (A * cos θ ^ 2 + B * sin θ ^ 2) ^ 2 := by
          rw [show arcSqrt A B θ ^ 4 = (arcSqrt A B θ ^ 2) ^ 2 by ring, hs]
        unfold angularRootDerivative
        field_simp [(arcSqrt_pos hA hAB.le θ).ne']
        ring_nf
        rw [h4, hs, show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith]
        ring
      _ = 0 := by rw [angleAverage_angularRootDerivative hA hAB, mul_zero]
  rw [angleAverage_sub hc (hi.const_mul (A * B)), angleAverage_linear hu hu3,
    angleAverage_mul] at he
  simp only [moment, zpow_ofNat, zpow_neg_one, ← one_div, pow_one]
  linarith

lemma cubic_mean_hasDerivAt {A B : ℝ → ℝ} {c a b : ℝ}
    (hA : 0 < A c) (hAB : A c < B c) (ha : HasDerivAt A a c) (hb : HasDerivAt B b c) :
    HasDerivAt (fun q => moment (A q) (B q) 3)
      ((a + b) * moment (A c) (B c) 1 / 2 +
        a * A c * meanSlopeA (A c) (B c) + b * B c * meanSlopeB (A c) (B c)) c := by
  have hd := rootAverage_hasDerivAt (G := fun x => x ^ 3) (G' := fun x => 3 * x ^ 2)
    (by fun_prop) (by fun_prop) (fun x _ => by simpa using hasDerivAt_pow 3 x)
    hA (hA.trans hAB) ha hb
  have hu := arcSqrt_continuous (A c) (B c)
  have hp := arcSqrt_pos hA hAB.le
  have hca : Continuous (fun θ => cos θ ^ 2 / (2 * arcSqrt (A c) (B c) θ)) :=
    Continuous.div (by fun_prop) (hu.const_mul 2) (fun θ => mul_ne_zero (by norm_num) (hp θ).ne')
  have hcb : Continuous (fun θ => sin θ ^ 2 / (2 * arcSqrt (A c) (B c) θ)) :=
    Continuous.div (by fun_prop) (hu.const_mul 2) (fun θ => mul_ne_zero (by norm_num) (hp θ).ne')
  have hbase : Continuous (fun θ => ((a + b) / 2) * arcSqrt (A c) (B c) θ +
      a * A c * (cos θ ^ 2 / (2 * arcSqrt (A c) (B c) θ)) +
      b * B c * (sin θ ^ 2 / (2 * arcSqrt (A c) (B c) θ))) := by
    exact ((hu.const_mul _).add (hca.const_mul _)).add (hcb.const_mul _)
  have hbase' : Continuous (fun θ => ((a + b) / 2) * arcSqrt (A c) (B c) θ +
      a * A c * (cos θ ^ 2 / (2 * arcSqrt (A c) (B c) θ))) := by
    exact (hu.const_mul _).add (hca.const_mul _)
  have he : angleAverage (fun θ => 3 * arcSqrt (A c) (B c) θ ^ 2 *
      (a * cos θ ^ 2 + b * sin θ ^ 2) / (2 * arcSqrt (A c) (B c) θ)) =
      ((a + b) * moment (A c) (B c) 1 / 2 +
        a * A c * meanSlopeA (A c) (B c) + b * B c * meanSlopeB (A c) (B c)) := by
    calc
      _ = angleAverage (fun θ => ((a + b) / 2) * arcSqrt (A c) (B c) θ +
          a * A c * (cos θ ^ 2 / (2 * arcSqrt (A c) (B c) θ)) +
          b * B c * (sin θ ^ 2 / (2 * arcSqrt (A c) (B c) θ))) +
          ((a - b) / 2) * angleAverage (angularRootDerivative (A c) (B c)) := by
        rw [← angleAverage_mul, ← angleAverage_add hbase
          ((angularRootDerivative_continuous hA hAB).const_mul _)]
        apply angleAverage_congr
        intro θ _
        have hs := arcSqrt_sq hA.le hAB.le θ
        have ht := cos_sq_add_sin_sq θ
        unfold angularRootDerivative
        field_simp [(hp θ).ne']
        ring_nf
        rw [hs, show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith]
        ring
      _ = _ := by
        rw [angleAverage_angularRootDerivative hA hAB, mul_zero, add_zero,
          angleAverage_add hbase' (hcb.const_mul _), angleAverage_linear hu hca,
          angleAverage_mul]
        simp only [moment, zpow_one, meanSlopeA, meanSlopeB]
        ring
  convert! hd using 1
  exact he.symm

end CriticalFK.F03
