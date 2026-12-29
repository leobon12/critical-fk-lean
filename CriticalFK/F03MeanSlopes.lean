import CriticalFK.F03AngularIdentities

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def meanSlopeA (A B : ℝ) : ℝ := angleAverage (fun θ => cos θ ^ 2 / (2 * arcSqrt A B θ))
def meanSlopeB (A B : ℝ) : ℝ := angleAverage (fun θ => sin θ ^ 2 / (2 * arcSqrt A B θ))
def inverseSlopeA (A B : ℝ) : ℝ := angleAverage (fun θ => -cos θ ^ 2 / (2 * arcSqrt A B θ ^ 3))
def inverseSlopeB (A B : ℝ) : ℝ := angleAverage (fun θ => -sin θ ^ 2 / (2 * arcSqrt A B θ ^ 3))

lemma angleAverage_linear {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    angleAverage (fun θ => a * f θ + b * g θ) = a * angleAverage f + b * angleAverage g := by
  rw [angleAverage_add (hf.const_mul a) (hg.const_mul b), angleAverage_mul, angleAverage_mul]

lemma mean_hasDerivAt {A B : ℝ → ℝ} {c a b : ℝ} (hA : 0 < A c) (hAB : A c < B c)
    (ha : HasDerivAt A a c) (hb : HasDerivAt B b c) :
    HasDerivAt (fun q => moment (A q) (B q) 1)
      (a * meanSlopeA (A c) (B c) + b * meanSlopeB (A c) (B c)) c := by
  have hd := rootAverage_hasDerivAt (G := id) (G' := fun _ => 1)
    continuousOn_id continuousOn_const (fun x _ => hasDerivAt_id x) hA (hA.trans hAB) ha hb
  have hu := arcSqrt_continuous (A c) (B c)
  have hp := arcSqrt_pos hA hAB.le
  have hc : Continuous (fun θ => cos θ ^ 2 / (2 * arcSqrt (A c) (B c) θ)) :=
    Continuous.div (by fun_prop) (hu.const_mul 2) (fun θ => mul_ne_zero (by norm_num) (hp θ).ne')
  have hs : Continuous (fun θ => sin θ ^ 2 / (2 * arcSqrt (A c) (B c) θ)) :=
    Continuous.div (by fun_prop) (hu.const_mul 2) (fun θ => mul_ne_zero (by norm_num) (hp θ).ne')
  convert! hd using 1
  · simp only [moment, rootAverage, id_eq, zpow_one]
  · unfold meanSlopeA meanSlopeB
    rw [← angleAverage_linear hc hs a b]
    apply angleAverage_congr
    intro θ _
    ring

lemma inverse_mean_hasDerivAt {A B : ℝ → ℝ} {c a b : ℝ} (hA : 0 < A c) (hAB : A c < B c)
    (ha : HasDerivAt A a c) (hb : HasDerivAt B b c) :
    HasDerivAt (fun q => moment (A q) (B q) (-1))
      (a * inverseSlopeA (A c) (B c) + b * inverseSlopeB (A c) (B c)) c := by
  have hd := rootAverage_hasDerivAt (G := fun x => 1 / x) (G' := fun x => -1 / x ^ 2)
    (continuousOn_const.div continuousOn_id (fun x hx => hx.ne'))
    (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ hx.ne'))
    (fun x hx => by simpa only [div_eq_mul_inv, neg_mul, one_mul] using hasDerivAt_inv hx.ne')
    hA (hA.trans hAB) ha hb
  have hu := arcSqrt_continuous (A c) (B c)
  have hp := arcSqrt_pos hA hAB.le
  have hc : Continuous (fun θ => -cos θ ^ 2 / (2 * arcSqrt (A c) (B c) θ ^ 3)) :=
    Continuous.div (by fun_prop) ((hu.pow 3).const_mul 2)
      (fun θ => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp θ).ne'))
  have hs : Continuous (fun θ => -sin θ ^ 2 / (2 * arcSqrt (A c) (B c) θ ^ 3)) :=
    Continuous.div (by fun_prop) ((hu.pow 3).const_mul 2)
      (fun θ => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp θ).ne'))
  convert! hd using 1
  · simp only [moment, rootAverage, zpow_neg_one, one_div]
  · unfold inverseSlopeA inverseSlopeB
    rw [← angleAverage_linear hc hs a b]
    apply angleAverage_congr
    intro θ _
    field_simp
    ring

lemma meanSlopeA_inverse {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    meanSlopeA A B = moment A B (-1) / 2 + A * inverseSlopeA A B := by
  have h := angular_inverse_identity hA hAB
  have he : inverseSlopeA A B =
      -(angleAverage (fun θ => cos θ ^ 2 / arcSqrt A B θ ^ 3)) / 2 := by
    calc
      _ = angleAverage (fun θ => (-1 / 2) * (cos θ ^ 2 / arcSqrt A B θ ^ 3)) := by
        apply angleAverage_congr
        intros; ring
      _ = _ := by rw [angleAverage_mul]; ring
  have he' : meanSlopeA A B = angleAverage (fun θ => cos θ ^ 2 / arcSqrt A B θ) / 2 := by
    rw [← angleAverage_div]
    apply angleAverage_congr
    intro θ _
    ring
  rw [he, he', h]
  ring

lemma meanSlopeB_inverse {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    meanSlopeB A B = moment A B (-1) / 2 + B * inverseSlopeB A B := by
  have hu := arcSqrt_continuous A B
  have hp := arcSqrt_pos hA hAB.le
  have hc : Continuous (fun θ => cos θ ^ 2 / arcSqrt A B θ ^ 3) :=
    Continuous.div (by fun_prop) (hu.pow 3) (fun θ => pow_ne_zero _ (hp θ).ne')
  have hs : Continuous (fun θ => -sin θ ^ 2 / (2 * arcSqrt A B θ ^ 3)) :=
    Continuous.div (by fun_prop) ((hu.pow 3).const_mul 2)
      (fun θ => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp θ).ne'))
  have hpoint : meanSlopeB A B - B * inverseSlopeB A B =
      (moment A B (-1)) / 2 := by
    unfold meanSlopeB inverseSlopeB moment
    simp only [zpow_neg_one, ← one_div]
    have hsb : Continuous (fun θ => sin θ ^ 2 / (2 * arcSqrt A B θ)) :=
      Continuous.div (by fun_prop) (hu.const_mul 2)
        (fun θ => mul_ne_zero (by norm_num) (hp θ).ne')
    rw [← angleAverage_mul B, ← angleAverage_sub hsb (hs.const_mul B), ← angleAverage_div]
    have hleft := angular_inverse_identity hA hAB
    have he : angleAverage (fun θ => sin θ ^ 2 / (2 * arcSqrt A B θ) -
        B * (-sin θ ^ 2 / (2 * arcSqrt A B θ ^ 3)) - (1 / arcSqrt A B θ) / 2) = 0 := by
      have hzero := angleAverage_angular_derivative hA hAB
        (G := fun x => 1 / x) (G' := fun x => -1 / x ^ 2)
        (continuousOn_const.div continuousOn_id (fun x hx => hx.ne'))
        (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ hx.ne'))
        (fun x hx => by simpa only [div_eq_mul_inv, neg_mul, one_mul] using hasDerivAt_inv hx.ne')
      calc
        _ = (-1 / 2) * angleAverage (fun θ =>
            (cos θ ^ 2 - sin θ ^ 2) * (1 / arcSqrt A B θ) +
              (B - A) * sin θ ^ 2 * cos θ ^ 2 * (-1 / arcSqrt A B θ ^ 2) / arcSqrt A B θ) := by
          rw [← angleAverage_mul]
          apply angleAverage_congr
          intro θ _
          have hsq := arcSqrt_sq hA.le hAB.le θ
          have ht := cos_sq_add_sin_sq θ
          field_simp [(hp θ).ne']
          rw [hsq, show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith]
          ring
        _ = 0 := by rw [hzero, mul_zero]
    have hcont : Continuous (fun θ => sin θ ^ 2 / (2 * arcSqrt A B θ) -
        B * (-sin θ ^ 2 / (2 * arcSqrt A B θ ^ 3))) := by
      convert! hsb.sub (hs.const_mul B) using 1
    rw [angleAverage_sub hcont ((arcSqrt_inv_continuous hA hAB.le).div_const 2)] at he
    exact sub_eq_zero.mp he
  linarith

end CriticalFK.F03
