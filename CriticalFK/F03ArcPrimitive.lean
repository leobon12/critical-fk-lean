import CriticalFK.F03ArcWeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- The positive expression in the logarithmic primitive of the arcsine kernel. -/
def arcLogDen (A B t x : ℝ) : ℝ :=
  sqrt (B - t) * sqrt (x - A) + sqrt (t - A) * sqrt (B - x)

def arcLogPrimitive (A B t x : ℝ) : ℝ :=
  (log (x - t) - 2 * log (arcLogDen A B t x)) / cutRoot A B t

lemma cutRoot_pos {A B t : ℝ} (ht : t ∈ Ioo A B) : 0 < cutRoot A B t :=
  sqrt_pos.mpr (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))

lemma cutRoot_eq_sqrt_mul {A B x : ℝ} (hx : A ≤ x) :
    cutRoot A B x = sqrt (x - A) * sqrt (B - x) := by
  exact sqrt_mul (sub_nonneg.mpr hx) _

lemma arcLogDen_continuous (A B t : ℝ) : Continuous (arcLogDen A B t) := by
  unfold arcLogDen
  fun_prop

lemma arcLogDen_pos {A B t x : ℝ} (ht : t ∈ Ioo A B) (hx : x ∈ Icc A B) :
    0 < arcLogDen A B t x := by
  unfold arcLogDen
  have ha : 0 < sqrt (t - A) := sqrt_pos.mpr (sub_pos.mpr ht.1)
  have hb : 0 < sqrt (B - t) := sqrt_pos.mpr (sub_pos.mpr ht.2)
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    simp only [sub_self, sqrt_zero, mul_zero, zero_add]
    exact mul_pos ha (sqrt_pos.mpr (sub_pos.mpr (ht.1.trans ht.2)))
  · exact add_pos_of_pos_of_nonneg (mul_pos hb (sqrt_pos.mpr (sub_pos.mpr h)))
      (mul_nonneg ha.le (sqrt_nonneg _))

lemma arcLogDen_hasDerivAt {A B t x : ℝ} (hx : x ∈ Ioo A B) :
    HasDerivAt (arcLogDen A B t)
      (sqrt (B - t) / (2 * sqrt (x - A)) -
        sqrt (t - A) / (2 * sqrt (B - x))) x := by
  unfold arcLogDen
  convert! ((((hasDerivAt_id x).sub_const A).sqrt (sub_ne_zero.mpr hx.1.ne')).const_mul
    (sqrt (B - t))).fun_add
    ((((hasDerivAt_id x).const_sub B).sqrt (sub_ne_zero.mpr hx.2.ne')).const_mul
      (sqrt (t - A))) using 1 <;> simp only [id_eq] <;> ring

lemma arcLogPrimitive_hasDerivAt {A B t x : ℝ}
    (ht : t ∈ Ioo A B) (hx : x ∈ Ioo A B) (hne : x ≠ t) :
    HasDerivAt (arcLogPrimitive A B t) (arcWeight A B x / (x - t)) x := by
  have hp := arcLogDen_pos ht ⟨hx.1.le, hx.2.le⟩
  have hd := cutRoot_pos ht
  have hdx := cutRoot_pos hx
  have hsqA := sq_sqrt (sub_nonneg.mpr hx.1.le)
  have hsqB := sq_sqrt (sub_nonneg.mpr hx.2.le)
  have hsqtA := sq_sqrt (sub_nonneg.mpr ht.1.le)
  have hsqtB := sq_sqrt (sub_nonneg.mpr ht.2.le)
  have hxA : sqrt (x - A) ≠ 0 := ne_of_gt (sqrt_pos.mpr (sub_pos.mpr hx.1))
  have hxB : sqrt (B - x) ≠ 0 := ne_of_gt (sqrt_pos.mpr (sub_pos.mpr hx.2))
  have halg : arcLogDen A B t x * sqrt (x - A) * sqrt (B - x) -
      (sqrt (B - t) * sqrt (B - x) - sqrt (t - A) * sqrt (x - A)) * (x - t) =
      cutRoot A B t * arcLogDen A B t x := by
    rw [cutRoot_eq_sqrt_mul ht.1.le]
    unfold arcLogDen
    linear_combination
      sqrt (B - t) * sqrt (B - x) * (hsqA - hsqtA) +
      sqrt (t - A) * sqrt (x - A) * (hsqB - hsqtB)
  have hder := ((((hasDerivAt_id x).sub_const t).log (sub_ne_zero.mpr hne)).fun_sub
    (((arcLogDen_hasDerivAt (t := t) hx).log hp.ne').const_mul 2)).div_const
      (cutRoot A B t)
  convert! hder using 1
  simp only [id_eq]
  unfold arcWeight
  rw [cutRoot_eq_sqrt_mul hx.1.le]
  field_simp [hp.ne', hd.ne', hxA, hxB, sub_ne_zero.mpr hne]
  nlinarith [halg]

lemma arcLogPrimitive_continuousOn {A B t u v : ℝ}
    (ht : t ∈ Ioo A B) (hu : A ≤ u) (hv : v ≤ B)
    (hne : ∀ x ∈ Icc u v, x ≠ t) :
    ContinuousOn (arcLogPrimitive A B t) (Icc u v) := by
  unfold arcLogPrimitive
  apply ContinuousOn.div_const
  apply ContinuousOn.sub
  · exact (continuousOn_id.sub continuousOn_const).log (fun x hx => sub_ne_zero.mpr (hne x hx))
  · exact ((arcLogDen_continuous A B t).continuousOn.log
      (fun x hx => (arcLogDen_pos ht ⟨hu.trans hx.1, hx.2.trans hv⟩).ne')).const_mul 2

lemma arcLogPrimitive_endpoints {A B t : ℝ} (ht : t ∈ Ioo A B) :
    arcLogPrimitive A B t A = -log (B - A) / cutRoot A B t ∧
    arcLogPrimitive A B t B = -log (B - A) / cutRoot A B t := by
  have htA : 0 < t - A := sub_pos.mpr ht.1
  have htB : 0 < B - t := sub_pos.mpr ht.2
  have hBA : 0 < B - A := sub_pos.mpr (ht.1.trans ht.2)
  have hsA : sqrt (t - A) ≠ 0 := ne_of_gt (sqrt_pos.mpr htA)
  have hsB : sqrt (B - t) ≠ 0 := ne_of_gt (sqrt_pos.mpr htB)
  have hsBA : sqrt (B - A) ≠ 0 := ne_of_gt (sqrt_pos.mpr hBA)
  constructor
  · simp only [arcLogPrimitive, arcLogDen, sub_self, sqrt_zero, mul_zero, zero_add]
    rw [log_mul hsA hsBA, log_sqrt htA.le, log_sqrt hBA.le,
      show A - t = -(t - A) by ring, log_neg_eq_log]
    ring
  · simp only [arcLogPrimitive, arcLogDen, sub_self, sqrt_zero, mul_zero, add_zero]
    rw [log_mul hsB hsBA, log_sqrt htB.le, log_sqrt hBA.le]
    ring

end CriticalFK.F03
