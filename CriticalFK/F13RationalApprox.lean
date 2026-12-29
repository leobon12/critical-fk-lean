import CriticalFK.F13Rational
import CriticalFK.F13Weights

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

@[simp] theorem RationalData.space_dist {n : ℕ} (q : RationalData n) (x y : q.space) :
    dist x y = (q.val.1 x y : ℝ) := rfl

@[simp] theorem RationalData.space_singleton {n : ℕ} (q : RationalData n) (x : q.space) :
    q.space.measure {x} = ENNReal.ofReal (q.val.2 x) := by
  classical
  change (∑ y : q.space, ENNReal.ofReal (q.val.2 y) • Measure.dirac y) {x} = _
  simp [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply, Pi.single_apply, eq_comm]

theorem roundedData_approx {n : ℕ} (X : CompactMM.{0}) [Finite X]
    (e : Fin (n + 1) ≃ X) (c : ℚ) (hc : 0 < c) :
    ghpDist X.measure (roundedData X e c hc).space.measure ≤ (n + 2) * (c : ℝ) := by
  classical
  let q := roundedData X e c hc
  let Y := q.space
  let f : X → Y := e.symm
  have hf : Measurable f := measurable_of_countable f
  have hs : Function.Surjective f := e.symm.surjective
  let μ : Measure Y := X.measure.map f
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hgeo : ghpEDist X.measure μ ≤ ENNReal.ofReal (c : ℝ) := by
    apply ghpEDist_le_of_surjective_map X.measure hf hs hc'
    intro x y
    have hb := roundRat_bounds hc (dist x y)
    change |dist x y - (roundRat c (dist (e (e.symm x)) (e (e.symm y))) : ℝ)| ≤ _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    rw [abs_of_nonpos (sub_nonpos.mpr hb.1)]
    linarith
  have hatom (x : Y) : μ {x} ≤ Y.measure {x} ∧
      Y.measure {x} ≤ μ {x} + ENNReal.ofReal (c : ℝ) := by
    have hm : μ {x} = X.measure {e x} := by
      rw [show μ = X.measure.map f from rfl, Measure.map_apply hf (measurableSet_singleton x)]
      congr 1
      ext z
      exact e.symm_apply_eq
    rw [hm, RationalData.space_singleton]
    change X.measure {e x} ≤ ENNReal.ofReal (roundRat c (X.measure {e x}).toReal) ∧ _
    have hb := roundRat_bounds hc (X.measure {e x}).toReal
    constructor
    · exact (ENNReal.ofReal_toReal (measure_ne_top X.measure {e x})).symm.le.trans
        (ENNReal.ofReal_le_ofReal hb.1)
    · calc
        _ ≤ ENNReal.ofReal ((X.measure {e x}).toReal + (c : ℝ)) :=
          ENNReal.ofReal_le_ofReal hb.2.le
        _ = _ := by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hc'.le,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmeas : ghpEDist μ Y.measure ≤ (n + 1) * ENNReal.ofReal (c : ℝ) := by
    have hb := ghpEDist_le_common μ Y.measure (isometry_id : Isometry (id : Y → Y)) isometry_id
    have hw := prokhorov_le_card_mul μ Y.measure hatom
    have hb' : ghpEDist μ Y.measure ≤ levyProkhorovEDist μ Y.measure := by simpa using hb
    exact hb'.trans (by simpa only [Y, RationalData.space, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hw)
  have htot := (ghpEDist_triangle X.measure μ Y.measure).trans (add_le_add hgeo hmeas)
  have he : ENNReal.ofReal (c : ℝ) + (n + 1) * ENNReal.ofReal (c : ℝ) =
      ENNReal.ofReal ((n + 2) * (c : ℝ)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast]
    norm_num
    ring
  rw [he] at htot
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end CriticalFK.F13
