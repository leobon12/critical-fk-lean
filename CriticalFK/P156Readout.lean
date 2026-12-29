import CriticalFK.P142Enumeration
import CriticalFK.P165Corner
import CriticalFK.P165Path

/-! Measurability of the labels of the jumps, of the offspring power and of the
uniform split. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

/-! ### Measurability -/

lemma measurable_sideJump (a : Side) : Measurable fun q : CornerPath × ℝ≥0 => sideJump q.1 a q.2 :=
  (P165.measurable_sidePath a).sub (P165.measurable_sideLeft a)

lemma measurable_code (n : ℕ) : Measurable fun v : CornerPath => P142.code (jumpEnumeration v n) :=
  P142.measurable_option_iff.1 ((measurable_pi_apply n).comp P142.isJumpEnumeration.1)

/-- The jump with a given label; zero for an empty label. -/
def lj (n : ℕ) (v : CornerPath) : ℝ :=
  match jumpEnumeration v n with | none => 0 | some j => sideJump v j.2 j.1

lemma measurable_lj (n : ℕ) : Measurable (lj n) := by
  have hc := measurable_code n
  have h : ∀ a, Measurable fun v : CornerPath => sideJump v a (P142.code (jumpEnumeration v n)).2.1 :=
    fun a => (measurable_sideJump a).comp (measurable_id.prodMk hc.snd.fst)
  have e : lj n = fun v => if (P142.code (jumpEnumeration v n)).1 = 1 then
      (if (P142.code (jumpEnumeration v n)).2.2 = .left then
        sideJump v .left (P142.code (jumpEnumeration v n)).2.1
      else sideJump v .right (P142.code (jumpEnumeration v n)).2.1) else 0 := by
    funext v
    unfold lj
    rcases jumpEnumeration v n with _ | ⟨t, a⟩
    · simp [P142.code]
    · cases a <;> simp [P142.code]
  rw [e]
  exact Measurable.ite (hc.fst (measurableSet_singleton 1))
    (Measurable.ite (hc.snd.snd (measurableSet_singleton _)) (h _) (h _)) measurable_const

lemma jumpSize_lj (v : CornerPath) (n : ℕ) : jumpSize v n = |lj n v| := by
  unfold jumpSize lj; cases jumpEnumeration v n <;> simp

lemma negative_lj (v : CornerPath) (n : ℕ) : negativeJump v n ↔ lj n v < 0 := by
  unfold negativeJump lj; cases jumpEnumeration v n <;> simp

lemma positive_lj (v : CornerPath) (n : ℕ) : positiveJump v n ↔ 0 < lj n v := by
  unfold positiveJump lj; cases jumpEnumeration v n <;> simp

lemma measurable_jumpSize (n : ℕ) : Measurable fun v : CornerPath => jumpSize v n := by
  simp only [jumpSize_lj]; exact (measurable_lj n).abs

lemma measurableSet_negative (n : ℕ) : MeasurableSet {v : CornerPath | negativeJump v n} := by
  simp only [negative_lj]; exact measurableSet_lt (measurable_lj n) measurable_const

lemma measurable_offspring (b : Bool) (p : ℝ) : Measurable (offspringPower b p) := by
  refine Measurable.tsum fun n => ?_
  refine Measurable.ite ?_ (((measurable_jumpSize n).pow_const p).ennreal_ofReal) measurable_const
  cases b
  · simpa using measurableSet_negative n
  · simp only [positive_lj, ite_true]; exact measurableSet_lt measurable_const (measurable_lj n)

/-! ### The split -/

lemma measurable_split (s : ℝ) : Measurable fun u : ℝ => (s * u, s * (1 - u)) := by fun_prop

lemma uniform_lint (h : L5_1) (s : ℝ) {f : CornerPath → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂uniformSplitLaw s = ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v, f v ∂cornerLaw (s * u, s * (1 - u)) :=
  Measure.lintegral_bind ((P165.measurable_cornerLaw h).comp (measurable_split s)).aemeasurable
    hf.aemeasurable

/-- The split law is measurable in the length. -/
lemma measurable_uniform (h : L5_1) : Measurable uniformSplitLaw := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun s => uniformSplitLaw s A) = fun s : ℝ =>
      ∫⁻ u in Ioo (0 : ℝ) 1, cornerLaw (s * u, s * (1 - u)) A := by
    funext s
    exact Measure.bind_apply hA ((P165.measurable_cornerLaw h).comp (measurable_split s)).aemeasurable
  rw [e]
  have hm : Measurable fun q : ℝ × ℝ => cornerLaw (q.1 * q.2, q.1 * (1 - q.2)) A :=
    (Measure.measurable_coe hA).comp ((P165.measurable_cornerLaw h).comp (by fun_prop))
  exact hm.lintegral_prod_right'

lemma split_mem {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) : (s * u, s * (1 - u)) ∈ positiveQuadrant :=
  ⟨mul_pos hs hu.1, mul_pos hs (by linarith [hu.2])⟩

end CriticalFK.P156
