import CriticalFK.P151Jumps
import CriticalFK.S07StatementsIdentification

/-! P151, part 2: the clock and the symmetric jump sum, read on the canonical
measurable enumeration of the jumps, hold almost surely for the corner law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P151
open S07 P229

lemma half_tendsto : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩

/-- The slots of the enumeration whose jump lies on side `a`, up to `t`, with a size in `p`. -/
def slots (v : CornerPath) (a : Side) (t : ℝ≥0) (p : ℝ → Prop) : Set ℕ :=
  {n | ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 ≤ t ∧ p (sideJump v a j.1)}

lemma slots_bij (v : CornerPath) (a : Side) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {p : ℝ → Prop}
    (hp : ¬ p 0) :
    BijOn (fun n => ((jumpEnumeration v n).getD (0, a)).1) (slots v a t p)
      {u | u ∈ Ioc 0 t ∧ p (MoT.Lev.jump (sidePath v a) u)} := by
  have he := P142.isJumpEnumeration.2 v
  refine ⟨?_, ?_, ?_⟩
  · rintro n ⟨⟨u, b⟩, h1, rfl, h3, h4⟩
    have hj := (he.1 _).2 ⟨n, h1⟩
    simp only [h1, Option.getD_some]
    exact ⟨⟨hj.1, h3⟩, h4⟩
  · rintro n ⟨⟨u, b⟩, h1, h2, h3, h4⟩ m ⟨⟨u', b'⟩, h1', h2', h3', h4'⟩ h
    simp only [h1, h1', Option.getD_some] at h
    simp only at h2 h2'
    subst h h2 h2'
    exact he.2 n m _ h1 h1'
  · rintro u ⟨hu, hpu⟩
    have hj : IsJump v (u, a) := ⟨hu.1, (ENNReal.coe_le_coe.2 hu.2).trans_lt ht,
      fun h => hp (by rwa [← h])⟩
    obtain ⟨n, hn⟩ := (he.1 _).1 hj
    exact ⟨n, ⟨_, hn, rfl, hu.2, hpu⟩, by simp only [hn, Option.getD_some]⟩

lemma count_eq (v : CornerPath) (a : Side) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {ε : ℝ}
    (hε : 0 < ε) : positiveCount v a ε t = ((bigJumps (sidePath v a) ε t).ncard : ℝ) := by
  have h := slots_bij v a ht (p := fun x => ε < x) (not_lt.2 hε.le)
  unfold positiveCount
  congr 1
  have := h.image_eq
  rw [show bigJumps (sidePath v a) ε t = _ from this.symm, h.injOn.ncard_image]
  rfl

lemma sum_eq (v : CornerPath) (a : Side) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {ε : ℝ}
    (hε : 0 < ε) (F : ℕ → ℝ) (h0 : ∀ j, jumpEnumeration v j = none → F j = 0)
    (h1 : ∀ j k, jumpEnumeration v j = some k → k.2 = a ∧ k.1 ≤ t ∧ ε < |sideJump v a k.1| →
      F j = sideJump v a k.1)
    (h2 : ∀ j k, jumpEnumeration v j = some k → ¬ (k.2 = a ∧ k.1 ≤ t ∧ ε < |sideJump v a k.1|) →
      F j = 0) : ∑' j, F j = largeSum (sidePath v a) ε t := by
  have h := slots_bij v a ht (p := fun x => ε < |x|) (by simpa using hε.le)
  have hfin : (slots v a t fun x => ε < |x|).Finite :=
    h.finite_iff_finite.2 (finite_largeJumps (P142.cadlag_side v a) hε t)
  rw [tsum_eq_sum (s := hfin.toFinset), ← finsum_mem_eq_finite_toFinset_sum F hfin]
  · refine finsum_mem_eq_of_bijOn _ h ?_
    rintro n ⟨k, hk, h3⟩
    rw [h1 n k hk h3]
    simp only [hk, Option.getD_some]
    rfl
  · intro n hn
    rw [hfin.mem_toFinset] at hn
    cases hk : jumpEnumeration v n with
    | none => exact h0 n hk
    | some k => exact h2 n k hk fun h3 => hn ⟨k, hk, h3⟩

/-- **Clock and symmetric recovery for the corner law**, from no hypothesis. -/
theorem corner_readouts {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂cornerLaw z, IntrinsicClock v ∧ SymmetricJumpRecovery v := by
  filter_upwards [corner_clock hz, corner_recovery hz] with v h1 h2
  constructor
  · intro H hH a
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · exact (slots_bij v a hH (p := fun x => ε < x) (not_lt.2 hε.le)).finite_iff_finite.2
        (finite_bigJumps (P142.cadlag_side v a) hε H)
    · have h3 := half_tendsto.eventually (Metric.tendstoUniformlyOn_iff.1 (h1 H hH a) ε hε)
      filter_upwards [h3] with n hn t ht
      rw [count_eq v a ((ENNReal.coe_le_coe.2 ht).trans_lt hH) (by positivity), ← Real.dist_eq,
        dist_comm]
      exact hn t ht
  · intro H hH a η hη
    filter_upwards [h2 H hH a η hη] with n hn t ht
    rw [sum_eq v a ((ENNReal.coe_le_coe.2 ht).trans_lt hH) (ε := (1 / 2 : ℝ) ^ n) (by positivity)]
    · exact hn t ht
    · intro j hj; simp only [hj]
    · intro j k hk h3; simp only [hk]; exact ite_eq_left h3
    · intro j k hk h3; simp only [hk]; exact ite_eq_right h3

#print axioms corner_readouts
end CriticalFK.P151
