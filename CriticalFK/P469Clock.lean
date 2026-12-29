import CriticalFK.P151Readout
import CriticalFK.P230Count

/-! The two-side positive jump clock, including arbitrary scaling of lengths.
The limit is first proved for every small threshold, then on dyadic windows. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

def enumJump (v : CornerPath) (n : ℕ) : ℝ :=
  (jumpEnumeration v n).elim 0 fun j => sideJump v j.2 j.1

def enumBefore (v : CornerPath) (t : ℝ≥0) : Set ℕ :=
  {n | ∃ j, jumpEnumeration v n = some j ∧ j.1 ≤ t}

def enumLarge (v : CornerPath) (t : ℝ≥0) (ε : ℝ) : Set ℕ :=
  {n | n ∈ enumBefore v t ∧ ε < enumJump v n}

lemma enumLarge_eq (v : CornerPath) (t : ℝ≥0) (ε : ℝ) :
    enumLarge v t ε = P151.slots v .left t (fun x => ε < x) ∪
      P151.slots v .right t (fun x => ε < x) := by
  ext n
  constructor
  · rintro ⟨⟨⟨u, a⟩, hn, hu⟩, hs⟩
    simp only [enumJump, hn, Option.elim_some] at hs
    cases a
    · exact Or.inl ⟨_, hn, rfl, hu, hs⟩
    · exact Or.inr ⟨_, hn, rfl, hu, hs⟩
  · rintro (⟨j, hn, ha, hu, hs⟩ | ⟨j, hn, ha, hu, hs⟩) <;>
      refine ⟨⟨j, hn, hu⟩, ?_⟩ <;>
      simpa only [enumJump, hn, Option.elim_some, ha] using hs

lemma enumLarge_count {v : CornerPath} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1)
    {ε : ℝ} (hε : 0 < ε) :
    (enumLarge v t ε).Finite ∧
      ((enumLarge v t ε).ncard : ℝ) = positiveCount v .left ε t + positiveCount v .right ε t := by
  have hf : ∀ a, (P151.slots v a t fun x => ε < x).Finite := fun a =>
    (P151.slots_bij v a ht (not_lt.2 hε.le)).finite_iff_finite.2
      (P229.finite_bigJumps (P142.cadlag_side v a) hε t)
  have hd : Disjoint (P151.slots v .left t fun x => ε < x)
      (P151.slots v .right t fun x => ε < x) := by
    refine disjoint_left.2 ?_
    rintro n ⟨j, hj, ha, -⟩ ⟨k, hk, hb, -⟩
    have he : j = k := Option.some.inj (hj.symm.trans hk)
    rw [he, hb] at ha
    cases ha
  rw [enumLarge_eq]
  exact ⟨(hf .left).union (hf .right), by
    rw [ncard_union_eq hd (hf .left) (hf .right), Nat.cast_add]
    rfl⟩

lemma enum_threshold_limit {v : CornerPath} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1)
    (hC : ∀ a, P229.SideClock (sidePath v a) t) :
    Tendsto (fun ε => ε * ((enumLarge v t ε).ncard : ℝ)) (𝓝[>] 0) (𝓝 (t : ℝ)) := by
  have h : ∀ a, Tendsto (fun ε => 2 * ε * positiveCount v a ε t)
      (𝓝[>] 0) (𝓝 (t : ℝ)) := by
    intro a
    have hside : TendstoUniformlyOn
        (fun (ε : ℝ) u => 2 * ε * ((P229.bigJumps (sidePath v a) ε u).ncard : ℝ))
        (fun u : ℝ≥0 => (u : ℝ)) (𝓝[>] 0) (Iic t) := hC a
    refine (hside.tendsto_at (mem_Iic.mpr le_rfl)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [P151.count_eq v a ht hε]
  have hsum := ((h .left).add (h .right)).div_const 2
  rw [show ((t : ℝ) + t) / 2 = t by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [(enumLarge_count ht hε).2]
  ring

/-- Each side has positive-jump density `1/(2x²)`. The bin counts of the
two sides together therefore recover time with normalization `2ε`. -/
theorem enum_window_limit {v : CornerPath} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1)
    (hC : ∀ a, P229.SideClock (sidePath v a) t) :
    Tendsto (fun ε => 2 * ε * P230.cnt (enumJump v) (enumBefore v t) ε)
      (𝓝[>] 0) (𝓝 (t : ℝ)) := by
  have h1 := enum_threshold_limit ht hC
  have h2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) :=
        tendsto_id.const_mul 2
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos two_pos (mem_Ioi.mp hε)
  have h3 := (h1.const_mul 2).sub (h1.comp h2)
  rw [show 2 * (t : ℝ) - t = t by ring] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : (0 : ℝ) < ε := hε
  have hf := (enumLarge_count ht hε).1
  have hf' := (enumLarge_count ht (mul_pos two_pos hε)).1
  have hsub : enumLarge v t (2 * ε) ⊆ enumLarge v t ε :=
    fun n hn => ⟨hn.1, lt_of_le_of_lt (by linarith) hn.2⟩
  have he : {n | n ∈ enumBefore v t ∧ enumJump v n ∈ Ioc ε (2 * ε)} =
      enumLarge v t ε \ enumLarge v t (2 * ε) := by
    ext n
    constructor
    · rintro ⟨hn, h1, h2⟩
      exact ⟨⟨hn, h1⟩, fun k => k.2.not_ge h2⟩
    · rintro ⟨⟨hn, h1⟩, h2⟩
      exact ⟨hn, h1, not_lt.1 fun k => h2 ⟨hn, k⟩⟩
  rw [P230.cnt, he, ncard_sdiff hsub hf', Nat.cast_sub (ncard_le_ncard hsub hf)]
  dsimp only [Function.comp_def]
  ring

/-- In particular the dyadic recovered clock is linear under every positive
scaling of the jump sizes, because the preceding limit uses all thresholds. -/
theorem enum_recovered_scaled {v : CornerPath} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1)
    (hC : ∀ a, P229.SideClock (sidePath v a) t) {b : ℝ} (hb : 0 < b) :
    P230.recov (fun n => b * enumJump v n) (enumBefore v t) = b * t :=
  P230.recov_eq (P230.scaled_tendsto hb (enum_window_limit ht hC))

theorem corner_recovered_scaled {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂cornerLaw z, ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∀ b : ℝ, 0 < b →
      P230.recov (fun n => b * enumJump v n) (enumBefore v t) = b * t := by
  filter_upwards [P229.corner_clock hz] with v hv t ht b hb
  exact enum_recovered_scaled ht (hv t ht) hb

end CriticalFK.P469

#print axioms CriticalFK.P469.enum_window_limit
#print axioms CriticalFK.P469.corner_recovered_scaled
