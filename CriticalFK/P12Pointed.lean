import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P12

variable (α : Type*) [MetricSpace α]

structure Weight where
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  lip : ∀ a b, |w a - w b| ≤ 2 * dist a b
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  le_bound : ∀ a, w a ≤ bound

variable {α}

inductive Pointed (W : Weight α)
  | none : Pointed W
  | some : {a : α // 0 < W.w a} → Pointed W

namespace Pointed
variable (W : Weight α)

def height : Pointed W → ℝ
  | none => 0
  | some a => W.w a.val

def pdist : Pointed W → Pointed W → ℝ
  | none, none => 0
  | some a, none => W.w a.val
  | none, some b => W.w b.val
  | some a, some b => min (2 * dist a.val b.val) (W.w a.val + W.w b.val)

lemma pdist_nonneg (p q : Pointed W) : 0 ≤ pdist W p q := by
  cases p <;> cases q <;> simp only [pdist]
  · exact le_rfl
  · exact (W.nonneg _)
  · exact (W.nonneg _)
  · exact le_min (by positivity) (add_nonneg (W.nonneg _) (W.nonneg _))

lemma pdist_self (p : Pointed W) : pdist W p p = 0 := by
  cases p with
  | none => rfl
  | some a => simp [pdist, dist_self, W.nonneg a.val]

lemma pdist_comm (p q : Pointed W) : pdist W p q = pdist W q p := by
  cases p <;> cases q <;> simp [pdist, dist_comm, add_comm]

lemma pdist_triangle (p q r : Pointed W) : pdist W p r ≤ pdist W p q + pdist W q r := by
  cases p with
  | none =>
    cases q with
    | none => simp [pdist]
    | some b =>
      cases r with
      | none => simpa [pdist] using add_nonneg (W.nonneg b.val) (W.nonneg b.val)
      | some c =>
        change W.w c.val ≤ W.w b.val + min (2 * dist b.val c.val) (W.w b.val + W.w c.val)
        rw [add_min, le_min_iff]
        constructor
        · linarith [(abs_le.mp (W.lip b.val c.val)).1]
        · linarith [W.nonneg b.val]
  | some a =>
    cases q with
    | none =>
      cases r with
      | none => simp [pdist]
      | some c => exact min_le_right _ _
    | some b =>
      cases r with
      | none =>
        change W.w a.val ≤ min (2 * dist a.val b.val) (W.w a.val + W.w b.val) + W.w b.val
        rw [min_add, le_min_iff]
        constructor
        · linarith [(abs_le.mp (W.lip a.val b.val)).2]
        · linarith [W.nonneg b.val]
      | some c =>
        change min (2 * dist a.val c.val) (W.w a.val + W.w c.val) ≤
          min (2 * dist a.val b.val) (W.w a.val + W.w b.val) +
          min (2 * dist b.val c.val) (W.w b.val + W.w c.val)
        rw [min_add, add_min, add_min, le_min_iff, le_min_iff, le_min_iff]
        have h₁ := min_le_left (2 * dist a.val c.val) (W.w a.val + W.w c.val)
        have h₂ := min_le_right (2 * dist a.val c.val) (W.w a.val + W.w c.val)
        have h₃ := dist_triangle a.val b.val c.val
        have h₄ := (abs_le.mp (W.lip a.val b.val)).2
        have h₅ := (abs_le.mp (W.lip b.val c.val)).1
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [W.nonneg b.val]⟩⟩

lemma pdist_eq_zero {p q : Pointed W} (h : pdist W p q = 0) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some b => exact (b.property.ne' h).elim
  | some a =>
    cases q with
    | none => exact (a.property.ne' h).elim
    | some b =>
      have he : a.val = b.val := by
        by_contra hne
        have hp : 0 < pdist W (some a) (some b) :=
          lt_min (mul_pos (by norm_num) (dist_pos.mpr hne)) (add_pos a.property b.property)
        exact hp.ne' h
      exact congrArg some (Subtype.ext he)

instance : MetricSpace (Pointed W) where
  dist := pdist W
  dist_self := pdist_self W
  dist_comm := pdist_comm W
  dist_triangle := pdist_triangle W
  eq_of_dist_eq_zero := pdist_eq_zero W

instance : Zero (Pointed W) := ⟨none⟩

@[simp] lemma dist_zero (p : Pointed W) : dist p 0 = height W p := by cases p <;> rfl

lemma height_nonneg (p : Pointed W) : 0 ≤ height W p := by
  rw [← dist_zero]; exact dist_nonneg

lemma height_lipschitz : LipschitzWith 1 (height W) := by
  simpa only [dist_zero] using (LipschitzWith.dist_left (0 : Pointed W))

lemma height_pos_iff (p : Pointed W) : 0 < height W p ↔ p ≠ 0 := by
  rw [← dist_zero, dist_pos]

lemma dist_some_le (a b : {a : α // 0 < W.w a}) :
    dist (some a : Pointed W) (some b : Pointed W) ≤ 2 * dist a.val b.val := min_le_left _ _

lemma dist_le_heights (p q : Pointed W) : dist p q ≤ height W p + height W q := by
  simpa only [dist_zero, dist_comm (0 : Pointed W) q] using dist_triangle p 0 q

def of (a : α) : Pointed W := if h : 0 < W.w a then some ⟨a, h⟩ else none

@[simp] lemma height_of (a : α) : height W (of W a) = W.w a := by
  unfold of
  split_ifs with h
  · rfl
  · exact (le_antisymm (le_of_not_gt h) (W.nonneg a)).symm

lemma of_surjective (a₀ : α) (ha₀ : W.w a₀ = 0) : Function.Surjective (of W) := by
  intro p
  cases p with
  | none => exact ⟨a₀, by simp [of, ha₀]⟩
  | some a => exact ⟨a.val, by simp [of, a.property]⟩

lemma dist_of (a b : α) : dist (of W a) (of W b) =
    min (2 * dist a b) (W.w a + W.w b) := by
  unfold of
  split_ifs with ha hb
  · rfl
  · have hb0 : W.w b = 0 := le_antisymm (le_of_not_gt (by assumption)) (W.nonneg b)
    change W.w a = _
    rw [hb0, add_zero, min_eq_right]
    simpa only [hb0, sub_zero, abs_of_nonneg (W.nonneg a)] using W.lip a b
  · have ha0 : W.w a = 0 := le_antisymm (le_of_not_gt ha) (W.nonneg a)
    change W.w b = _
    rw [ha0, zero_add, min_eq_right]
    simpa only [ha0, zero_sub, abs_neg, abs_of_nonneg (W.nonneg b)] using W.lip a b
  · have ha0 : W.w a = 0 := le_antisymm (le_of_not_gt ha) (W.nonneg a)
    have hb0 : W.w b = 0 := le_antisymm (le_of_not_gt (by assumption)) (W.nonneg b)
    change 0 = _
    simp [ha0, hb0, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg]

lemma of_lipschitz : LipschitzWith 2 (of W) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_of]
  exact min_le_left _ _

lemma complete [CompleteSpace α] (a₀ : α) (ha₀ : W.w a₀ = 0) : CompleteSpace (Pointed W) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro p hp
  have hwc : CauchySeq (fun n => height W (p n)) :=
    (height_lipschitz W).uniformContinuous.comp_cauchySeq hp
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hwc
  have hL0 : 0 ≤ L := ge_of_tendsto hL (Filter.Eventually.of_forall (fun n => height_nonneg W (p n)))
  by_cases hzero : L = 0
  · refine ⟨0, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simpa only [dist_zero, hzero] using hL
  · have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hzero)
    let f : ℕ → α := fun n => (of_surjective W a₀ ha₀ (p n)).choose
    have hf (n : ℕ) : of W (f n) = p n := (of_surjective W a₀ ha₀ (p n)).choose_spec
    have hwf (n : ℕ) : W.w (f n) = height W (p n) := by rw [← hf n, height_of]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually (lt_mem_nhds (show L / 2 < L by linarith)))
    have hfc : CauchySeq f := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hp (min (2 * ε) L) (by positivity)
      refine ⟨max N K, fun n hn m hm => ?_⟩
      have hd := hK n (le_trans (le_max_right _ _) hn) m (le_trans (le_max_right _ _) hm)
      rw [← hf n, ← hf m, dist_of, min_lt_iff] at hd
      rcases hd with hd | hd
      · have hd' := hd.trans_le (min_le_left _ _)
        linarith
      · have hn' := hN n (le_trans (le_max_left _ _) hn)
        have hm' := hN m (le_trans (le_max_left _ _) hm)
        rw [hwf n, hwf m] at hd
        have hd' := hd.trans_le (min_le_right _ _)
        linarith
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hfc
    exact ⟨of W a, ((of_lipschitz W).continuous.tendsto a |>.comp ha).congr hf⟩

lemma secondCountable [SecondCountableTopology α] (a₀ : α) (ha₀ : W.w a₀ = 0) :
    SecondCountableTopology (Pointed W) := by
  haveI : TopologicalSpace.SeparableSpace (Pointed W) :=
    (of_surjective W a₀ ha₀).denseRange.separableSpace (of_lipschitz W).continuous
  infer_instance

lemma close_some (a : {a : α // 0 < W.w a}) (q : Pointed W) {ε : ℝ}
    (hd : dist (some a) q ≤ ε) (ha : ε < W.w a.val / 2) :
    ∃ b : {a : α // 0 < W.w a}, q = some b ∧ dist a b ≤ ε := by
  have hε : 0 ≤ ε := dist_nonneg.trans hd
  cases q with
  | none => change W.w a.val ≤ ε at hd; linarith
  | some b =>
    refine ⟨b, rfl, ?_⟩
    change min (2 * dist a.val b.val) (W.w a.val + W.w b.val) ≤ ε at hd
    rcases min_le_iff.mp hd with hd | hd
    · change dist a.val b.val ≤ ε
      linarith
    · linarith [W.nonneg b.val]

end Pointed
end CriticalFK.P12
