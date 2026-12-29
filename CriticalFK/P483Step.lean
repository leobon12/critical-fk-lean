import CriticalFK.P483Drift
import CriticalFK.P161PeelLaw
import CriticalFK.P73Proofs
import CriticalFK.P82Smooth
import CriticalFK.P77
import CriticalFK.P75SpectralIdentification
import CriticalFK.P76ResolventFromRecursion

/-! P483: the drift of P483Drift for the peeling kernel itself, no hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483
open F10 F14 S08 P161

theorem recursion : S03.E3_3 := P73.E3_3_of
theorem disk_bounds : S03.U3_criticalDisk := P75.U3_criticalDisk_of recursion
theorem endpoint : S03.U3_endpoint := P77.U3_endpoint_of
  (P76.U3_hilbertSetup_of (P76.U3_resolvent_of disk_bounds recursion)) disk_bounds

lemma gTilde_nonneg (i : ℕ) : 0 ≤ S03.gTilde i := by
  have := P75.cStar_pos
  unfold S03.gTilde S03.g; positivity

theorem exists_weights : ∃ C₁ C₂, Weights C₁ C₂ := by
  obtain ⟨h1, -, ⟨C₁, C₂, hc1, hc2, h⟩, -⟩ := disk_bounds
  exact ⟨C₁, C₂, hc1, hc2, fun i => (h1 i).2.2, gTilde_nonneg, fun p => (h p).1, fun p => (h p).2,
    (P82.U3_smooth_of endpoint disk_bounds).2.1⟩

lemma summable_f : Summable S03.f := by
  have h : ∑' p, ENNReal.ofReal (S03.f p) ≠ ⊤ := by
    have := nu_sum recursion
    unfold nu at this; rw [this]; norm_num
  exact (ENNReal.summable_toReal h).congr fun p => ENNReal.toReal_ofReal (f_pos recursion p).le

lemma gTilde_zero : S03.gTilde 0 = 0 := by simp [S03.gTilde, S03.g, S03.gasketWeight]

lemma face_weight (k : ℕ) : (1 / 8 : ℝ≥0∞) * runMass (k + 1) = ENNReal.ofReal (S03.gTilde (k + 1) / 16) := by
  rw [← side_face_E recursion, side_face, cStar_inv_sq]; congr 1; ring

lemma bridge_weight (j : ℕ) : (1 / 8 : ℝ≥0∞) * nu j = ENNReal.ofReal (S03.f j / 8) := by
  rw [← side_bridge_E, side_bridge, cStar_inv_sq]; congr 1; ring

/-- Both kinds of letters of one side in one sum. -/
lemma sum_letters {Φ : ℕ → ℝ} (hΦ : ∀ p, 0 ≤ Φ p) (S x : ℕ) :
    ((∑' j : ℕ, ENNReal.ofReal (S03.f j / 8 * (if j + 2 ≤ x then Φ (S - 2 - j) else 0))) +
      ∑' k : ℕ, ENNReal.ofReal (S03.gTilde (k + 1) / 16 * Φ (S + (k + 1) - 2))) =
      ∑' i, ENNReal.ofReal (term Φ S x i) := by
  have h1 : ∀ i, ENNReal.ofReal (term Φ S x i) =
      ENNReal.ofReal (S03.f i / 8 * (if i + 2 ≤ x then Φ (S - 2 - i) else 0)) +
        ENNReal.ofReal (S03.gTilde i / 16 * (if 1 ≤ i then Φ (S + i - 2) else 0)) := by
    intro i
    have := (f_pos recursion i).le
    have := gTilde_nonneg i
    refine ENNReal.ofReal_add (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_) <;>
      · split_ifs; exacts [hΦ _, le_rfl]
  simp_rw [h1]
  rw [ENNReal.tsum_add]
  congr 1
  rw [tsum_eq_zero_add' (f := fun i =>
    ENNReal.ofReal (S03.gTilde i / 16 * (if 1 ≤ i then Φ (S + i - 2) else 0))) ENNReal.summable]
  simp

lemma mass_half : HasSum (fun i => S03.f i / 8 + S03.gTilde i / 16) (1 / 2) := by
  have h : ∑' i, ENNReal.ofReal (S03.f i / 8 + S03.gTilde i / 16) = 1 / 2 := by
    rw [← side_sum recursion, tsum_int]
    simp_rw [side_bridge_E, side_face_E recursion, bridge_weight, face_weight]
    have h1 : ∀ i, ENNReal.ofReal (S03.f i / 8 + S03.gTilde i / 16) =
        ENNReal.ofReal (S03.f i / 8) + ENNReal.ofReal (S03.gTilde i / 16) := fun i => by
      have := (f_pos recursion i).le
      have := gTilde_nonneg i
      exact ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [h1]
    rw [ENNReal.tsum_add, tsum_eq_zero_add' (f := fun i => ENNReal.ofReal (S03.gTilde i / 16))
      ENNReal.summable, gTilde_zero]
    simp
  have h2 := ENNReal.hasSum_toReal (f := fun i => ENNReal.ofReal (S03.f i / 8 + S03.gTilde i / 16))
    (by rw [h]; simp)
  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top), h] at h2
  convert h2 using 1
  · funext i
    have := (f_pos recursion i).le
    have := gTilde_nonneg i
    exact (ENNReal.toReal_ofReal (by positivity)).symm
  · simp

lemma perimeter_two (b : SideLengths) : 2 ≤ b.perimeter := by unfold SideLengths.perimeter; omega
lemma get_le (b : SideLengths) (a : Side) : b.get a + 2 ≤ b.perimeter := by
  cases a <;> simp only [SideLengths.get, SideLengths.perimeter] <;> omega

/-- A value of the new perimeter, divided by `f`. -/
def lift (Φ : ℕ → ℝ) (c : SideLengths) : ℝ≥0∞ := ENNReal.ofReal (Φ c.perimeter / S03.f c.perimeter)

lemma ratio_mul {p q : ℕ} {x : ℝ} :
    ENNReal.ofReal (S03.f p / S03.f q) * ENNReal.ofReal (x / S03.f p) = ENNReal.ofReal (x / S03.f q) := by
  have h1 := f_pos recursion p
  have h2 := f_pos recursion q
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

lemma cont_bridge' (Φ : ℕ → ℝ) (b : SideLengths) (a : Side) (j : ℕ) :
    cont b (lift Φ) (moveStep (a, -(j : ℤ) - 2)) =
      if j + 2 ≤ b.get a then ENNReal.ofReal (Φ (b.perimeter - 2 - j) / S03.f b.perimeter) else 0 := by
  have hm : moveStep (a, -(j : ℤ) - 2) = .bridge a j := by
    rw [moveStep, ite_eq_left (by dsimp only; omega)]; congr 1; dsimp only; omega
  rw [hm]
  unfold cont
  simp only [lengthStep]
  by_cases h : j + 2 ≤ b.get a
  · simp only [h, ite_true, lift]
    rw [ratio_mul]
    congr 3
    cases a <;> simp only [SideLengths.get, SideLengths.set, SideLengths.perimeter] at h ⊢ <;> omega
  · simp [h]

lemma cont_ring_le' (Φ : ℕ → ℝ) (b : SideLengths) (a : Side) (k : ℕ) :
    cont b (lift Φ) (moveStep (a, (k : ℤ) - 1)) ≤
      ENNReal.ofReal (Φ (b.perimeter + (k + 1) - 2) / S03.f b.perimeter) := by
  have hm : moveStep (a, (k : ℤ) - 1) = .face a (List.replicate (k + 1) 0) := by
    rw [moveStep, ite_eq_right (by dsimp only; omega)]; congr 2; dsimp only; omega
  rw [hm]
  unfold cont
  simp only [lengthStep, List.length_replicate]
  by_cases h : 0 < k + 1 ∧ 2 ≤ b.get a + (k + 1)
  · simp only [h, and_self, ite_true, lift]
    rw [ratio_mul]
    apply le_of_eq; congr 3
    cases a <;> simp only [SideLengths.get, SideLengths.set, SideLengths.perimeter] at h ⊢ <;> omega
  · rw [ite_eq_right h]; exact zero_le

/-- The mean of a function of the successor. -/
def next (b : SideLengths) (H : SideLengths → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : Step, match lengthStep b s with | none => 0 | some c => peelStepMass b s * H c

lemma next_mono {b : SideLengths} {H K : SideLengths → ℝ≥0∞} (h : ∀ c, H c ≤ K c) : next b H ≤ next b K := by
  refine ENNReal.tsum_le_tsum fun s => ?_
  cases lengthStep b s with
  | none => exact le_rfl
  | some c => exact mul_le_mul_right (h c) _

lemma next_mul (b : SideLengths) (H : SideLengths → ℝ≥0∞) (k : ℝ≥0∞) :
    next b (fun c => k * H c) = k * next b H := by
  unfold next
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  cases lengthStep b s with
  | none => simp
  | some c => simp only; ring

lemma next_one_le (b : SideLengths) : next b (fun _ => 1) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (stepLaw_le_one recursion b)
  rw [peelStepLaw, Measure.sum_apply _ MeasurableSet.univ, next]
  refine tsum_congr fun s => ?_
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  unfold peelStepMass
  cases lengthStep b s <;> simp

/-- One step of the peeling against `Φ / f`. -/
theorem next_lift_le {Φ : ℕ → ℝ} (hΦ : ∀ p, 0 ≤ Φ p) (b : SideLengths) :
    next b (lift Φ) ≤ ∑' a : Side, (∑' i, ENNReal.ofReal (term Φ b.perimeter (b.get a) i)) *
      ENNReal.ofReal (1 / S03.f b.perimeter) := by
  have h1 : next b (lift Φ) = ∑' a : RawMove, ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a) *
      cont b (lift Φ) (moveStep a) := by
    have h : ∀ s : Step, (match lengthStep b s with | none => 0 | some c => peelStepMass b s * lift Φ c) =
        ∑' a : RawMove, if forgetStep s = a then stepTerm b (lift Φ) s else 0 := by
      intro s
      rw [tsum_eq_single (forgetStep s) (fun a ha => ite_eq_right (Ne.symm ha)), ite_eq_left rfl]
      exact stepMass_eq recursion b _ s
    rw [next, tsum_congr h, ENNReal.tsum_comm]
    exact tsum_congr fun a => step_sum recursion b _ a
  rw [h1, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun a => ?_
  have hS := f_pos recursion b.perimeter
  have hd : ∀ x y : ℝ, 0 ≤ x → ENNReal.ofReal x * ENNReal.ofReal (y / S03.f b.perimeter) =
      ENNReal.ofReal (x * y) * ENNReal.ofReal (1 / S03.f b.perimeter) := fun x y hx => by
    rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul' (by positivity)]; congr 1; ring
  rw [tsum_int, ← sum_letters hΦ, add_mul, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine add_le_add (ENNReal.tsum_le_tsum fun j => ?_) (ENNReal.tsum_le_tsum fun k => ?_)
  · simp only [moveWeight]
    rw [side_bridge_E, bridge_weight, cont_bridge']
    have := (f_pos recursion j).le
    split_ifs
    · rw [hd _ _ (by positivity)]
    · simp
  · simp only [moveWeight]
    rw [side_face_E recursion, face_weight, ← hd _ _ (by have := gTilde_nonneg (k + 1); positivity)]
    exact mul_le_mul_right (cont_ring_le' Φ b a k) _

end CriticalFK.P483
