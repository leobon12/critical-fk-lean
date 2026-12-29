import CriticalFK.F14RingPair
import CriticalFK.F14AlphabetSums

namespace CriticalFK.F14
open scoped ENNReal

def diskConstructorEquiv : DiskCode ≃
    Unit ⊕ (DiskCode × DiskCode) ⊕
      (DiskCode × DiskCode × Side × List ℕ × ℕ) where
  toFun
    | .point => .inl ()
    | .bridge a b => .inr (.inl (a, b))
    | .ring p s ns a b => .inr (.inr (a, b, s, ns, p))
  invFun
    | .inl _ => .point
    | .inr (.inl (a, b)) => .bridge a b
    | .inr (.inr (a, b, s, ns, p)) => .ring p s ns a b
  left_inv := by intro d; cases d <;> rfl
  right_inv := by
    intro x
    rcases x with u | ab | ⟨a, b, s, ns, p⟩
    · cases u; rfl
    · rcases ab with ⟨a, b⟩; rfl
    · rfl

theorem tsum_diskConstructor (f : DiskCode → ℝ≥0∞) :
    (∑' d, f d) = f .point + (∑' a, ∑' b, f (.bridge a b)) +
      ∑' a, ∑' b, ∑' s, ∑' ns, ∑' p, f (.ring p s ns a b) := by
  rw [← diskConstructorEquiv.symm.tsum_eq f]
  simp only [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  change f .point + ((∑' ab : DiskCode × DiskCode, f (.bridge ab.1 ab.2)) +
    (∑' x : DiskCode × DiskCode × Side × List ℕ × ℕ,
      f (.ring x.2.2.2.2 x.2.2.1 x.2.2.2.1 x.1 x.2.1))) = _
  simp only [ENNReal.tsum_prod']
  rw [add_assoc]

def RingCompatible (p : ℕ) (ns : List ℕ) (a b : DiskCode) : Prop :=
  0 < p ∧ 0 < ns.length ∧ a.perimeter = ns.sum ∧ b.perimeter + 2 = p + ns.length

noncomputable instance (p : ℕ) (ns : List ℕ) (a b : DiskCode) :
    Decidable (RingCompatible p ns a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

noncomputable def diskLayer (w : DiskCode → ℝ≥0∞) : DiskCode → ℝ≥0∞
  | .point => 1
  | .bridge a b => (8 : ℝ≥0∞)⁻¹ * w a * w b
  | .ring p _ ns a b => if RingCompatible p ns a b then
      (8 : ℝ≥0∞)⁻¹ * runWeight ns * w a * w b else 0

theorem diskLayer_ring_perimeter (w : DiskCode → ℝ≥0∞) (s : Side)
    (ns : List ℕ) (a b : DiskCode) :
    (∑' p, diskLayer w (.ring p s ns a b)) =
      (8 : ℝ≥0∞)⁻¹ *
        (if 0 < ns.length ∧ ns.sum = a.perimeter ∧ ns.length ≤ b.perimeter + 1
          then runWeight ns else 0) * w a * w b := by
  by_cases h : 0 < ns.length ∧ ns.sum = a.perimeter ∧ ns.length ≤ b.perimeter + 1
  · rw [if_pos h, tsum_eq_single (b.perimeter + 2 - ns.length)]
    · have hc : RingCompatible (b.perimeter + 2 - ns.length) ns a b :=
        ⟨by omega, h.1, h.2.1.symm, by omega⟩
      rw [diskLayer, if_pos hc]
    · intro p hp
      have hn : ¬ RingCompatible p ns a b := by
        intro hc
        unfold RingCompatible at hc
        omega
      simp [diskLayer, hn]
  · have hn (p : ℕ) : ¬ RingCompatible p ns a b := by
      intro hc
      apply h
      unfold RingCompatible at hc
      exact ⟨hc.2.1, hc.2.2.1.symm, by omega⟩
    simp [diskLayer, hn, h]

theorem diskLayer_ring_sum (w : DiskCode → ℝ≥0∞) (a b : DiskCode) :
    (∑' s, ∑' ns, ∑' p, diskLayer w (.ring p s ns a b)) =
      (8 : ℝ≥0∞)⁻¹ * (2 * ringPairFactor a.perimeter b.perimeter * w a * w b) := by
  simp only [diskLayer_ring_perimeter, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  change ((∑' s : Side, (8 : ℝ≥0∞)⁻¹) * ringPairFactor a.perimeter b.perimeter) * w a * w b = _
  rw [tsum_side]
  ring

/-- Summing over the boundary removes the ring asymmetry: swapping the
two child disks pairs the complementary geometric races. -/
theorem diskLayer_sum (w : DiskCode → ℝ≥0∞) :
    (∑' d, diskLayer w d) = 1 + (4 : ℝ≥0∞)⁻¹ * (∑' d, w d) ^ 2 := by
  rw [tsum_diskConstructor]
  simp only [diskLayer_ring_sum, ENNReal.tsum_mul_left]
  rw [ringPairFactor_weighted]
  have hb : (∑' a, ∑' b, diskLayer w (.bridge a b)) =
      (8 : ℝ≥0∞)⁻¹ * (∑' d, w d) ^ 2 := by
    simp only [diskLayer, mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]
  rw [hb]
  change 1 + 8⁻¹ * (∑' d, w d) ^ 2 + 8⁻¹ * (∑' d, w d) ^ 2 = _
  rw [add_assoc, ← add_mul]
  congr 2
  have h8 : (8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [h8, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

end CriticalFK.F14
