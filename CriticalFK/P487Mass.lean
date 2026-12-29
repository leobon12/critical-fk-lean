import CriticalFK.P487Attach
import CriticalFK.P73Proofs
import CriticalFK.P160StepMass
import CriticalFK.P182Law

/-! The law of the parts after one step of the peeling, as an upper bound. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
namespace CriticalFK.P487
open S03 Function I01 S08 S48 F14

/-- The critical disk of perimeter `p`, as a filling. -/
def crit (p : ℕ) : Measure Filling := (criticalDisk p).map (Sigma.mk p : S03.Disk p → Filling)

instance crit_prob (p : ℕ) : IsProbabilityMeasure (crit p) := by
  have := P182.criticalDisk_prob (P182.criticalFinite_of P73.E3_3_of) p
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this

/-- The restriction to a perimeter. -/
def at_ (p : ℕ) (S : Set Filling) : Set Filling := {T | T.1 = p ∧ T ∈ S}

theorem crit_mul (p : ℕ) (S : Set Filling) :
    crit p S * diskPartition p X = ∑' T : at_ p S, wt T.1 := by
  obtain ⟨h0, h1, -⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of p
  let j : Sigma.mk p ⁻¹' S ≃ at_ p S :=
    { toFun := fun D => ⟨⟨p, D.1⟩, rfl, D.2⟩
      invFun := fun T => ⟨T.2.1 ▸ T.1.2, by
        obtain ⟨⟨q, D⟩, rfl, h⟩ := T; exact h⟩
      left_inv := fun D => rfl
      right_inv := fun T => by obtain ⟨⟨q, D⟩, rfl, h⟩ := T; rfl }
  rw [crit, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete (s := S)),
    ← j.tsum_eq (fun T => wt T.1), ← Measure.tsum_indicator_apply_singleton _ _
      (MeasurableSet.of_discrete (s := Sigma.mk p ⁻¹' S)), ← tsum_subtype, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun D => ?_
  rw [criticalDisk, P71.boltzmann_atom, ENNReal.div_mul_cancel h0.ne' h1]
  rfl

/-- The probability of the side of the ring. -/
def coin : Step → ℝ≥0∞
  | .bridge _ _ => 1
  | .face _ _ => 1 / 2

theorem face_mass_eq (b : SideLengths) (s : Side) (r : List ℕ)
    (h : 0 < r.length ∧ 2 ≤ b.get s + r.length) :
    peelStepMass b (.face s r) = ENNReal.ofReal S03.X ^ (r.length + r.sum) *
      (diskPartition r.sum X * diskPartition (b.perimeter + r.length - 2) X) /
        diskPartition b.perimeter X := by
  have hp := P160.get_perimeter b s
  have hq : (b.set s (b.get s + r.length - 2)).perimeter = b.perimeter + r.length - 2 := by
    rw [P160.set_perimeter]; omega
  simp only [peelStepMass, lengthStep, h, and_self, ite_true, markedWeight, hq]
  set k := r.length
  set l := r.sum
  set q := b.perimeter + k - 2
  set p := b.perimeter
  have hq' : q + 2 = p + k := by omega
  have hc := P75.cStar_pos
  have hX : 0 < S03.X := P75.X_pos
  have e : S03.cStar⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (k + l) * S03.f l * S03.f q / S03.f p =
      S03.X ^ (k + l) * (S03.F l S03.X * S03.F q S03.X / S03.F p S03.X) := by
    have hcp : S03.cStar ^ (-(p:ℤ)) =
        S03.cStar ^ (-2 : ℤ) * S03.cStar ^ (k + l) * S03.cStar ^ (-(l:ℤ)) *
          S03.cStar ^ (-(q:ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hc.ne', ← zpow_add₀ hc.ne', ← zpow_add₀ hc.ne']
      congr 1; push_cast; omega
    have e2 : S03.cStar⁻¹ ^ 2 = S03.cStar ^ (-2 : ℤ) := by
      rw [zpow_neg, inv_pow]; norm_cast
    unfold S03.f
    rw [hcp, P160.half_eq, mul_pow, e2]
    set c1 := S03.cStar ^ (-2 : ℤ)
    set c2 := S03.cStar ^ (k + l)
    set c3 := S03.cStar ^ (-(l:ℤ))
    set c4 := S03.cStar ^ (-(q:ℤ))
    have hne : c1 * c2 * c3 * c4 ≠ 0 := by positivity
    rw [show c1 * (c2 * S03.X ^ (k + l)) * (c3 * S03.F l S03.X) * (c4 * S03.F q S03.X) =
      (c1 * c2 * c3 * c4) * (S03.X ^ (k + l) * (S03.F l S03.X * S03.F q S03.X)) by ring,
      mul_div_mul_left _ _ hne, mul_div_assoc]
  rw [e, ENNReal.ofReal_mul (by positivity), P160.ofReal_ratio P73.E3_3_of, ENNReal.ofReal_pow hX.le]
  exact (mul_div_assoc _ _ _).symm

theorem step_mass {b c : SideLengths} {a : Step} (hc : lengthStep b a = some c) :
    coin a * (stepWt a * (diskPartition a.child X * diskPartition c.perimeter X)) =
      peelStepMass b a * diskPartition b.perimeter X := by
  obtain ⟨h0, h1, -⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of b.perimeter
  have half : ∀ z : ℝ≥0∞, 1 / 2 * (2 * z) = z := fun z => by
    rw [← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), one_mul]
  rcases a with ⟨s, j⟩ | ⟨s, runs⟩
  · have hj : j + 2 ≤ b.get s := by
      by_contra h; simp [lengthStep, h] at hc
    have h2 := P160.get_perimeter b s
    have h3 : c.perimeter = b.perimeter - 2 - j := by
      simp only [lengthStep, hj, ite_true, Option.some.injEq] at hc
      rw [← hc, P160.set_perimeter]; omega
    rw [P160.bridge_mass P73.E3_3_of, ENNReal.div_mul_cancel h0.ne' h1, ite_eq_left hj, h3]
    simp only [coin, stepWt, one_mul]; rfl
  · obtain ⟨h, rfl⟩ := step_face hc
    have h2 := P160.get_perimeter b s
    rw [face_mass_eq b s runs h, ENNReal.div_mul_cancel h0.ne' h1, P160.set_perimeter,
      show b.get s + runs.length - 2 + b.get s.other + 2 = b.perimeter + runs.length - 2 by omega]
    simp only [coin, stepWt, mul_assoc]
    exact half _

/-- One step: the detached disk and the survivor are at most as likely as independent critical disks. -/
theorem one_step {b c : SideLengths} {a : Step} (hc : lengthStep b a = some c)
    (S₁ S₂ : Set Filling) :
    coin a * crit b.perimeter {T | ∃ C E : Piece T, Attach T a C E ∧ C.filling ∈ S₁ ∧
      E.filling ∈ S₂} ≤ peelStepMass b a * (crit a.child S₁ * crit c.perimeter S₂) := by
  obtain ⟨h0, h1, -⟩ := P75.critical_finite_positive_of_recursion P73.E3_3_of b.perimeter
  set G : Set Filling := {T | ∃ C E : Piece T, Attach T a C E ∧ C.filling ∈ S₁ ∧ E.filling ∈ S₂}
  have hG : ∀ T : at_ b.perimeter G, ∃ y : at_ a.child S₁ × at_ c.perimeter S₂, ∃ C E : Piece T.1,
      Attach T.1 a C E ∧ C.filling = y.1.1 ∧ E.filling = y.2.1 := by
    rintro ⟨T, hT, C, E, h, hC, hE⟩
    exact ⟨(⟨C.filling, attach_child h, hC⟩, ⟨E.filling, attach_survivor h hT hc, hE⟩), C, E, h,
      rfl, rfl⟩
  choose φ hφ using hG
  have hinj : Injective φ := by
    intro T T' h
    obtain ⟨C, E, h1, h2, h3⟩ := hφ T
    obtain ⟨C', E', h1', h2', h3'⟩ := hφ T'
    refine Subtype.ext (attach_unique h1 h1' (T.2.1.trans T'.2.1.symm) ?_ ?_ ?_)
    · rw [T.2.1]; simp [SideLengths.perimeter]
    · rw [h2, h2', h]
    · rw [h3, h3', h]
  have key : crit b.perimeter G * diskPartition b.perimeter X ≤
      stepWt a * ((crit a.child S₁ * diskPartition a.child X) *
        (crit c.perimeter S₂ * diskPartition c.perimeter X)) := by
    rw [crit_mul, crit_mul, crit_mul, ← ENNReal.tsum_mul_right]
    simp only [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod (f := fun (x : at_ a.child S₁) (y : at_ c.perimeter S₂) =>
      stepWt a * (wt x.1 * wt y.1))]
    refine le_trans (ENNReal.tsum_le_tsum fun T => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
    obtain ⟨C, E, h1, h2, h3⟩ := hφ T
    have := attach_wt h1
    rwa [h2, h3] at this
  refine (ENNReal.mul_le_mul_iff_left h0.ne' h1).1 ?_
  calc coin a * crit b.perimeter G * diskPartition b.perimeter X
      ≤ coin a * (stepWt a * ((crit a.child S₁ * diskPartition a.child X) *
        (crit c.perimeter S₂ * diskPartition c.perimeter X))) := by
        rw [mul_assoc]; gcongr
    _ = (coin a * (stepWt a * (diskPartition a.child X * diskPartition c.perimeter X))) *
        (crit a.child S₁ * crit c.perimeter S₂) := by ring
    _ = _ := by rw [step_mass hc]; ring

#print axioms one_step
end CriticalFK.P487
