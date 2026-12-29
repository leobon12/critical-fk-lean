import CriticalFK.P480Run
import CriticalFK.P160StepMass
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! P480: the probability of one peeling step with given pieces. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48 F14 S03

instance : Countable Step := P160.stepEquiv.symm.injective.countable
instance : Countable S08.SideLengths :=
  Function.Injective.countable (f := fun b : S08.SideLengths => (b.left, b.right))
    fun b c h => by cases b; cases c; simpa using h

theorem crit_self (D : S08.Filling) : crit D.1 {D} = fWeight D / diskPartition D.1 X := by
  rw [crit, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have : (Sigma.mk D.1 : Disk D.1 → S08.Filling) ⁻¹' {D} = {D.2} := by
    ext E; constructor
    · intro h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · rintro rfl; rfl
  rw [this, criticalDisk, P71.boltzmann_atom]; rfl

theorem crit_other {p : ℕ} {D : S08.Filling} (h : D.1 ≠ p) : crit p {D} = 0 := by
  rw [crit, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have : (Sigma.mk p : Disk p → S08.Filling) ⁻¹' {D} = ∅ := by
    ext E
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro rfl; exact h rfl
  rw [this, measure_empty]

theorem crit_atom {p : ℕ} {D : S08.Filling} (h : D.1 = p) : crit p {D} = fWeight D / diskPartition p X := by
  subst h; exact crit_self D

theorem crit_sum (p : ℕ) : ∑' D, crit p {D} = 1 := by
  have h := lintegral_countable' (μ := crit p) (fun _ => (1 : ℝ≥0∞))
  simpa using h.symm

/-- The coin allows the step. -/
def fitSet (a : Step) : Set unitInterval := {u | Fits (coin u) a}

theorem coin_measurable : Measurable coin := by
  unfold coin
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const measurable_const

theorem fitSet_measurable (a : Step) : MeasurableSet (fitSet a) :=
  coin_measurable (t := {s | Fits s a}) .of_discrete

theorem half_left : (volume : Measure unitInterval) {u | (u : ℝ) < 1 / 2} = 1 / 2 := by
  have h := unitInterval.volume_Iio ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  exact h.trans h2

theorem half_right : (volume : Measure unitInterval) {u | ¬ (u : ℝ) < 1 / 2} = 1 / 2 := by
  have h := prob_compl_eq_one_sub (μ := (volume : Measure unitInterval)) (s := {u | (u : ℝ) < 1 / 2})
    (measurableSet_lt measurable_subtype_coe measurable_const)
  rw [half_left] at h
  exact h.trans (by rw [one_div, ENNReal.one_sub_inv_two])

theorem fit_bridge (s : Side) (j : ℕ) : (volume : Measure unitInterval) (fitSet (.bridge s j)) = 1 := by
  rw [show fitSet (.bridge s j) = univ from eq_univ_of_forall fun _ => trivial]; exact measure_univ

theorem fit_face (s : Side) (r : List ℕ) : (volume : Measure unitInterval) (fitSet (.face s r)) = 1 / 2 := by
  cases s
  · rw [← half_left]; congr 1; ext u
    exact (coin_iff u .left).symm.trans (by simp)
  · rw [← half_right]; congr 1; ext u
    exact (coin_iff u .right).symm.trans (by simp)

theorem face_mass_eq {b c : S08.SideLengths} {s : Side} {r : List ℕ} (hc : S08.lengthStep b (.face s r) = some c) :
    S08.peelStepMass b (.face s r) = ENNReal.ofReal X ^ (r.length + r.sum) *
      (diskPartition r.sum X * diskPartition c.perimeter X) / diskPartition b.perimeter X := by
  obtain ⟨h0, h1, h2⟩ := step_perimeter hc
  simp only [S08.peelStepMass, hc, S08.markedWeight, h0, ite_true]
  set k := r.length
  set l := r.sum
  set q := c.perimeter
  set p := b.perimeter
  have hcs := P75.cStar_pos
  have hX : 0 < X := P75.X_pos
  have e : cStar⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (k + l) * f l * f q / f p = X ^ (k + l) * (F l X * F q X / F p X) := by
    have hcp : cStar ^ (-(p:ℤ)) =
        cStar ^ (-2 : ℤ) * cStar ^ (k + l) * cStar ^ (-(l:ℤ)) * cStar ^ (-(q:ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hcs.ne', ← zpow_add₀ hcs.ne', ← zpow_add₀ hcs.ne']
      congr 1; push_cast; omega
    have e2 : cStar⁻¹ ^ 2 = cStar ^ (-2 : ℤ) := by
      rw [zpow_neg, inv_pow]; norm_cast
    unfold f
    rw [hcp, P160.half_eq, mul_pow, e2]
    set c1 := cStar ^ (-2 : ℤ)
    set c2 := cStar ^ (k + l)
    set c3 := cStar ^ (-(l:ℤ))
    set c4 := cStar ^ (-(q:ℤ))
    have hne : c1 * c2 * c3 * c4 ≠ 0 := by positivity
    rw [show c1 * (c2 * X ^ (k + l)) * (c3 * F l X) * (c4 * F q X) =
      (c1 * c2 * c3 * c4) * (X ^ (k + l) * (F l X * F q X)) by ring,
      mul_div_mul_left _ _ hne, mul_div_assoc]
  rw [e, ENNReal.ofReal_mul (by positivity), P160.ofReal_ratio P73.E3_3_of, ENNReal.ofReal_pow hX.le]
  exact (mul_div_assoc _ _ _).symm

/-- The step mass is coin times weight times the partition functions of the two pieces. -/
theorem mass_eq {b c : S08.SideLengths} {a : Step} (hc : S08.lengthStep b a = some c) :
    S08.peelStepMass b a = volume (fitSet a) * stepWeight a *
      (diskPartition a.child X * diskPartition c.perimeter X) / diskPartition b.perimeter X := by
  have hp := step_perimeter hc
  rcases a with ⟨s, j⟩ | ⟨s, r⟩
  · dsimp only at hp
    rw [P160.bridge_mass P73.E3_3_of, ite_eq_left hp.1, fit_bridge, stepWeight, one_mul, one_mul,
      show b.perimeter - 2 - j = c.perimeter by omega]; rfl
  · rw [face_mass_eq hc, fit_face, stepWeight, ← mul_assoc (1 / 2 : ℝ≥0∞) 2,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]; rfl

theorem Z_ne_zero (p : ℕ) : diskPartition p X ≠ 0 := P84.partition_ne_zero P73.E3_3_of p
theorem Z_ne_top (p : ℕ) : diskPartition p X ≠ ⊤ := P84.partition_finite P73.U3_gasketWeights_of p

/-- **One step.** The probability of the disk which has the step `a` with the pieces `C`, `E`, and of the coin. -/
theorem step_atom {D C E : S08.Filling} {a : Step} {b c : S08.SideLengths} (hD : D.1 = b.perimeter)
    (hc : S08.lengthStep b a = some c) (h : FAttach D a C E) :
    crit b.perimeter {D} * volume (fitSet a) = S08.peelStepMass b a * (crit a.child {C} * crit c.perimeter {E}) := by
  rw [crit_atom hD, crit_atom h.child, crit_atom (h.survivor hD hc), mass_eq hc, h.weight]
  have h1 := ENNReal.mul_inv_cancel (Z_ne_zero a.child) (Z_ne_top a.child)
  have h2 := ENNReal.mul_inv_cancel (Z_ne_zero c.perimeter) (Z_ne_top c.perimeter)
  simp only [div_eq_mul_inv]
  generalize diskPartition a.child X = x at *
  generalize diskPartition c.perimeter X = y at *
  calc _ = volume (fitSet a) * stepWeight a * (fWeight C * fWeight E) * (diskPartition b.perimeter X)⁻¹ := by ring
    _ = volume (fitSet a) * stepWeight a * (fWeight C * fWeight E) * (diskPartition b.perimeter X)⁻¹ *
        ((x * x⁻¹) * (y * y⁻¹)) := by rw [h1, h2, one_mul, mul_one]
    _ = _ := by ring

end CriticalFK.P480
