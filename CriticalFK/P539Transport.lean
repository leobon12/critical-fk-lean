import CriticalFK.S17DefsExtraction

/-! P539: the two passage budgets depend on the tail of the sequence of maps only, and scale with the unit of cost. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open S17

variable {Ω Ω' : Type*} {O : Window} {W : ℕ → Type*}

/-- From some size on the two samples show the same walks, and the costs differ by the factor `c`. -/
def Agree (E : PassageData Ω O W) (ω : Ω) (E' : PassageData Ω' O W) (ω' : Ω') (c : ℝ≥0∞) : Prop :=
  ∀ᶠ j in atTop, E.available ω j = E'.available ω' j ∧ E.draw ω j = E'.draw ω' j ∧ ∀ w, E.cost ω j w = c * E'.cost ω' j w

theorem Agree.symm {E : PassageData Ω O W} {ω : Ω} {E' : PassageData Ω' O W} {ω' : Ω'} {c : ℝ≥0∞} (h : Agree E ω E' ω' c)
    (h0 : c ≠ 0) (ht : c ≠ ∞) : Agree E' ω' E ω c⁻¹ :=
  h.mono fun j ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, fun w => by rw [h3, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]⟩

theorem upper_scale {E : PassageData Ω O W} {ω : Ω} {E' : PassageData Ω' O W} {ω' : Ω'} {c : ℝ≥0∞}
    (h : Agree E ω E' ω' c) (h0 : c ≠ 0) (ht : c ≠ ∞) (p : PortInstruction O) :
    upperPortBudget E ω p = c * upperPortBudget E' ω' p := by
  unfold upperPortBudget
  rw [← ENNReal.limsup_const_mul_of_ne_top ht]
  refine limsup_congr ?_
  filter_upwards [h] with j ⟨h1, h2, h3⟩
  rw [h1, h2, ENNReal.mul_iInf_of_ne h0 ht]
  refine iInf_congr fun w => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  refine iInf_congr fun _ => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ht]
  exact iInf_congr fun _ => h3 w

theorem lower_le {E : PassageData Ω O W} {ω : Ω} {E' : PassageData Ω' O W} {ω' : Ω'} {c : ℝ≥0∞}
    (h : Agree E ω E' ω' c) (ht : c ≠ ∞) (K : Set O) (x y : O) :
    c * lowerProtectedBudget E' ω' K x y ≤ lowerProtectedBudget E ω K x y := by
  refine le_iInf fun r => le_iInf fun w => le_iInf fun hp => ?_
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (p1.tendsto_atTop.eventually h)
  have hs := tendsto_add_atTop_nat N
  have q (n) := hN (n + N) (Nat.le_add_left _ _)
  have hp' : Protected E' ω' (fun n => r (n + N)) (fun n => w (n + N)) K x y := by
    refine ⟨fun a b hab => p1 (Nat.add_lt_add_right hab N), p2, p3, p4, fun n => ?_, ?_, ?_, fun V hV hK => ?_⟩
    · rw [← (q n).1]; exact p5 _
    · simp only [← (q _).2.1]; exact p6.comp hs
    · simp only [← (q _).2.1]; exact p7.comp hs
    · simp only [← (q _).2.1]; exact hs.eventually (p8 V hV hK)
  have h1 : lowerProtectedBudget E' ω' K x y ≤ liminf (fun n => E'.cost ω' (r (n + N)) (w (n + N))) atTop :=
    iInf_le_of_le _ (iInf_le_of_le _ (iInf_le _ hp'))
  refine (mul_le_mul_right h1 c).trans ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top ht]
  simp only [← (q _).2.2]
  exact (Filter.liminf_nat_add (fun n => E.cost ω (r n) (w n)) N).le

theorem lower_scale {E : PassageData Ω O W} {ω : Ω} {E' : PassageData Ω' O W} {ω' : Ω'} {c : ℝ≥0∞}
    (h : Agree E ω E' ω' c) (h0 : c ≠ 0) (ht : c ≠ ∞) (K : Set O) (x y : O) :
    lowerProtectedBudget E ω K x y = c * lowerProtectedBudget E' ω' K x y := by
  refine le_antisymm ?_ (lower_le h ht K x y)
  have h1 := mul_le_mul_right (lower_le (h.symm h0 ht) (ENNReal.inv_ne_top.2 h0) K x y) c
  rwa [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul] at h1

end CriticalFK.P539
