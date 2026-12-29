import CriticalFK.P161Peel

/-! Summing the run marks out of finite peeling words; telescoping of the likelihood. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators Classical
namespace CriticalFK.P161
open F10 F14 S08

lemma tsum_step (h : Step → ℝ≥0∞) :
    ∑' s, h s = (∑' p : Side × ℕ, h (.bridge p.1 p.2)) + ∑' p : Side × List ℕ, h (.face p.1 p.2) := by
  let e : (Side × ℕ) ⊕ (Side × List ℕ) ≃ Step :=
    { toFun := fun x => match x with | .inl p => .bridge p.1 p.2 | .inr p => .face p.1 p.2
      invFun := fun s => match s with | .bridge a j => .inl (a, j) | .face a r => .inr (a, r)
      left_inv := by rintro (⟨a, j⟩ | ⟨a, r⟩) <;> rfl
      right_inv := by rintro (⟨a, j⟩ | ⟨a, r⟩) <;> rfl }
  rw [← e.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  rfl

/-- Contribution of the successor lengths: zero if the target is reached. -/
def cont (b : SideLengths) (Φ : SideLengths → ℝ≥0∞) (s : Step) : ℝ≥0∞ :=
  match lengthStep b s with
  | none => 0
  | some c => ENNReal.ofReal (S03.f c.perimeter / S03.f b.perimeter) * Φ c

def stepTerm (b : SideLengths) (Φ : SideLengths → ℝ≥0∞) (s : Step) : ℝ≥0∞ :=
  ENNReal.ofReal (markedWeight s) * cont b Φ s

lemma marked_nonneg (hr : S03.E3_3) (s : Step) : 0 ≤ markedWeight s := by
  cases s with
  | bridge a j => have := f_pos hr j; simp only [markedWeight]; positivity
  | face a r =>
    have := f_pos hr r.sum
    simp only [markedWeight]; split_ifs <;> positivity

lemma stepMass_eq (hr : S03.E3_3) (b : SideLengths) (Φ : SideLengths → ℝ≥0∞) (s : Step) :
    (match lengthStep b s with | none => 0 | some c => peelStepMass b s * Φ c) =
      stepTerm b Φ s := by
  unfold stepTerm cont peelStepMass
  cases h : lengthStep b s with
  | none => simp
  | some c =>
    simp only
    rw [mul_div_assoc, ENNReal.ofReal_mul (marked_nonneg hr s), mul_assoc]

lemma cont_face (b : SideLengths) (Φ : SideLengths → ℝ≥0∞) (a : Side) {r r' : List ℕ}
    (h : r.length = r'.length) : cont b Φ (.face a r) = cont b Φ (.face a r') := by
  simp only [cont, lengthStep, h]

lemma step_bridge (b : SideLengths) (Φ : SideLengths → ℝ≥0∞) (a : Side) (j : ℕ) :
    (∑' s, if forgetStep s = (a, -(j : ℤ) - 2) then stepTerm b Φ s else 0) =
      ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde (a, -(j : ℤ) - 2)) *
        cont b Φ (moveStep (a, -(j : ℤ) - 2)) := by
  have hm : moveStep (a, -(j : ℤ) - 2) = .bridge a j := by
    rw [moveStep, ite_eq_left (by dsimp only; omega)]; congr 1; dsimp only; omega
  rw [hm, moveWeight, side_bridge, tsum_eq_single (.bridge a j)]
  · rw [ite_eq_left (by rfl)]; rfl
  · rintro (⟨a', j'⟩ | ⟨a', r⟩) hs
    · rw [ite_eq_right]
      intro h
      simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
      apply hs; rw [h.1]; congr 1; omega
    · split_ifs with h
      · simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
        have : r.length = 0 := by omega
        simp [stepTerm, markedWeight, this]
      · rfl

lemma step_face (hr : S03.E3_3) (b : SideLengths) (Φ : SideLengths → ℝ≥0∞) (a : Side) (k : ℕ) :
    (∑' s, if forgetStep s = (a, (k : ℤ) - 1) then stepTerm b Φ s else 0) =
      ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde (a, (k : ℤ) - 1)) *
        cont b Φ (moveStep (a, (k : ℤ) - 1)) := by
  have hm : moveStep (a, (k : ℤ) - 1) = .face a (List.replicate (k + 1) 0) := by
    rw [moveStep, ite_eq_right (by dsimp only; omega)]; congr 2; dsimp only; omega
  rw [hm, moveWeight, side_face_E hr, tsum_step]
  have h1 : (∑' p : Side × ℕ, if forgetStep (.bridge p.1 p.2) = (a, (k : ℤ) - 1)
      then stepTerm b Φ (.bridge p.1 p.2) else 0) = 0 := by
    rw [ENNReal.tsum_eq_zero]
    intro p
    rw [ite_eq_right]
    intro h
    simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
    omega
  rw [h1, zero_add, ENNReal.tsum_prod', tsum_eq_single a]
  swap
  · intro a' ha
    rw [ENNReal.tsum_eq_zero]
    intro r
    rw [ite_eq_right]
    intro h
    exact ha (congrArg Prod.fst h)
  set K := cont b Φ (.face a (List.replicate (k + 1) 0)) with hK
  have h2 : ∀ r : List ℕ, (if forgetStep (.face a r) = (a, (k : ℤ) - 1)
      then stepTerm b Φ (.face a r) else 0) = if r.length = k + 1 then
        1 / 8 * K * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1 + r.sum) * S03.f r.sum) else 0 := by
    intro r
    by_cases hl : r.length = k + 1
    · rw [ite_eq_left (by simp only [forgetStep, Step.side, Step.increment, hl]; push_cast; congr 1; ring),
        ite_eq_left hl, stepTerm, cont_face b Φ a (r' := List.replicate (k + 1) 0) (by simp [hl]), ← hK]
      have hf := f_pos hr r.sum
      rw [markedWeight, ite_eq_left (by omega), hl, cStar_inv_sq, mul_assoc,
        ENNReal.ofReal_mul (by norm_num), eighth_ofReal]
      ring
    · rw [ite_eq_right hl, ite_eq_right]
      intro h
      simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h
      omega
  rw [tsum_congr h2]
  change lenSum (k + 1) _ = _
  rw [lenSum_mul_left, runMass]; ring

lemma int_cases (d : ℤ) : (∃ j : ℕ, d = -(j : ℤ) - 2) ∨ ∃ k : ℕ, d = (k : ℤ) - 1 := by
  by_cases h : d ≤ -2
  · exact Or.inl ⟨(-d - 2).toNat, by omega⟩
  · exact Or.inr ⟨(d + 1).toNat, by omega⟩

/-- One step with the ring mark forgotten has exactly the side weight of (5.1). -/
lemma step_sum (hr : S03.E3_3) (b : SideLengths) (Φ : SideLengths → ℝ≥0∞) (a : RawMove) :
    (∑' s, if forgetStep s = a then stepTerm b Φ s else 0) =
      ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a) * cont b Φ (moveStep a) := by
  obtain ⟨a, d⟩ := a
  rcases int_cases d with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact step_bridge b Φ a j
  · exact step_face hr b Φ a k

/-- Likelihood of a word given as a list. -/
def listLikelihood (b : SideLengths) (w : List RawMove) : ℝ≥0∞ :=
  match runLengths b (w.map moveStep) with
  | none => 0
  | some e => ENNReal.ofReal (S03.f e.perimeter / S03.f b.perimeter)

lemma likelihood_cons (hr : S03.E3_3) (b : SideLengths) (a : RawMove) (w : List RawMove) :
    listLikelihood b (a :: w) = cont b (fun c => listLikelihood c w) (moveStep a) := by
  unfold listLikelihood cont
  simp only [List.map_cons, runLengths]
  cases h : lengthStep b (moveStep a) with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    cases runLengths c (w.map moveStep) with
    | none => simp
    | some e =>
      have h1 := f_pos hr c.perimeter
      have h2 := f_pos hr b.perimeter
      have h3 := f_pos hr e.perimeter
      simp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp

/-- Finite words: the marks sum out and the ratios telescope. -/
theorem word_sum (hr : S03.E3_3) (w : List RawMove) : ∀ b : SideLengths,
    (∑' u : List Step, if u.map forgetStep = w then peelWordMass b u else 0) =
      (w.map fun a => ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a)).prod *
        listLikelihood b w := by
  induction w with
  | nil =>
    intro b
    rw [tsum_eq_single []]
    · have := (f_pos hr b.perimeter).ne'
      simp [peelWordMass, listLikelihood, runLengths, this]
    · intro u hu; rw [ite_eq_right]; simpa using hu
  | cons a w ih =>
    intro b
    rw [tsum_list_cons _ (by simp)]
    have h1 : ∀ s : Step, (∑' u : List Step, if (s :: u).map forgetStep = a :: w then
        peelWordMass b (s :: u) else 0) = if forgetStep s = a then
          stepTerm b (fun c => (w.map fun a =>
            ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a)).prod *
              listLikelihood c w) s else 0 := by
      intro s
      by_cases hs : forgetStep s = a
      · rw [ite_eq_left hs, ← stepMass_eq hr]
        simp only [List.map_cons, hs, List.cons.injEq, true_and, peelWordMass]
        cases h : lengthStep b s with
        | none => simp
        | some c =>
          simp only
          rw [← ih c, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun u => by split_ifs <;> simp
      · rw [ite_eq_right hs, ENNReal.tsum_eq_zero]
        intro u
        rw [ite_eq_right]
        simp [hs]
    rw [tsum_congr h1, step_sum hr, likelihood_cons hr, List.map_cons, List.prod_cons, mul_assoc]
    congr 1
    unfold cont
    cases lengthStep b (moveStep a) with
    | none => simp
    | some c => simp only; ring

end CriticalFK.P161
