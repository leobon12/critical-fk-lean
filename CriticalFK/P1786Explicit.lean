import CriticalFK.P1786Rules

/-! P1786: explicit rules f and g which satisfy the naturality conditions. So the conditions are not empty,
and these are the formulas which the finite construction (`frameAt`, `callerNode`, `detachedCaller`) suggests. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1786
open I01 P559 P1294

/-- Position of the first label strictly inside; 0 if there is none. -/
def first (l : Labels) : ℝ := if h : ∃ j r, FirstLabel l j r then h.choose_spec.choose else 0

theorem first_eq {l : Labels} {j : ℕ} {r : ℝ} (h : FirstLabel l j r) : first l = r := by
  have hh : ∃ j r, FirstLabel l j r := ⟨j, r, h⟩
  have h1 : FirstLabel l hh.choose hh.choose_spec.choose := hh.choose_spec.choose_spec
  have h2 := h1.unique h
  rw [first, dite_eq_left hh]
  exact Sum.inr.inj (h1.1.symm.trans ((congrArg l h2).trans h.1))

theorem first_relabel {s : ℕ → Option ℕ} (hs : Increasing s) {l : Labels} (hc : Covers s l) :
    first (relabel s l) = first l := by
  by_cases h : ∃ j r, FirstLabel l j r
  · obtain ⟨j, r, h⟩ := h
    obtain ⟨k, hk⟩ := hc j r h.1 h.2.1 h.2.2.1
    rw [first_eq h, first_eq ((firstLabel_relabel hs hc).2 ⟨j, hk, h⟩)]
  · have h' : ¬ ∃ j r, FirstLabel (relabel s l) j r := by
      rintro ⟨k, r, hk⟩
      obtain ⟨j, -, hj⟩ := (firstLabel_relabel hs hc).1 hk
      exact h ⟨j, r, hj⟩
    rw [first, first, dite_eq_right h, dite_eq_right h']

/-- The two side lengths of a disk of perimeter P seen from slot 0 with target at position x. -/
def sides (P x : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![P * x, P * (1 - x)]

theorem sides_scale (r P x : ℝ) : sides (r⁻¹ * P) x = r⁻¹ • sides P x := by
  ext i; fin_cases i <;> simp [sides, mul_assoc]

/-- Perimeter from the payload (readout 3), target from the mode. -/
def startRule (i : ℕ) : StartRule := fun x => sides ((x.1.1 i).2.2.1 3) (first x.2.2.2.1)

theorem startRule_natural (i : ℕ) : StartNatural (startRule i) where
  scale r _ u e := by
    unfold startRule
    rw [← sides_scale]
    congr 1
    simp [convertPayload, convertReadout, div_eq_inv_mul]
  number u e he := by
    have hm : (normalMode e).2.2.1 = relabel (transmitted e.2.2.1) e.2.2.1 := by
      unfold normalMode; rw [ite_eq_right (by simp [he])]
    unfold startRule
    rw [hm, first_relabel (transmitted_increasing _) (transmitted_covers _)]

/-- Position inside the child of a label at position x of a parent with target at t. The heights are counted from the
target: P(t-x) on the first side, P(x-t) on the second. The jump at time q swallows the heights between the value
and the left limit which were never reached before. A label which is not swallowed gets position 1. -/
def childPlace (w : S12.SidePath) (t : ℝ) (q : ℝ≥0) (x : ℝ) : ℝ :=
  let P := w 0 0 + w 0 1
  let a := Function.leftLim (fun t => w t) q
  let b := w q
  if 0 < x ∧ x < t ∧ b 0 < P * (t - x) ∧ P * (t - x) < a 0 ∧ (∀ s < q, P * (t - x) ≤ w s 0) then
    (a 0 - P * (t - x)) / (a 0 - b 0)
  else if t < x ∧ x < 1 ∧ b 1 < P * (x - t) ∧ P * (x - t) < a 1 ∧ (∀ s < q, P * (x - t) ≤ w s 1) then
    (P * (x - t) - b 1) / (a 1 - b 1)
  else 1

def childLabels (w : S12.SidePath) (l : Labels) (q : ℝ≥0) : Labels := fun j => (l j).map id (childPlace w (first l) q)

/-- The order of the positions; it has the coding of `callerNode`. -/
def orderOf (l : Labels) : Order := fun j => match l j.unpair.1, l j.unpair.2 with
  | .inr x, .inr y => .inr (if x ≤ y then 0 else 1)
  | _, _ => .inl ()

/-- Afresh if no label is swallowed, otherwise the disk cut off with the swallowed labels. -/
def childRule : ChildRule := fun x =>
  if ∃ j r, FirstLabel (childLabels x.1 x.2.1 x.2.2.2) j r then
    some (sides (jumpSize x.1 x.2.2.2) (first (childLabels x.1 x.2.1 x.2.2.2)),
      (false, false, childLabels x.1 x.2.1 x.2.2.2, orderOf (childLabels x.1 x.2.1 x.2.2.2)))
  else none

theorem childPlace_scale {r : ℝ} (hr : 0 < r) (w : S12.SidePath) (t : ℝ) (q : ℝ≥0) (x : ℝ) :
    childPlace (convertPath r w) t q x = childPlace w t (Real.toNNReal r * q) x := by
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have pt (s : ℝ≥0) (i : Fin 2) : convertPath r w s i = r⁻¹ * w (Real.toNNReal r * s) i := by
    rw [P597.convertPath_apply r hr]; rfl
  have lim (i : Fin 2) : Function.leftLim (fun t => convertPath r w t) q i =
      r⁻¹ * Function.leftLim (fun t => w t) (Real.toNNReal r * q) i := by rw [leftLim_convert hr]; rfl
  have run (h : ℝ) (i : Fin 2) : (∀ s < q, r⁻¹ * h ≤ r⁻¹ * w (Real.toNNReal r * s) i) ↔
      ∀ s < Real.toNNReal r * q, h ≤ w s i := by
    constructor
    · intro k s hs
      have := k ((Real.toNNReal r)⁻¹ * s) (by
        rw [← mul_lt_mul_iff_right₀ hρ, mul_inv_cancel_left₀ hρ.ne']; exact hs)
      rwa [mul_inv_cancel_left₀ hρ.ne', mul_le_mul_iff_right₀ hi] at this
    · intro k s hs
      exact mul_le_mul_of_nonneg_left (k _ (mul_lt_mul_of_pos_left hs hρ)) hi.le
  unfold childPlace
  dsimp only
  simp only [pt, lim, mul_zero, ← mul_add, mul_assoc, mul_lt_mul_iff_right₀ hi, run, ← mul_sub,
    mul_div_mul_left _ _ hi.ne']

theorem childLabels_scale {r : ℝ} (hr : 0 < r) (w : S12.SidePath) (l : Labels) (q : ℝ≥0) :
    childLabels (convertPath r w) l q = childLabels w l (Real.toNNReal r * q) := by
  unfold childLabels
  simp only [funext (childPlace_scale hr w (first l) q)]

theorem childLabels_relabel {s : ℕ → Option ℕ} (hs : Increasing s) {l : Labels} (hc : Covers s l) (w : S12.SidePath)
    (q : ℝ≥0) : childLabels w (relabel s l) q = relabel s (childLabels w l q) := by
  funext k
  unfold childLabels
  rw [first_relabel hs hc]
  unfold relabel
  cases s k <;> rfl

theorem orderOf_relabel (s : ℕ → Option ℕ) (l : Labels) : orderOf (relabel s l) = relabelPairs s (orderOf l) := by
  funext k
  unfold orderOf relabel relabelPairs
  cases h1 : s k.unpair.1 <;> cases h2 : s k.unpair.2
  · rfl
  · rfl
  · dsimp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
    split <;> simp_all
  · simp [Nat.unpair_pair]

theorem childLabels_inside {w : S12.SidePath} {l : Labels} {q : ℝ≥0} {j : ℕ} {ρ : ℝ}
    (h : childLabels w l q j = .inr ρ) (h0 : first l = 0 ∨ 0 < first l ∧ first l < 1) (h2 : ρ < 1) :
    ∃ ρ', l j = .inr ρ' ∧ 0 < ρ' ∧ ρ' < 1 := by
  unfold childLabels at h
  cases hl : l j with
  | inl u => simp [hl] at h
  | inr x =>
    rw [hl, Sum.map_inr] at h
    have h := Sum.inr.inj h
    refine ⟨x, rfl, ?_⟩
    unfold childPlace at h
    dsimp only at h
    split_ifs at h with a1 a2
    · refine ⟨a1.1, ?_⟩
      rcases h0 with h0 | h0
      · have := a1.1.trans a1.2.1; rw [h0] at this; exact absurd this (lt_irrefl _)
      · exact a1.2.1.trans h0.2
    · refine ⟨?_, a2.2.1⟩
      rcases h0 with h0 | h0
      · rw [← h0]; exact a2.1
      · exact h0.1.trans a2.1
    · exact absurd h2 (by rw [← h]; exact lt_irrefl _)

theorem first_range (l : Labels) : first l = 0 ∨ 0 < first l ∧ first l < 1 := by
  by_cases h : ∃ j r, FirstLabel l j r
  · obtain ⟨j, r, h⟩ := h
    rw [first_eq h]; exact .inr ⟨h.2.1, h.2.2.1⟩
  · exact .inl (dite_eq_right h)

theorem childRule_natural : ChildNatural childRule where
  scale r hr w l o q := by
    unfold childRule
    dsimp only
    rw [childLabels_scale hr, jumpSize_convert hr, sides_scale]
    split_ifs <;> rfl
  number s hs w l o q hc := by
    have hc' : Covers s (childLabels w l q) := by
      intro j ρ h _ h2
      obtain ⟨ρ', a1, a2, a3⟩ := childLabels_inside h (first_range l) h2
      exact hc j ρ' a1 a2 a3
    have he : (∃ j r, FirstLabel (relabel s (childLabels w l q)) j r) ↔
        ∃ j r, FirstLabel (childLabels w l q) j r := by
      constructor
      · rintro ⟨k, r, h⟩
        obtain ⟨j, -, hj⟩ := (firstLabel_relabel hs hc').1 h
        exact ⟨j, r, hj⟩
      · rintro ⟨j, r, h⟩
        obtain ⟨k, hk⟩ := hc' j r h.1 h.2.1 h.2.2.1
        exact ⟨k, r, (firstLabel_relabel hs hc').2 ⟨j, hk, h⟩⟩
    unfold childRule
    dsimp only
    rw [childLabels_relabel hs hc, first_relabel hs hc', orderOf_relabel]
    simp only [he]
    split_ifs <;> rfl
  inside w l o q x m h j ρ hj _ h2 := by
    unfold childRule at h
    dsimp only at h
    split_ifs at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact childLabels_inside hj (first_range l) h2

#print axioms startRule_natural
#print axioms childRule_natural
end CriticalFK.P1786
