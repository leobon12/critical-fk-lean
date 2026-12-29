import CriticalFK.P457Tree
import Mathlib.Analysis.Normed.Group.Tannery

/-! Atomic cumulative outer lengths along a row of beads. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S42

def atomicPast (w e : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, if e k ≤ t then w k else 0

theorem atomicPast_continuous {w e : ℕ → ℝ} (hw : Summable w)
    (hpos : ∀ k, 0 ≤ w k) {t : ℝ} (ht : ∀ k, w k ≠ 0 → e k ≠ t) :
    ContinuousAt (atomicPast w e) t := by
  refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
    (.of_forall fun u k => ?_)
  · by_cases hk : w k = 0
    · simp only [hk, ite_self]
      exact tendsto_const_nhds
    rcases lt_or_gt_of_ne (ht k hk) with h | h
    · rw [if_pos h.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_nhds h] with u hu
      rw [if_pos hu.le]
    · rw [if_neg h.not_ge]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_nhds h] with u hu
      rw [if_neg hu.not_ge]
  · split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hpos k), hpos k]

def rowEnd (N : Nest) (σ : List ℕ) (k : ℕ) : ℝ :=
  N.start (k :: σ) + ((N (k :: σ)).map fun p => p.2.2).getD 0

def rowWeight (N : Nest) (σ : List ℕ) (k : ℕ) : ℝ :=
  (P457.wO (N.row σ) k).toReal

def rowPast (N : Nest) (σ : List ℕ) : ℝ → ℝ :=
  atomicPast (rowWeight N σ) (rowEnd N σ)

theorem rowWeight_some {N : Nest} (hF : Fills N) {σ : List ℕ} {k : ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N (k :: σ) = some p) : rowWeight N σ k = p.2.1 := by
  rw [rowWeight, P457.wO_some (r := N.row σ) hp,
    ENNReal.toReal_ofReal (hF.pos _ _ hp).1.le]

theorem rowWeight_none {N : Nest} {σ : List ℕ} {k : ℕ}
    (hp : N (k :: σ) = none) : rowWeight N σ k = 0 := by
  simp [rowWeight, P457.wO, Nest.row, hp]

theorem rowEnd_some {N : Nest} {σ : List ℕ} {k : ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N (k :: σ) = some p) :
    rowEnd N σ k = N.start (k :: σ) + p.2.2 := by
  simp [rowEnd, hp]

theorem rowWeight_summable {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) : Summable (rowWeight N σ) :=
  ENNReal.summable_toReal (hF.outer σ p hp).ne

theorem rowWeight_sum {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    ∑' k, rowWeight N σ k = (outer (N.row σ)).toReal :=
  (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hF.outer σ p hp).ne)).symm

theorem rowBefore_sum {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) (j : ℕ) :
    outerBefore (N.row σ) j =
      ∑' k, if lab (N.row σ) k < lab (N.row σ) j then rowWeight N σ k else 0 := by
  rw [P457.outerBefore_eq, P457.bef, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    split_ifs <;> rfl
  · intro k
    split_ifs
    · exact ENNReal.ne_top_of_tsum_ne_top (hF.outer σ p hp).ne k
    · exact ENNReal.zero_ne_top

theorem rowEnd_le_start_iff {N : Nest} (hF : Fills N) {σ : List ℕ} {j k : ℕ}
    {p q : ℝ × (ℝ × ℝ)} (hp : N (j :: σ) = some p) (hq : N (k :: σ) = some q) :
    rowEnd N σ k ≤ N.start (j :: σ) ↔ lab (N.row σ) k < lab (N.row σ) j := by
  obtain ⟨r, hr⟩ := P457.parent hF hp
  have hf := P457.trunk_ne_top hF hr
  have hpos := (hF.pos _ _ hq).2
  have ep : N.start (j :: σ) = N.start σ +
      (P457.bef (P457.wT (N.row σ)) (lab (N.row σ)) j).toReal := by
    rw [← P457.trunkBefore_eq]
    rfl
  have eq : N.start (k :: σ) = N.start σ +
      (P457.bef (P457.wT (N.row σ)) (lab (N.row σ)) k).toReal := by
    rw [← P457.trunkBefore_eq]
    rfl
  rw [rowEnd_some hq, ep, eq]
  constructor
  · intro h
    rcases lt_trichotomy (lab (N.row σ) k) (lab (N.row σ) j) with hk | hk | hk
    · exact hk
    · have hkj := hF.labels σ k j (by simp [hq]) (by simp [hp]) hk
      subst k
      linarith
    · have h1 := P457.bef_real_le_bef hf hk
      rw [P457.wT_some (r := N.row σ) hp,
        ENNReal.toReal_ofReal (hF.pos _ _ hp).2.le] at h1
      linarith [(hF.pos _ _ hp).2]
  · intro h
    have h1 := P457.bef_real_le_bef hf h
    rw [P457.wT_some (r := N.row σ) hq, ENNReal.toReal_ofReal hpos.le] at h1
    linarith

theorem rowEnd_le_end_iff {N : Nest} (hF : Fills N) {σ : List ℕ} {j k : ℕ}
    {p q : ℝ × (ℝ × ℝ)} (hp : N (j :: σ) = some p) (hq : N (k :: σ) = some q) :
    rowEnd N σ k ≤ rowEnd N σ j ↔
      lab (N.row σ) k < lab (N.row σ) j ∨ k = j := by
  constructor
  · intro h
    rcases lt_trichotomy (lab (N.row σ) k) (lab (N.row σ) j) with hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr (hF.labels σ k j (by simp [hq]) (by simp [hp]) hk)
    · have h1 := (rowEnd_le_start_iff hF hq hp).2 hk
      rw [rowEnd_some hq] at h
      linarith [(hF.pos _ _ hq).2]
  · rintro (h | rfl)
    · have h1 := (rowEnd_le_start_iff hF hp hq).2 h
      rw [rowEnd_some hp]
      linarith [(hF.pos _ _ hp).2]
    · exact le_rfl

theorem rowPast_start {N : Nest} (hF : Fills N) {σ : List ℕ} {j : ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N (j :: σ) = some p) :
    rowPast N σ (N.start (j :: σ)) = outerBefore (N.row σ) j := by
  obtain ⟨r, hr⟩ := P457.parent hF hp
  rw [rowPast, atomicPast, rowBefore_sum hF hr]
  apply tsum_congr
  intro k
  cases hq : N (k :: σ) with
  | none => simp [rowWeight_none hq]
  | some q => simp only [rowEnd_le_start_iff hF hp hq]

theorem rowPast_end {N : Nest} (hF : Fills N) {σ : List ℕ} {j : ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N (j :: σ) = some p) :
    rowPast N σ (rowEnd N σ j) = outerBefore (N.row σ) j + p.2.1 := by
  obtain ⟨r, hr⟩ := P457.parent hF hp
  have hsum := rowWeight_summable hF hr
  have hi : Summable (fun k => if lab (N.row σ) k < lab (N.row σ) j then rowWeight N σ k else 0) :=
    hsum.indicator {k | lab (N.row σ) k < lab (N.row σ) j}
  have hj : Summable (fun k => if k = j then rowWeight N σ k else 0) := by
    exact (hasSum_single j (fun k hk => by simp [hk])).summable
  rw [rowPast, atomicPast, rowBefore_sum hF hr, ← rowWeight_some hF hp,
    ← tsum_ite_eq j (rowWeight N σ), ← hi.tsum_add hj]
  apply tsum_congr
  intro k
  cases hq : N (k :: σ) with
  | none => simp [rowWeight_none hq]
  | some q =>
    simp only [rowEnd_le_end_iff hF hp hq]
    by_cases he : k = j
    · subst k
      simp
    · simp only [he, or_false, ite_false, add_zero]

theorem rowPast_continuous {N : Nest} (hF : Fills N) {σ : List ℕ}
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) {t : ℝ}
    (ht : ∀ k q, N (k :: σ) = some q →
      t ∉ Ioc (N.start (k :: σ)) (N.start (k :: σ) + q.2.2)) :
    ContinuousAt (rowPast N σ) t := by
  refine atomicPast_continuous (rowWeight_summable hF hp)
    (fun k => ENNReal.toReal_nonneg) fun k hk he => ?_
  cases hq : N (k :: σ) with
  | none => exact hk (rowWeight_none hq)
  | some q =>
    rw [rowEnd_some hq] at he
    exact ht k q hq ⟨by linarith [(hF.pos _ _ hq).2], he.ge⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.rowPast_continuous
