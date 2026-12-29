import CriticalFK.P1854Births

/-! P1854: a caller at an address: the chart does not have its junk value, domain and number are determined; the charts which are picked from a tape. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open K13 (depth)
open S04 (boundaryLabel boundaryCircle)
open S48 (Rim)

variable {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ}

/-! ### Cells -/

/-- The base of S11 in which the caller n has the chart C. -/
def oneBase (S : Scene) (C : S11.QuantumChart) : S11.ComparisonBase := (K13.alone (S.slice fun _ => C)).1
/-- Callers do not see their charts. -/
theorem slot_bare (S : Scene) (C : S11.QuantumChart) (n : ℕ) : S11.slotCaller depth (oneBase S C) 0 n = K13.caller S.bare n := rfl
theorem met_bare (S : Scene) (C : ℕ → S11.QuantumChart) (n : ℕ) : K13.Met (S.slice C) n = K13.Met S.bare n := rfl
theorem Cell.bare (h : Cell S τ A n) : K13.Met S.bare n := (met_bare S _ n) ▸ h.met


theorem cell_valid (h : Cell S τ A n) : S11.ValidQuantumChart depth (oneBase S (chartAt S τ A)) 0 n := h.valid

/-- `toMap` did not take its junk value. -/
theorem cell_embed (h : Cell S τ A n) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : (chartAt S τ A).embed z = emb S τ A z := by
  have hi := embed_inj (cell_valid h)
  by_cases hc : Continuous fun z : S07.ClosedDisk => emb S τ A z
  · have h1 : (chartAt S τ A).chart = ⟨fun z : S07.ClosedDisk => emb S τ A z,hc⟩ := dite_eq_left hc
    unfold S11.QuantumChart.embed
    rw [h1]
    show emb S τ A (S11.closedRetraction z) = _
    rw [S11.closedRetraction_of_mem ⟨z,hz⟩]
  · exfalso
    have h1 : (chartAt S τ A).chart = ContinuousMap.const _ pole := dite_eq_right hc
    have h2 : ∀ w, (chartAt S τ A).embed w = pole := fun w => by unfold S11.QuantumChart.embed; rw [h1]; rfl
    have h3 := hi (Metric.mem_closedBall_self zero_le_one) (P1863.circle_closed P1853.one_mem) ((h2 0).trans (h2 1).symm)
    exact zero_ne_one h3

theorem cell_domain {S₁ : Scene} {τ₁ : Tapes} {A₁ : Adr} {n₁ : ℕ} (h : Cell S τ A n) (h' : Cell S₁ τ₁ A₁ n₁)
    (e : (chartAt S τ A).embed '' IGBlueprint.D = (chartAt S₁ τ₁ A₁).embed '' IGBlueprint.D) :
    (S11.slotCaller depth (oneBase S (chartAt S τ A)) 0 n).node.domain = (S11.slotCaller depth (oneBase S₁ (chartAt S₁ τ₁ A₁)) 0 n₁).node.domain := by
  have f := P231.fits_slot (cell_valid h)
  have f' := P231.fits_slot (cell_valid h')
  refine SetLike.coe_injective (Set.ext fun z => ?_)
  exact (f.mem_iff (z := z)).symm.trans ((by rw [show ((oneBase S (chartAt S τ A)).quantum 0 n).embed '' IGBlueprint.D =
    ((oneBase S₁ (chartAt S₁ τ₁ A₁)).quantum 0 n₁).embed '' IGBlueprint.D from e] : _ ↔ _).trans (f'.mem_iff (z := z)))

/-- Two callers at one address have the same domain. -/
theorem cell_same {m : ℕ} (h : Cell S τ A n) (h' : Cell S τ A m) : (K13.caller S.bare n).node.domain = (K13.caller S.bare m).node.domain := by
  have e := cell_domain h h' rfl
  rwa [slot_bare, slot_bare] at e

theorem named_unique {m : ℕ} (h : Named S τ A n) (h' : Named S τ A m) : n = m := by
  have e := cell_same h.toCell h'.toCell
  rcases lt_trichotomy n m with hl | hl | hl
  · exact absurd (congrArg points e) (h'.least n hl h.toCell.bare h.kind)
  · exact hl
  · exact absurd (congrArg points e.symm) (h.least m hl h'.toCell.bare h'.kind)

theorem number_named (h : BornAt S τ A) (g : Named S τ A n) : number S τ A = some n := by
  obtain ⟨m, hm, gm⟩ := number_some h g
  rw [hm, named_unique g gm]

/-! ### Charts from the tapes -/

theorem pick_spec (h : ∃ A, BornAt S τ A ∧ Cell S τ A n) : ∃ A, BornAt S τ A ∧ Cell S τ A n ∧ pick S τ n = chartAt S τ A := by
  have h1 : ∃ k : ℕ, ∃ A : Adr, Encodable.encode A = k ∧ BornAt S τ A ∧ Cell S τ A n := by
    obtain ⟨A, hA⟩ := h; exact ⟨_, A, rfl, hA⟩
  have h2 : firstCell S τ n = some (Nat.find_spec h1).choose := dite_eq_left h1
  have h3 := (Nat.find_spec h1).choose_spec
  refine ⟨_, h3.2.1, h3.2.2, ?_⟩
  unfold pick; rw [h2]

theorem pick_none (h : ¬∃ A, BornAt S τ A ∧ Cell S τ A n) : pick S τ n = ⟨(0,0,0),ContinuousMap.const _ pole⟩ := by
  have h1 : ¬∃ k : ℕ, ∃ A : Adr, Encodable.encode A = k ∧ BornAt S τ A ∧ Cell S τ A n := by
    rintro ⟨_, A, -, hA⟩; exact h ⟨A, hA⟩
  have h2 : firstCell S τ n = none := dite_eq_right h1
  unfold pick; rw [h2]

/-- The chart of a caller, in any base with the same scene. -/
theorem pick_valid (h : ∃ A, BornAt S τ A ∧ Cell S τ A n) (x : Numbers) (ρ : Sph) :
    S11.ValidQuantumChart depth (K13.alone (dataOf S τ x ρ).1).1 0 n := by
  obtain ⟨A, -, h1, h2⟩ := pick_spec h
  have v := cell_valid h1
  unfold oneBase at v
  rw [← h2] at v
  exact v

end CriticalFK.P1854
