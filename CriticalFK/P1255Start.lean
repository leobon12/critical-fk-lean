import CriticalFK.P508Plan

/-! The central start reads the seed only through one natural number. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1255
open I01

/-- The place of the start in the list of central flags. -/
def startNo {n : ℕ} (c : ST1.F (ST4.size n)) (u : Seeds) : ℕ :=
  if h : ∃ m, centralFlags c m ≠ [] then
    ⌊u (3,[],1) * (centralFlags c (Nat.find h)).length⌋₊
  else 0

/-- The flag at a given place of that list. -/
def startAt {n : ℕ} (c : ST1.F (ST4.size n)) (j : ℕ) : ST1.Flag (ST4.size n) :=
  if h : ∃ m, centralFlags c m ≠ [] then
    (centralFlags c (Nat.find h)).getD j (ST1.root _,false)
  else (ST1.root _,false)

theorem centralStart_eq {n : ℕ} (x : FiniteSample n) :
    centralStart x = startAt x.1.1 (startNo x.1.1 x.2) := by
  unfold centralStart startAt startNo
  split_ifs <;> rfl

theorem startNo_measurable {n : ℕ} (c : ST1.F (ST4.size n)) : Measurable (startNo c) := by
  unfold startNo
  split_ifs with h
  · exact Nat.measurable_floor.comp ((measurable_pi_apply _).mul_const _)
  · exact measurable_const

end CriticalFK.P1255
