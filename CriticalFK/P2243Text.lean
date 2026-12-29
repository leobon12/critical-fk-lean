import CriticalFK.I01DefsBlockSamples

/-! P2243, Way B: the new text of the private tapes. The coordinate (0,[],0) of the first rank without a disk shows the head of the central ring, if the block holds
the slice which begins at the marked link: a uniform value v becomes (a + v)/(r + 1), where a is the number of inner bases before the first outer one and r the first run. Given the rest a is
uniform on 0, …, r, so the new value is again uniform. All other coordinates stay. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01

/-- THE NEW TEXT of `I01.actualBlockSeeds`. -/
def shownSeeds (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : BlockSeeds := fun i k =>
  let A := actualBlockAtom c b x P m
  match headSlot c b with
  | none => plainSeeds c b x P m i k
  | some n => if i = (blockDisks A).length ∧ k = showKey then shift (panelHead x) (firstRun A n) (plainSeeds c b x P m i k)
    else plainSeeds c b x P m i k

/-- The new text stands in `I01`. -/
def Installed : Prop := ∀ (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks),
  actualBlockSeeds c b x P m = shownSeeds c b x P m

theorem installed : Installed := fun _ _ _ _ _ => rfl

section
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem shown_none (h : headSlot c b = none) : shownSeeds c b x P m = plainSeeds c b x P m := by
  funext i k; simp only [shownSeeds, h]

theorem shown_some {n : ℕ} (h : headSlot c b = some n) (i : ℕ) (k : SeedKey) : shownSeeds c b x P m i k =
    if i = (blockDisks (actualBlockAtom c b x P m)).length ∧ k = showKey then
      shift (panelHead x) (firstRun (actualBlockAtom c b x P m) n) (plainSeeds c b x P m i k) else plainSeeds c b x P m i k := by
  simp only [shownSeeds, h]

/-- At a rank with a disk nothing changes. -/
theorem shown_disk {i : ℕ} (hi : i < (blockDisks (actualBlockAtom c b x P m)).length) : shownSeeds c b x P m i = plainSeeds c b x P m i := by
  cases h : headSlot c b with
  | none => rw [shown_none h]
  | some n => funext k; rw [shown_some h, if_neg fun hc => hi.ne hc.1]

/-- The lemma for the files which only read the tape of a disk. -/
theorem shown_of_disk {i : ℕ} {D} (h : actualBlockDisk c b x P m i = some D) {J} (hJ : joinedDisk D.filling.2 = some J) :
    shownSeeds c b x P m i = localizedDiskSeeds x.2.1 D J := by
  have hi : i < (blockDisks (actualBlockAtom c b x P m)).length := by
    by_contra hn
    unfold actualBlockDisk at h
    rw [if_pos (not_lt.1 hn)] at h
    cases h
  rw [shown_disk hi]
  simp only [plainSeeds, h, hJ]

theorem shift_mem (a r : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : shift a r v ∈ Icc (0:ℝ) 1 := by
  have h1 : (0:ℝ) < (r:ℝ) + 1 := by positivity
  have h2 : ((min a r : ℕ) : ℝ) ≤ r := by exact_mod_cast min_le_right a r
  refine ⟨div_nonneg (add_nonneg (by positivity) hv.1) h1.le, (div_le_one h1).2 (by linarith [hv.2])⟩

/-- The shifted value shows a. -/
theorem shift_read {a r : ℕ} (h : a ≤ r) {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : ⌊shift a r v * ((r:ℝ) + 1)⌋₊ = a := by
  have h1 : (r:ℝ) + 1 ≠ 0 := by positivity
  rw [shift, div_mul_cancel₀ _ h1, min_eq_left h, Nat.floor_eq_iff (add_nonneg (by positivity) hv.1)]
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

end
end CriticalFK.P2243
