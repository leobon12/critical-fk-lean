import CriticalFK.P2243Text
import CriticalFK.P191MarkedBundle

/-! At a rank with a disk nothing changes; elsewhere one coordinate may be shifted. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.K20
open I01 P2243

variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The tape of a disk: the seeds of the map inside of it. -/
theorem seeds_disk {i : ℕ} {D} (h : actualBlockDisk c b x P m i = some D) {J} (hJ : joinedDisk D.filling.2 = some J) :
    actualBlockSeeds c b x P m i = localizedDiskSeeds x.2.1 D J := shown_of_disk h hJ

/-- At a rank with a disk the text is the old one. -/
theorem seeds_plain {i : ℕ} {D} (h : actualBlockDisk c b x P m i = some D) : actualBlockSeeds c b x P m i = plainSeeds c b x P m i := by
  refine shown_disk (not_le.1 fun hn => ?_)
  unfold actualBlockDisk at h
  rw [ite_eq_left hn] at h
  cases h

/-- Each value is the old one or a shifted old one. -/
theorem seeds_value (i : ℕ) (k : SeedKey) : actualBlockSeeds c b x P m i k = plainSeeds c b x P m i k ∨
    ∃ r, actualBlockSeeds c b x P m i k = shift (panelHead x) r (plainSeeds c b x P m i k) := by
  change shownSeeds c b x P m i k = _ ∨ ∃ r, shownSeeds c b x P m i k = _
  cases h : headSlot c b with
  | none => exact .inl (by rw [shown_none h])
  | some n =>
    rw [shown_some h]
    split_ifs
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

/-- Equal atoms, heads and old tapes give equal tapes; the marks and the map may differ. -/
theorem seeds_congr {x' : PalmSample} {m' : MosaicMarks} (h1 : actualBlockAtom c b x' P m' = actualBlockAtom c b x P m)
    (h2 : panelHead x' = panelHead x) (h3 : plainSeeds c b x' P m' = plainSeeds c b x P m) :
    actualBlockSeeds c b x' P m' = actualBlockSeeds c b x P m := by
  funext i k
  unfold actualBlockSeeds
  rw [h1, h2, h3]

theorem shift_measurable (a r : ℕ) : Measurable (shift a r) := by unfold shift; fun_prop

theorem shift_pair {Z : Type*} [MeasurableSpace Z] {a r : Z → ℕ} {v : Z → ℝ} (ha : Measurable a) (hr : Measurable r) (hv : Measurable v) :
    Measurable fun z => shift (a z) (r z) (v z) := by
  have hc : Measurable fun n : ℕ => (n : ℝ) := measurable_of_countable _
  have h1 : Measurable fun z => ((min (a z) (r z) : ℕ) : ℝ) := hc.comp (ha.min hr)
  have h2 : Measurable fun z => ((r z : ℕ) : ℝ) := hc.comp hr
  unfold shift
  exact (h1.add hv).div (h2.add_const 1)

/-- The new tapes are measurable as soon as the old ones, the atom and the head are. -/
theorem seeds_measurable {Z : Type*} [MeasurableSpace Z] {X : Z → PalmSample} {M : Z → MosaicMarks} (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ)
    (h1 : Measurable fun z => plainSeeds c b (X z) P (M z)) (h2 : Measurable fun z => actualBlockAtom c b (X z) P (M z))
    (h3 : Measurable fun z => panelHead (X z)) : Measurable fun z => actualBlockSeeds c b (X z) P (M z) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
  have hp : Measurable fun z => plainSeeds c b (X z) P (M z) i k := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp h1)
  change Measurable fun z => shownSeeds c b (X z) P (M z) i k
  cases h : headSlot c b with
  | none => simpa only [shown_none h] using hp
  | some n =>
    simp only [shown_some h]
    have h4 : Measurable fun a : BlockAtom c b => firstRun a n := measurable_of_countable _
    have hr : Measurable fun z => (panelHead (X z), firstRun (actualBlockAtom c b (X z) P (M z)) n) := h3.prodMk (h4.comp h2)
    refine Measurable.ite ?_ ?_ hp
    · by_cases hk : k = showKey
      · simp only [hk, and_true]
        have h0 : Measurable fun a : BlockAtom c b => (blockDisks a).length := measurable_of_countable _
        exact measurableSet_eq_fun measurable_const (h0.comp h2)
      · simp only [hk, and_false]; exact .empty
    · exact shift_pair hr.fst hr.snd hp

/-- The head is read from the map and the root flag alone. -/
theorem head_measurable : Measurable panelHead := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  have h1 : Measurable fun M : ST1.F (ST4.size k) => panelHead ⟨k,((⟨M,ST1.cornerMarks _⟩,fun _ => 0),t)⟩ := measurable_of_countable _
  exact h1.comp (hc.comp measurable_fst)

end CriticalFK.K20
