import CriticalFK.P979PlanDefs
import CriticalFK.P979Raw
import CriticalFK.P114Thresholds

/-! The least offspring index matching a time and a side, as a Borel function of the
branch record, and the selected disk. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1037
open S07 P931 P979

abbrev Mark := ℝ≥0 × S07.Side

/-- The offspring number `n` occurs at the time and on the side of `j`. -/
def Hit (b : CriticalBranch) (j : Mark) (n : ℕ) : Prop :=
  ∃ ch, b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = toBool j.2

def code (o : Option (S05.PinchDisk S05.D)) : ℕ × (ℝ≥0 × Bool) :=
  o.elim (0, (0, false)) fun ch => (1, (ch.time, ch.side))

theorem disk_meas : Measurable fun ch : S05.PinchDisk S05.D => ch.disk :=
  (comap_measurable (fun c : S05.PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
    c.perimeter, c.root, c.chart, c.prime, c.boundary))).fst

theorem code_meas : Measurable code := by
  have h : Measurable (fun c : S05.PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
    c.perimeter, c.root, c.chart, c.prime, c.boundary)) := comap_measurable _
  exact MoT.S06P1.measurable_elim _
    (measurable_const.prodMk (h.snd.fst.prodMk h.snd.snd.fst))

theorem hit_iff (b : CriticalBranch) (j : Mark) (n : ℕ) :
    Hit b j n ↔ code (b.exploration.offspring n) = (1, (j.1, toBool j.2)) := by
  unfold Hit code
  cases b.exploration.offspring n <;> simp

theorem exploration_meas : Measurable fun b : CriticalBranch => b.exploration :=
  (comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).snd

theorem offspring_meas (n : ℕ) :
    Measurable fun b : CriticalBranch => b.exploration.offspring n :=
  (P114.measurable_offspring n).comp exploration_meas

variable {X : Type} [MeasurableSpace X] {b : X → CriticalBranch} {j : X → Mark}

theorem hit_meas (hb : Measurable b) (hj : Measurable j) (n : ℕ) :
    MeasurableSet {x | Hit (b x) (j x) n} := by
  simp only [hit_iff]
  exact measurableSet_eq_fun (code_meas.comp ((offspring_meas n).comp hb))
    (measurable_const.prodMk (hj.fst.prodMk ((measurable_of_countable toBool).comp hj.snd)))

theorem exists_meas (hb : Measurable b) (hj : Measurable j) :
    MeasurableSet {x | ∃ n, Hit (b x) (j x) n} := by
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun n => hit_meas hb hj n

theorem total (b : CriticalBranch) (j : Mark) : ∃ n, Hit b j n ∨ ¬ ∃ m, Hit b j m := by
  by_cases h : ∃ n, Hit b j n
  · exact h.imp fun n hn => Or.inl hn
  · exact ⟨0, Or.inr h⟩

/-- The least matching index; zero if there is none. -/
def idx (b : CriticalBranch) (j : Mark) : ℕ := Nat.find (total b j)

theorem idx_meas (hb : Measurable b) (hj : Measurable j) :
    Measurable fun x => idx (b x) (j x) :=
  measurable_find (fun x => total (b x) (j x)) fun n =>
    (hit_meas hb hj n).union (exists_meas hb hj).compl

theorem idx_hit {b : CriticalBranch} {j : Mark} (h : ∃ n, Hit b j n) : Hit b j (idx b j) :=
  (Nat.find_spec (total b j)).resolve_right (not_not_intro h)

theorem component_idx {b : CriticalBranch} {j : Mark} (h : ∃ n, Hit b j n) :
    jumpComponent b j.1 j.2 = b.exploration.offspring (idx b j) := by
  have h' : ∃ n c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = toBool j.2 := h
  rw [jumpComponent, dite_eq_left h']
  congr 1
  apply Nat.find_congr'
  intro n
  exact ⟨Or.inl, fun k => k.resolve_right (not_not_intro h)⟩

theorem component_none {b : CriticalBranch} {j : Mark} (h : ¬ ∃ n, Hit b j n) :
    jumpComponent b j.1 j.2 = none := dite_eq_right h

theorem disk_selected_meas (hb : Measurable b) (hj : Measurable j) {d : X → S05.D}
    (hd : Measurable d) :
    Measurable fun x => (jumpComponent (b x) (j x).1 (j x).2).elim (d x) (·.disk) := by
  have ho : Measurable fun x => (b x).exploration.offspring (idx (b x) (j x)) := by
    have h : Measurable (Function.uncurry fun (n : ℕ) x => (b x).exploration.offspring n) :=
      measurable_from_prod_countable_right fun n => (offspring_meas n).comp hb
    exact h.comp ((idx_meas hb hj).prodMk measurable_id)
  have hm : Measurable fun x =>
      ((b x).exploration.offspring (idx (b x) (j x))).elim ((0, 0, 0), 0) (·.disk) :=
    (MoT.S06P1.measurable_elim _ disk_meas).comp ho
  have he : (fun x => (jumpComponent (b x) (j x).1 (j x).2).elim (d x) (·.disk)) =
      fun x => if ∃ n, Hit (b x) (j x) n then
        ((b x).exploration.offspring (idx (b x) (j x))).elim ((0, 0, 0), 0) (·.disk)
        else d x := by
    funext x
    by_cases h : ∃ n, Hit (b x) (j x) n
    · rw [ite_eq_left h, component_idx h]
      obtain ⟨ch, hc, -⟩ := idx_hit h
      rw [hc]
      rfl
    · rw [ite_eq_right h, component_none h]
      rfl
  rw [he]
  exact Measurable.ite (exists_meas hb hj) hm hd

/-! ### The tuple of indices -/
variable {ι : Type} [Fintype ι]

def defaultTuple (ι : Type) [Fintype ι] : RawTuple ι := ⟨fun i => (Fintype.equivFin ι i).val,
  Fin.val_injective.comp (Fintype.equivFin ι).injective⟩

/-- All selected indices, replaced by a fixed injective tuple on exceptional records. -/
def tuple (b : CriticalBranch) (j : ι → Mark) : RawTuple ι :=
  ⟨if Function.Injective (fun i => idx b (j i)) then fun i => idx b (j i)
    else (defaultTuple ι).1, by
    split_ifs with h
    · exact h
    · exact (defaultTuple ι).2⟩

theorem tuple_meas (hb : Measurable b) {j : X → ι → Mark} (hj : Measurable j) :
    Measurable fun x => tuple (b x) (j x) := by
  have hm : Measurable fun x i => idx (b x) (j x i) :=
    measurable_pi_iff.2 fun i => idx_meas hb ((measurable_pi_apply i).comp hj)
  apply Measurable.subtype_mk
  exact Measurable.ite (hm (Set.to_countable {f : ι → ℕ | Function.Injective f}).measurableSet)
    hm measurable_const

theorem tuple_eq {b : CriticalBranch} {j : ι → Mark} (hj : Function.Injective j)
    (h : ∀ i, ∃ n, Hit b (j i) n) (i : ι) : (tuple b j).1 i = idx b (j i) := by
  have hi : Function.Injective fun i => idx b (j i) := by
    intro i k he
    obtain ⟨ch, hc, ht, hs⟩ := idx_hit (h i)
    obtain ⟨dh, hd, ht', hs'⟩ := idx_hit (h k)
    change idx b (j i) = idx b (j k) at he
    rw [he] at hc
    obtain rfl : ch = dh := Option.some.inj (hc.symm.trans hd)
    exact hj (Prod.ext (ht.symm.trans ht') (P230.toBool_inj (hs.symm.trans hs')))
  change (if Function.Injective (fun i => idx b (j i)) then fun i => idx b (j i)
    else (defaultTuple ι).1) i = _
  rw [ite_eq_left hi]

end CriticalFK.P1037
