import CriticalFK.P1662Birth

/-! P1662: the word of a node given its split, `P967.Gap2`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14 P842 P957 P959 P480

/-- A query tree starts from a start caller, up to one flag. -/
theorem query_start {D : Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (j : ℕ) {M A a}
    (h : Hit M A (seeded J u) (P967.queryStart J u (j+1)) a) :
    Hit M A (seeded J u) (start J 0 (slot D.1 (diskEntryQuery j).1)
      {i | (diskEntryQuery j).Asks ((i : ℝ) / D.1)}) a := by
  have h1 : start J 0 (slot D.1 (diskEntryQuery j).1)
      {i | (diskEntryQuery j).Asks ((i : ℝ) / D.1)} =
      {P967.queryStart J u (j+1) with positive := false} := by
    simp only [start,P967.queryStart,diskQueryCaller,freshCaller,List.rotate_zero,slot,mem_ofPred_eq]
  rw [h1]
  cases a with
  | nil => exact h
  | cons i a => exact h

theorem fan_per (k : ℕ) : ∀ᵐ x ∂fanLaw k, x.1.1 = k := by
  change ∀ᵐ x ∂(crit k).prod seedsLaw, x.1.1 = k
  exact Measure.quasiMeasurePreserving_fst.ae (crit_per k)

/-- **The word of a node given its split.** -/
theorem Gap2_of : P967.Gap2 := by
  intro j a M
  obtain ⟨C,hC,hs,hb⟩ := both_bounds M a
  refine ⟨C,hC,fun n A t hA => ?_⟩
  refine (measure_mono (t := {x : FanInput | ∃ J, joinedDisk x.1.2 = some J ∧
    Hit M A (seeded J x.2) (P967.queryStart J x.2 j) a}) fun x hx => hit_of_record hx.1 hx.2).trans ?_
  cases j with
  | zero => exact hb n A t hA
  | succ j =>
    let Z : Set ℕ := {i | (diskEntryQuery j).Asks ((i : ℝ) / n)}
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine (measure_mono ?_).trans (zero_null (M := M) (A := A) (a := a) (t := C * t)
        (c := fun D J _ => start J 0 (slot D.1 (diskEntryQuery j).1)
          {i | (diskEntryQuery j).Asks ((i : ℝ) / D.1)})
        (fun D J u => start_valid u ((Nat.eq_zero_or_pos D.1).symm.imp (fun h => slot_lt h _) id)) fun _ _ _ => rfl)
      rintro x ⟨J,h1,h2⟩
      exact ⟨J,h1,query_start J x.2 j h2⟩
    · refine le_trans (measure_mono_ae ?_) (own_of_start hs hn (ρ := 0) (Z := Z) (slot_lt hn (diskEntryQuery j).1) hA)
      filter_upwards [fan_per n] with x hx
      rintro ⟨J,h1,h2⟩
      have h3 := query_start J x.2 j h2
      have h4 : ∀ m : ℕ, x.1.1 = m → ∃ J, joinedDisk x.1.2 = some J ∧ Hit M A (seeded J x.2)
          (start J 0 (slot m (diskEntryQuery j).1)
            {i | (diskEntryQuery j).Asks ((i : ℝ) / m)}) a := by
        rintro _ rfl; exact ⟨J,h1,h3⟩
      exact h4 n hx

end CriticalFK.P1662

#print axioms CriticalFK.P1662.Gap2_of
