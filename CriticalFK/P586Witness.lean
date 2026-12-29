import CriticalFK.I01StatementsActual11

/-! Witnesses are selected before translating the grid. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace CriticalFK.P586
open I01

def WitnessTable {d : ℕ} (f : AddressFrame d) (o : S21.WitnessObservation d)
    (C c α : ℝ) (w : TagTable d f.scales.J)
    (q : Fin (f.scales.J + 1) → Fin d → ℤ) : Prop :=
  f.Proper w ∧
  (∀ i : Fin (f.scales.J+1), i.val ∈ f.probes → i.val ∉ f.failed w →
    (∀ a, S21.WitnessHolds o f.scales f.L C c α a i
      (S21.assignedNat f.stride f.omission i) (w i a) (q i a)) ∧
    S21.JointAuxiliarySeparation o f.scales f.L c i (w i)) ∧
  (∀ e, 0 ≤ (f.trueLeaves w o.base q).time e ∧
    ((f.trueLeaves w o.base q).time e : ℝ) ≤ f.scales.T ∧
    (f.trueLeaves w o.base q).depth e ≤ f.scales.J)

theorem witness_table {d : ℕ} (f : AddressFrame d) (o : S21.WitnessObservation d)
    (C c α : ℝ)
    (hbase : ∀ a, 0 ≤ o.base a ∧ (o.base a : ℝ) ≤ f.scales.T)
    (hfail : (S21.failedProbes o f.scales f.aPlus f.bMinus f.stride f.omission
      f.phase C c α : ℝ) ≤ f.failures) :
    ∃ w q, WitnessTable f o C c α w q := by
  let good (i : Fin (f.scales.J+1)) := i.val ∈ f.probes ∧
    S21.ProbeSuccess o f.scales f.stride f.omission C c α i
  have hex (i : Fin (f.scales.J+1)) : ∃ tags : Fin d → S21.WitnessTag d,
      ∃ q : Fin d → ℤ,
      (good i → (∀ a, S21.WitnessHolds o f.scales f.L C c α a i
        (S21.assignedNat f.stride f.omission i) (tags a) (q a)) ∧
        S21.JointAuxiliarySeparation o f.scales f.L c i tags) ∧
      (¬ good i → tags = fun _ => .failed) := by
    by_cases hi : good i
    · obtain ⟨tags,q,hq⟩ := hi.2
      exact ⟨tags,q,fun _ => hq,fun h => (h hi).elim⟩
    · exact ⟨fun _ => .failed, fun _ => 0, fun h => (hi h).elim, fun _ => rfl⟩
  choose w q hw using hex
  have hnotfailed i (hi : good i) a : w i a ≠ .failed := by
    intro he
    have hh := (hw i).1 hi |>.1 a
    simpa [he, S21.WitnessHolds] using hh
  have hfailed : f.failed w ⊆ (f.probes.filter fun i =>
      ¬ S21.ProbeSuccess o f.scales f.stride f.omission C c α i) := by
    intro i hi
    obtain ⟨hp,hi',a,ha⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hp,fun hs => ?_⟩
    exact hnotfailed ⟨i,hi'⟩ ⟨hp,hs⟩ a ha
  have hproper : f.Proper w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i a hi
      rw [(hw i).2 (fun h => hi h.1)]
    · intro i a ha a'
      have hi : ¬ good i := fun h => hnotfailed i h a ha
      rw [(hw i).2 hi]
    · intro i a b he
      by_cases hi : good i
      · have hh := (hw i).1 hi |>.1 a
        simp [he, S21.WitnessHolds] at hh
      · simpa [(hw i).2 hi] using he
    · have hc : ((f.failed w).card : ℝ) ≤ S21.failedProbes o f.scales
          f.aPlus f.bMinus f.stride f.omission f.phase C c α := by
        exact_mod_cast Finset.card_le_card hfailed
      exact hc.trans hfail
  refine ⟨w,q,hproper,?_,?_⟩
  · intro i hi hn
    by_cases hg : good i
    · exact (hw i).1 hg
    · have hw' := (hw i).2 hg
      by_cases hd : Nonempty (Fin d)
      · obtain ⟨a⟩ := hd
        exact (hn (Finset.mem_filter.mpr ⟨hi,i.isLt,a,congrFun hw' a⟩)).elim
      · haveI : IsEmpty (Fin d) := not_nonempty_iff.mp hd
        exact ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩
  · intro e
    refine Fin.addCases (fun a => ?_) (fun e => ?_) e
    · simpa [AddressFrame.trueLeaves, TagTable.depth, TagTable.layout,
        S21.AddressLayout.depth] using And.intro (hbase a) (le_refl f.scales.J)
    · have hm : TagTable.link w e ∈ TagTable.linkSet w :=
        ((TagTable.linkSet w).equivFin.symm e).property
      obtain ⟨u,v,huv⟩ := (Finset.mem_filter.mp hm).2
      have hg : good (TagTable.link w e).1 := by
        by_contra hn
        rw [(hw _).2 hn] at huv
        contradiction
      have hh := (hw _).1 hg |>.1 (TagTable.link w e).2
      rw [huv] at hh
      simpa [AddressFrame.trueLeaves, TagTable.depth, TagTable.layout,
        S21.AddressLayout.depth] using
        And.intro hh.1 (And.intro hh.2.1 (Nat.le_of_lt_succ (TagTable.link w e).1.isLt))

end CriticalFK.P586
