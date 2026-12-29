import CriticalFK.S13StatementsSpatial

/-! P312: U7.4-envelope, pp.127-128. Two mutually cofinal observation arrays on
the same raw witnesses have the same two regularized profiles. Only the order of
`ℝ≥0∞` is used: a smaller family has a larger infimum, liminf and limsup are
monotone, and cofinal suprema agree. Monotonicity in the margin index is not needed. -/
noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace CriticalFK.P312

universe u
variable {W : ℕ → Type u} {a b : S12.ObservationArray W}

/-- Fewer admissible witnesses, larger infimum cost (also for empty families). -/
theorem value_le_value (hc : a.cost = b.cost) {n q k l : ℕ}
    (h : b.test n q l ⊆ a.test n q k) : a.value n q k ≤ b.value n q l := by
  refine le_iInf fun w => ?_
  rw [← hc]
  exact iInf_le (fun w : a.test n q k => a.cost n q w.val) ⟨w.val, h w.property⟩

theorem lowerProfile_le (hc : a.cost = b.cost)
    (h : ∀ q k, ∃ l, ∀ᶠ n in atTop, b.test n q l ⊆ a.test n q k) :
    a.lowerProfile ≤ b.lowerProfile := fun q => iSup_le fun k => by
  obtain ⟨l, hl⟩ := h q k
  exact (liminf_le_liminf (hl.mono fun n hn => value_le_value hc hn)).trans
    (le_iSup (fun l => liminf (fun n => b.value n q l) atTop) l)

theorem upperProfile_le (hc : a.cost = b.cost)
    (h : ∀ q k, ∃ l, ∀ᶠ n in atTop, b.test n q l ⊆ a.test n q k) :
    a.upperProfile ≤ b.upperProfile := fun q => iSup_le fun k => by
  obtain ⟨l, hl⟩ := h q k
  exact (limsup_le_limsup (hl.mono fun n hn => value_le_value hc hn)).trans
    (le_iSup (fun l => limsup (fun n => b.value n q l) atTop) l)

/-- The envelope lemma in every universe. -/
theorem sameProfiles (h : S12.CofinalArrays a b) : S12.SameProfiles a b :=
  ⟨le_antisymm (lowerProfile_le h.1 h.2.1) (lowerProfile_le h.1.symm h.2.2),
    le_antisymm (upperProfile_le h.1 h.2.1) (upperProfile_le h.1.symm h.2.2)⟩

/-- U7.4-envelope, pp.127-128, without any hypothesis. -/
theorem U7_4_envelope_of : CriticalFK.S13.U7_4_envelope :=
  fun _ _ _ h => sameProfiles h

end CriticalFK.P312
