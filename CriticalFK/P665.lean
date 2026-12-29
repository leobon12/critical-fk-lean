import CriticalFK.S12StatementsPrimary
import CriticalFK.P312

/-! P665: L7.4, p.111 (four readings of one sandwich between families). Only the
order of `ℝ≥0∞` is used: a smaller family has a larger infimum cost and a larger
extremal length, liminf and limsup are monotone, and cofinal suprema agree.
The passage half is P312's envelope lemma; the variational half is proved here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.P665

universe u v

/-- Fewer curves, larger extremal length (also for empty families, where it is
`⊤` or `0` according to whether an admissible density exists). -/
theorem extremalLength_anti {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) {Γ Δ : Set (S15.Curve X)} (h : Γ ⊆ Δ) :
    S15.extremalLength A Δ ≤ S15.extremalLength A Γ :=
  iSup₂_mono fun _ _ => ENNReal.div_le_div_right (pow_le_pow_left' (biInf_mono h) 2) _

section Variational
variable {X : ℕ → Type v} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
  [∀ n, BorelSpace (X n)] {a b : S12.VariationalArray X}

theorem value_le_value (hA : a.area = b.area) {n q k l : ℕ}
    (h : b.family n q l ⊆ a.family n q k) : a.value n q k ≤ b.value n q l := by
  unfold S12.VariationalArray.value
  rw [hA]
  exact extremalLength_anti _ h

theorem lowerProfile_le (hA : a.area = b.area)
    (h : ∀ q k, ∃ l, ∀ᶠ n in atTop, b.family n q l ⊆ a.family n q k) :
    a.lowerProfile ≤ b.lowerProfile := fun q => iSup_le fun k => by
  obtain ⟨l, hl⟩ := h q k
  exact (liminf_le_liminf (hl.mono fun n hn => value_le_value hA hn)).trans
    (le_iSup (fun l => liminf (fun n => b.value n q l) atTop) l)

theorem upperProfile_le (hA : a.area = b.area)
    (h : ∀ q k, ∃ l, ∀ᶠ n in atTop, b.family n q l ⊆ a.family n q k) :
    a.upperProfile ≤ b.upperProfile := fun q => iSup_le fun k => by
  obtain ⟨l, hl⟩ := h q k
  exact (limsup_le_limsup (hl.mono fun n hn => value_le_value hA hn)).trans
    (le_iSup (fun l => limsup (fun n => b.value n q l) atTop) l)

end Variational

/-- L7.4 lower-envelope step, p.111, without any hypothesis. -/
theorem L7_4_lower_of : CriticalFK.S12.L7_4_lower.{u} :=
  fun _ _ _ h => (P312.sameProfiles h).1

/-- L7.4 upper-envelope step, p.111, without any hypothesis. -/
theorem L7_4_upper_of : CriticalFK.S12.L7_4_upper.{u} :=
  fun _ _ _ h => (P312.sameProfiles h).2

/-- L7.4 passage part, p.111, without any hypothesis. -/
theorem L7_4_passage_of : CriticalFK.S12.L7_4_passage.{u} :=
  fun _ _ _ h => P312.sameProfiles h

/-- L7.4 variational part, p.111, without any hypothesis. -/
theorem L7_4_variational_of : CriticalFK.S12.L7_4_variational.{v} :=
  fun _ _ _ _ _ _ h =>
    ⟨le_antisymm (lowerProfile_le h.1 h.2.1) (lowerProfile_le h.1.symm h.2.2),
      le_antisymm (upperProfile_le h.1 h.2.1) (upperProfile_le h.1.symm h.2.2)⟩

end CriticalFK.P665
