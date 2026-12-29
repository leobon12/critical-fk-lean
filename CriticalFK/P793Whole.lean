import CriticalFK.P793Trace
import CriticalFK.P606Names
import CriticalFK.S43StatementsLocal

/-! P793: the loops of the whole-plane nested CLE4 have Lebesgue-null traces, by the exact local coupling. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P793
open ST3 S49

/-- Fat loops inside a fixed disk. -/
def fatIn (n : ℕ) : Set Loop := fat ∩ {L | Disjoint L.trace (S43.disk n)ᶜ}

theorem disk_isOpen (R : ℝ) : IsOpen (S43.disk R) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem measurableSet_fatIn (n : ℕ) : MeasurableSet (fatIn n) :=
  measurableSet_fat.inter
    (P170.isOpen_miss (disk_isOpen n).isClosed_compl.isCompact).measurableSet

theorem fat_nonconstant {Γ : LoopCollection} {n : ℕ} :
    S08.loopCounting Γ (fatIn n) ≠ 0 ↔
      ∃ a : NonconstantLoop, a.val ∈ fatIn n ∧ Γ.multiplicity a ≠ 0 := by
  rw [Ne, counting_eq_zero (measurableSet_fatIn n), not_forall]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val.1, not_not.1 hi, Nat.ne_zero_of_lt i.property⟩
  · rintro ⟨a, ha, hm⟩
    exact ⟨⟨(a, 0), Nat.pos_of_ne_zero hm⟩, not_not.2 ha⟩

/-- **No loop of the whole-plane nested CLE4 which avoids ∞ has a trace of positive volume.** -/
theorem whole_null (hW : S43.WholePlane) (hC : S43.WholePlaneLocalCoupling) :
    ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, pole ∉ (occurrenceLoop i).trace →
      volume (flat (occurrenceLoop i).trace) = 0 := by
  have hw := P606.wholeP_spec_of hW
  have key : ∀ n : ℕ, ∀ᵐ Γ ∂S49.whole, S08.loopCounting Γ (fatIn n) = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ae_of_all _ fun Γ => (counting_eq_zero (measurableSet_fatIn 0)).2 fun i hi => ?_
      obtain ⟨x, hx⟩ := P170.trace_nonempty (occurrenceLoop i)
      refine disjoint_left.1 hi.2 hx ?_
      simp [S43.disk]
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    obtain ⟨R₀, -, hR⟩ := hC wholeP hw n ε (by exact_mod_cast hn) hε
    obtain ⟨νR, hνR, -⟩ := hw
    obtain ⟨m, hm⟩ := exists_nat_ge R₀
    obtain ⟨P, h1, h2, hP⟩ := hR (m + 1) (by linarith) (νR m) (hνR m)
    have hd := disk_null (by positivity) (hνR m)
    rw [← h1] at hd
    have hd := ae_of_ae_map measurable_fst.aemeasurable hd
    have hE : MeasurableSet {Γ : LoopCollection | ¬ S08.loopCounting Γ (fatIn n) = 0} :=
      (((Measure.measurable_coe (measurableSet_fatIn n)).comp P13.counting_measurable)
        (measurableSet_singleton 0)).compl
    change (wholeP : Measure LoopCollection) _ ≤ _
    rw [← h2, Measure.map_apply measurable_snd hE]
    have hsub : Prod.snd ⁻¹' {Γ : LoopCollection | ¬ S08.loopCounting Γ (fatIn n) = 0} ⊆
        {p : LoopCollection × LoopCollection | ∃ a : NonconstantLoop,
          a.val.trace ⊆ S43.disk n ∧ p.1.multiplicity a ≠ p.2.multiplicity a} ∪
        {p | ¬ S08.loopCounting p.1 fat = 0} := by
      intro p hp
      obtain ⟨a, ha, hma⟩ := fat_nonconstant.1 hp
      by_cases h : p.1.multiplicity a = p.2.multiplicity a
      · refine Or.inr fun h0 => ?_
        exact fat_nonconstant.2 ⟨a, ha, h ▸ hma⟩ (measure_mono_null inter_subset_left h0)
      · exact Or.inl ⟨a, disjoint_compl_right_iff_subset.1 ha.2, h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ae_iff.1 hd, add_zero]
    simpa using hP
  filter_upwards [ae_all_iff.2 key] with Γ hΓ i hi
  by_contra hf
  have hK : IsCompact (flat (occurrenceLoop i).trace) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' ?_ ?_
    · exact P170.trace_isCompact _
    · intro x hx
      induction x using OnePoint.rec with
      | infty => exact (hi hx).elim
      | coe z => exact ⟨z, rfl⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine (counting_eq_zero (measurableSet_fatIn n)).1 (hΓ n) i ⟨hf, ?_⟩
  refine disjoint_compl_right_iff_subset.2 fun x hx => ?_
  induction x using OnePoint.rec with
  | infty => exact (hi hx).elim
  | coe z => exact ⟨z, Metric.ball_subset_ball hn (hr hx), rfl⟩

#print axioms whole_null
end CriticalFK.P793
