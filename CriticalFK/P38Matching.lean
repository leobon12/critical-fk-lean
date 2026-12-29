import CriticalFK.ST3Loops
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Deterministic exhaustion in the topology of page 4. All copies of an
equal loop are retained. These results need local finiteness as input; they
do not assert it for a union of CLE generations. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Classical

namespace CriticalFK.P38
open ST3

def subcollection (Γ : LoopCollection) (m : NonconstantLoop → ℕ)
    (hm : ∀ a, m a ≤ Γ.multiplicity a) : LoopCollection where
  multiplicity := m
  locallyFinite ε hε := (Γ.locallyFinite ε hε).subset (by
    intro a ha
    exact ⟨ha.1, fun hz => ha.2 (Nat.eq_zero_of_le_zero (hz ▸ hm a))⟩)

/-- Match every occurrence in the smaller collection to the same copy. -/
def inclusionMatching (Δ Γ : LoopCollection)
    (h : ∀ a, Δ.multiplicity a ≤ Γ.multiplicity a) : PartialMatching Δ Γ where
  source := univ
  target := {j | j.val.2 < Δ.multiplicity j.val.1}
  equiv :=
    { toFun := fun i => ⟨⟨i.val.val, lt_of_lt_of_le i.val.property (h _)⟩, i.val.property⟩
      invFun := fun j => ⟨⟨j.val.val, j.property⟩, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem inclusionMatching_hasTolerance (Δ Γ : LoopCollection)
    (h : ∀ a, Δ.multiplicity a ≤ Γ.multiplicity a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hlarge : ∀ a, ε < a.val.diameter →
      Δ.multiplicity a = Γ.multiplicity a) :
    (inclusionMatching Δ Γ h).HasTolerance ε := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change dLoop (occurrenceLoop i.val) (occurrenceLoop i.val) ≤ ε
    simpa only [dLoop_properties.1] using hε
  · intro i hi
    exact (hi (mem_univ i)).elim
  · intro j hj
    by_contra hn
    have he := hlarge j.val.1 (lt_of_not_ge hn)
    apply hj
    change j.val.2 < Δ.multiplicity j.val.1
    rw [he]
    exact j.property

theorem epsilonMatching_of_large_agreement (Δ Γ : LoopCollection)
    (h : ∀ a, Δ.multiplicity a ≤ Γ.multiplicity a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hlarge : ∀ a, ε < a.val.diameter →
      Δ.multiplicity a = Γ.multiplicity a) : EpsilonMatching ε Δ Γ :=
  ⟨inclusionMatching Δ Γ h, inclusionMatching_hasTolerance Δ Γ h hε hlarge⟩

/-- Finite stabilization at each nonconstant loop implies matching convergence
for subcollections of one locally finite collection. -/
theorem tendsto_of_multiplicity_stabilizes (Δ : ℕ → LoopCollection)
    (Γ : LoopCollection)
    (hsub : ∀ n a, (Δ n).multiplicity a ≤ Γ.multiplicity a)
    (hstab : ∀ a, ∀ᶠ n in atTop, (Δ n).multiplicity a = Γ.multiplicity a) :
    Tendsto Δ atTop (𝓝 Γ) := by
  apply (collection_tendsto_iff Δ Γ).2
  intro ε hε
  have he := (Γ.locallyFinite ε hε).eventually_all.mpr (fun a _ => hstab a)
  filter_upwards [he] with n hn
  apply epsilonMatching_of_large_agreement (Δ n) Γ (hsub n) hε.le
  intro a ha
  by_cases hzero : Γ.multiplicity a = 0
  · exact (Nat.eq_zero_of_le_zero (hzero ▸ hsub n a)).trans hzero.symm
  · exact hn a ⟨ha, hzero⟩

def depthTruncation (Γ : LoopCollection) (depth : NonconstantLoop → ℕ)
    (n : ℕ) : LoopCollection :=
  subcollection Γ (fun a => if depth a < n then Γ.multiplicity a else 0)
    (by intro a; split_ifs <;> omega)

theorem depthTruncation_tendsto (Γ : LoopCollection) (depth : NonconstantLoop → ℕ) :
    Tendsto (depthTruncation Γ depth) atTop (𝓝 Γ) := by
  apply tendsto_of_multiplicity_stabilizes
  · intro n a
    change (if depth a < n then Γ.multiplicity a else 0) ≤ Γ.multiplicity a
    split_ifs <;> omega
  · intro a
    filter_upwards [eventually_gt_atTop (depth a)] with n hn
    exact if_pos hn

/-- This permits arbitrary occurrence enumerations, including repetitions of
the same loop with different copy numbers. -/
theorem injective_occurrence_diameter_tendsto (Γ : LoopCollection)
    (e : ℕ → Occurrence Γ) (he : Function.Injective e) :
    Tendsto (fun n => (occurrenceLoop (e n)).diameter) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hf := (finite_large_occurrences Γ (ε / 2) (by positivity)).preimage he.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨N + 1, ?_⟩
  intro n hn
  have hsmall : (occurrenceLoop (e n)).diameter ≤ ε / 2 := by
    by_contra h
    have hnN := hN (show n ∈ e ⁻¹' {i | ε / 2 < (occurrenceLoop i).diameter} from
      lt_of_not_ge h)
    omega
  rw [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (show 0 ≤ (occurrenceLoop (e n)).diameter from
    (e n).val.1.property.le)]
  linarith

#print axioms tendsto_of_multiplicity_stabilizes
#print axioms depthTruncation_tendsto
#print axioms injective_occurrence_diameter_tendsto

end CriticalFK.P38
