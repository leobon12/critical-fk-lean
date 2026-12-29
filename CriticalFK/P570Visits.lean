import CriticalFK.P570Occupation
import CriticalFK.P570Counting

/-! (9.10), p.168, on the actual maps. Counting: every point of the middle part of the path is in at least βN good
holes, and the path is at most K₀ w_c long in one hole, so the visited weights add up to at least βNA/(8K₀).
The middle part may pass through the finite marks 0 and 1, where nothing covers; that time is short. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)}
  {D : ST2.DGMetric} {η₀ : ℝ}

omit [StandardBorelSpace Ω] in
/-- The selected path is a Borel function of the sample, also in the constant fallback branch. -/
theorem geodesic_measurable (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric)
    (v : S18.Witness prototypeChart.1) (C η : ℝ) :
    Measurable[_, borel _] (ordinaryGeodesic x ξ D v C η) := by
  unfold ordinaryGeodesic
  split
  · rename_i h
    exact h.choose_spec.1
  · exact @measurable_const _ _ (borel _) _ _

/-- The compact in which the shells cover: K without small disks around the marks. -/
def coverSet (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ r : ℝ) : Set ℂ :=
  (Subtype.val '' (visitWitness x ξ D η₀).K) \ (Metric.ball 0 r ∪ Metric.ball 1 r)

omit [StandardBorelSpace Ω] in
theorem coverSet_free (hs : (visitWitness x ξ D η₀).Safe) {r : ℝ} (hr : 0 < r) :
    MarkFree (coverSet x ξ D η₀ r) :=
  ⟨(hs.2.2.2.2.1.image continuous_subtype_val).diff (Metric.isOpen_ball.union Metric.isOpen_ball),
    fun h => h.2 (.inl (Metric.mem_ball_self hr)), fun h => h.2 (.inr (Metric.mem_ball_self hr))⟩

omit [StandardBorelSpace Ω] in
/-- The weight of the visited good shells is at most the input weight. -/
theorem visited_weight_le (k : Known x ξ D η₀) (N : ℕ) : ∀ᵐ ω ∂ordinaryProposalLaw x,
    ω ∈ (visitFamily x ξ D η₀).event → ω ∈ (visitErrors x ξ D η₀).2 N →
    ∑ c ∈ ((modification x ξ D).2.codes N).filter (fun c => ω ∈ goodShell x (modification x ξ D).1
        (modification x ξ D).2 c ∧ ω ∈ visitedHole x ξ D η₀ c),
      ENNReal.ofReal (S18.weight ξ.val (actualShell c).label) ≤ (visitFamily x ξ D η₀).inputWeight N ω := by
  have h : ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ (c : S15.GridCode) (a : ℕ), ω ∈ visitHit x ξ D η₀ c a →
      ω ∈ measurableCore (ordinaryProposalLaw x) (visitHit x ξ D η₀ c a) :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun a => (P569.core_ae (k.hit_null c a)).mem_iff.mono fun _ h => h.2
  filter_upwards [h] with ω hω hE hG
  rw [inputWeight_sum _ N (entries_eq ..) (label_eq ..) (xi_eq ..)]
  refine sum_entries (Finset.filter_subset _ _) (fun c => (visitRecipe x ξ D η₀ c ω : ℕ))
    (fun c => Fin.is_lt _) _ _ fun c hc => ?_
  have hmem : ω ∈ (visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N
      (Encodable.encode ((c, (visitRecipe x ξ D η₀ c ω : ℕ)) : VisitEntry)) := by
    refine ⟨hE, ?_⟩
    rw [hit_eq, entryOf_encode]
    exact ⟨hω c _ ⟨(Finset.mem_filter.1 hc).2, rfl⟩, hG⟩
  rw [indicator_of_mem hmem, entryOf_encode]

end CriticalFK.P570
