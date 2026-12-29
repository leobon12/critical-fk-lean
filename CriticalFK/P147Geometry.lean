import CriticalFK.P103Run
import CriticalFK.P147PrefixNoFinger

/-! Actual post components in the protected-collar argument. In particular,
trace exclusion below is derived from the component readout, and is not an
extra geometric assumption. -/

noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P147

theorem targetComponent_subset_complement (d : S05.MarkedD) (g : S05.Geometry)
    (s : ℝ≥0) : S05.targetComponent d g s ⊆ S05.complementAt d g s := by
  rcases P103.target_cases d g s with h | h
  · obtain ⟨x, _, hx⟩ := h.1
    rw [hx]
    exact connectedComponentIn_subset _ _
  · rw [h]
    exact empty_subset _

theorem targetComponent_isOpen {d : S05.MarkedD} {g : S05.Geometry}
    (hc : Continuous (S05.parentTrace d g)) (s : ℝ≥0) :
    IsOpen (S05.targetComponent d g s) := by
  rcases P103.target_cases d g s with h | h
  · obtain ⟨x, _, hx⟩ := h.1
    rw [hx]
    apply IsOpen.connectedComponentIn
    exact Metric.isOpen_ball.sdiff (isCompact_Icc.image hc).isClosed
  · rw [h]
    exact isOpen_empty

theorem targetComponent_disjoint_trace (d : S05.MarkedD) (g : S05.Geometry)
    (s : ℝ≥0) :
    Disjoint (S05.targetComponent d g s) (S05.parentTrace d g '' Icc 0 s) := by
  exact disjoint_left.2 fun _ hx hy => (targetComponent_subset_complement d g s hx).2 hy

/-- The retained post domain, expressed in the old disk's prime coordinates. -/
def retainedPost (a b : S05.Component S05.D) : Set ℂ :=
  IGBlueprint.D ∩ a.chart ⁻¹' (b.chart '' IGBlueprint.D)

theorem retainedPost_image {a b : S05.Component S05.D}
    (hsub : b.chart '' IGBlueprint.D ⊆ a.chart '' IGBlueprint.D) :
    a.chart '' retainedPost a b = b.chart '' IGBlueprint.D := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hsub hx
    exact ⟨y, ⟨hy, hx⟩, rfl⟩

theorem post_image_nested {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < S05.duration γ d g)
    {a b : S05.Component S05.D}
    (ha : S05.IsComponentChart
      (S05.targetComponent d g (S05.completeAt γ d g s)) a.chart)
    (hb : S05.IsComponentChart
      (S05.targetComponent d g (S05.completeAt γ d g t)) b.chart) :
    b.chart '' IGBlueprint.D ⊆ a.chart '' IGBlueprint.D := by
  rw [ha.2.image_eq, hb.2.image_eq]
  exact P103.target_antitone d g (P103.completeAt_mono γ d g hst ht)

theorem retainedPost_isOpen {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    (hc : Continuous (S05.parentTrace d g)) {t : ℝ≥0}
    {a b : S05.Component S05.D}
    (ha : DifferentiableOn ℂ a.chart IGBlueprint.D)
    (hb : S05.IsComponentChart
      (S05.targetComponent d g (S05.completeAt γ d g t)) b.chart) :
    IsOpen (retainedPost a b) := by
  unfold retainedPost
  rw [hb.2.image_eq]
  exact ha.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
    (targetComponent_isOpen hc _)

/-- All capacity-time trace points already visited are outside a true post
interior. Pulling back by the old chart does not require boundary injectivity. -/
theorem retainedPost_disjoint_trace {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {s t : ℝ≥0} {a b : S05.Component S05.D}
    (hb : S05.IsComponentChart
      (S05.targetComponent d g (S05.completeAt γ d g t)) b.chart) :
    Disjoint (IGBlueprint.D ∩ a.chart ⁻¹'
      ((S05.pinchRun γ d g).geometry.full ''
        Ioc ((S05.pinchRun γ d g).geometry.complete s)
          ((S05.pinchRun γ d g).geometry.complete t))) (retainedPost a b) := by
  apply disjoint_left.2
  intro x hx hv
  have htarget : a.chart x ∈ S05.targetComponent d g (S05.completeAt γ d g t) :=
    hb.2.image_eq ▸ hv.2
  apply (targetComponent_subset_complement d g _ htarget).2
  obtain ⟨u, hu, hux⟩ := hx.2
  exact ⟨u, ⟨zero_le, hu.2⟩, hux⟩

/-- Protected prefixes for an interval with only the post disk retained.
The two remaining smallness inputs are the new-frontier bound and the old
boundary cover. The chart regularity, retained-image condition, and exclusion
of the intermediate trace follow from the actual readout. -/
theorem actual_post_prefix_trace_bound {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    (hc : Continuous (S05.parentTrace d g)) {S : ℕ → ℝ≥0}
    (hstack : S05.StackRule (S05.pinchRun γ d g) S)
    {n : ℕ} {a b : S05.Component S05.D} {t : ℝ≥0}
    (ha : (S05.pinchRun γ d g).remaining (S n) = some a)
    (hb : (S05.pinchRun γ d g).remaining t = some b)
    (hA : S05.IsComponentChart
      (S05.targetComponent d g (S05.completeAt γ d g (S n))) a.chart)
    (hB : S05.IsComponentChart
      (S05.targetComponent d g (S05.completeAt γ d g t)) b.chart)
    (hgt η : Bool → ℝ)
    (hp : ∀ i, 0 < hgt i ∧
      S05.Protected (S05.pinchRun γ d g).lengths i (S n) t (hgt i) (η i))
    (p : ℂ) (r : ℝ)
    (hnew : ∀ q ∈ IGBlueprint.D, q ∈ frontier (retainedPost a b) →
      dist (a.chart q) p ≤ r)
    (hcover : ∀ q ∈ frontier IGBlueprint.D, r < dist (a.chart q) p →
      ∃ i v, v ∈ Icc 0 (hgt i) ∧ a.prime i v = q) :
    a.chart '' closure (IGBlueprint.D ∩ a.chart ⁻¹'
      ((S05.pinchRun γ d g).geometry.full ''
        Ioc ((S05.pinchRun γ d g).geometry.complete (S n))
          ((S05.pinchRun γ d g).geometry.complete t))) ⊆ Metric.closedBall p r := by
  have ht := (P103.remaining_spec hb).1
  have hsub := post_image_nested (hp false).2.1 ht hA hB
  have hclosed := (hstack.1.1 n a ha).1
  have hf : DiffContOnCl ℂ a.chart IGBlueprint.D := by
    refine ⟨hA.1, ?_⟩
    simpa only [IGBlueprint.D, closure_ball (0 : ℂ) one_ne_zero] using hclosed
  apply protected_prefix_trace_bound hstack ha ht hgt η hp hf hA.2.injOn
    (retainedPost_isOpen hc hA.1 hB) inter_subset_left p r hnew
  · intro c hcb
    have hcb' : c = b := Option.some.inj (hcb.symm.trans hb)
    rw [hcb', retainedPost_image hsub]
  · exact hcover
  · exact retainedPost_disjoint_trace hB

#print axioms targetComponent_subset_complement
#print axioms post_image_nested
#print axioms retainedPost_disjoint_trace
#print axioms actual_post_prefix_trace_bound

end CriticalFK.P147
