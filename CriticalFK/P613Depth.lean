import CriticalFK.S49Statements2
import CriticalFK.P170Nest
import CriticalFK.P39Inside
import CriticalFK.P38DomainDiameter
import CriticalFK.P38NestedReadout

/-! P613: local finiteness gives finite depth in a bounded disk. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P613
open ST3 S49 InteractingSLE.WangWu

/-- Small spherical traces in a compact plane chart have small plane diameter. -/
theorem small_trace_diameter {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ L : Loop, L.trace ⊆ pt '' K →
      L.diameter ≤ δ → Metric.diam (P39.planeTrace L) < ε := by
  obtain ⟨δ, hδ, hm⟩ := P38.compact_chart_inverse_modulus hK (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun L hL hd => ?_⟩
  have hp : P39.planeTrace L ⊆ K := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hL hz
    exact OnePoint.coe_injective he ▸ hw
  have hh : Metric.diam (P39.planeTrace L) ≤ ε / 2 := by
    apply Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hε))
    intro x hx y hy
    apply le_of_lt (hm x (hp hx) y (hp hy) ?_)
    have hs := Metric.dist_le_diam_of_mem (P170.trace_isCompact L).isBounded hx hy
    exact (hs.trans hd).trans_lt (half_lt_self hδ)
  exact hh.trans_lt (half_lt_self hε)

/-- A bounded simple loop containing two plane points has a large plane trace. -/
theorem dist_le_planeTrace {L : Loop} (hL : L.IsSimple) (hp : pole ∉ L.trace)
    {x y : ℂ} (hx : pt x ∈ loopInterior L) (hy : pt y ∈ loopInterior L) :
    dist x y ≤ Metric.diam (P39.planeTrace L) := by
  have hJ := P39.planeTrace_jordan hL hp
  have he := P39.inside_eq_loopInterior hL hp
  have hx' : x ∈ jordanIn (P39.planeTrace L) := by
    rw [← he] at hx
    exact OnePoint.coe_injective.mem_set_image.mp hx
  have hy' : y ∈ jordanIn (P39.planeTrace L) := by
    rw [← he] at hy
    exact OnePoint.coe_injective.mem_set_image.mp hy
  simpa only [frontier_jordanIn hJ] using
    P38.dist_le_diam_frontier (isBounded_jordanIn hJ)
      (subset_closure hx') (subset_closure hy')

/-- Every loop around zero has finitely many enclosing occurrences when all traces
are simple and lie in one compact subset of the plane. -/
theorem finite_ancestors {Γ : LoopCollection} {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple)
    (hb : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' K)
    {L : Loop} (hL : S08.surroundsZero L) (hLp : pole ∉ L.trace) :
    {i : Occurrence Γ | S08.surroundsZero (occurrenceLoop i) ∧
      L.trace ⊆ loopInterior (occurrenceLoop i)}.Finite := by
  obtain ⟨z, hz⟩ := P170.trace_nonempty L
  have hz' : ∃ x : ℂ, pt x = z := by
    cases z using OnePoint.rec with
    | infty => exact (hLp hz).elim
    | coe x => exact ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := hz'
  have hx : x ≠ 0 := by
    rintro rfl
    exact hL (Or.inl hz)
  obtain ⟨δ, hδ, hm⟩ := small_trace_diameter hK (dist_pos.mpr hx.symm)
  apply (finite_large_occurrences Γ δ hδ).subset
  rintro i ⟨hi, hLi⟩
  change δ < (occurrenceLoop i).diameter
  apply lt_of_not_ge
  intro hd
  have hp : pole ∉ (occurrenceLoop i).trace := by
    intro hp
    exact OnePoint.infty_notMem_image_coe (hb i hp)
  exact (hm _ (hb i) hd).not_ge (dist_le_planeTrace (hs i) hp hi (hLi hz))

theorem depth_ne_top {Γ : LoopCollection} {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple)
    (hb : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' K)
    {L : Loop} (hL : S08.surroundsZero L) (hLp : pole ∉ L.trace) :
    depth Γ L ≠ ⊤ :=
  (finite_ancestors hK hs hb hL hLp).encard_lt_top.ne

theorem node_subset_root (W : Window) (c : ℝ) (h : Fld W) (s : List ℕ) :
    points (S43.nodeState W c h s).1 ⊆ points W := by
  induction s with
  | nil => exact subset_rfl
  | cons i s ih => exact (P38.cell_subset _ _ _).trans ih

theorem readout_trace_bound {W : Window} {c : ℝ} {h : Fld W}
    {Γ : LoopCollection} (hr : S43.IsNestedReadout W c h Γ)
    (hb : Bornology.IsBounded (points W)) :
    ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' closure (points W) := by
  obtain ⟨e, he⟩ := hr
  intro i
  have htrace := (he (e.symm i)).2
  rw [e.apply_symm_apply] at htrace
  rw [htrace]
  have hn := node_subset_root W c h (e.symm i).val
  rw [P38.frontier_onSphere_of_bounded (hb.subset hn)]
  exact image_mono (frontier_subset_closure.trans (closure_mono hn))

theorem readout_finite_depth {W : Window} {c : ℝ} {h : Fld W}
    {Γ : LoopCollection} (hr : S43.IsNestedReadout W c h Γ)
    (hb : Bornology.IsBounded (points W)) :
    ∀ i : Occurrence Γ, S08.surroundsZero (occurrenceLoop i) →
      depth Γ (occurrenceLoop i) ≠ ⊤ := by
  have ht := readout_trace_bound hr hb
  have hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple := by
    obtain ⟨e, he⟩ := hr
    intro i
    simpa only [e.apply_symm_apply] using (he (e.symm i)).1
  intro i hi
  exact depth_ne_top hb.isCompact_closure hs ht hi
    (fun hp => OnePoint.infty_notMem_image_coe (ht i hp))

#print axioms finite_ancestors
#print axioms readout_finite_depth

end CriticalFK.P613
