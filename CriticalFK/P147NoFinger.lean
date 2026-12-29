import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Connected.LocallyConnected

/-! The deterministic maximum-principle part of the protected-collar argument
on pp. 55–56. A retained open region must contain every component outside the
small image ball if its new frontier is in that ball and it retains a collar of
the old boundary outside that ball. No capacity estimate is used. -/

noncomputable section
open Set Filter Topology

namespace CriticalFK.P147

private theorem component_frontier {F : Set ℂ} (hF : IsOpen F) (z : ℂ) :
    frontier (connectedComponentIn F z) ⊆ Fᶜ := by
  intro x hx hxF
  rw [hF.connectedComponentIn.frontier_eq] at hx
  obtain ⟨u, hux, huR⟩ := mem_closure_iff.1 hx.1 _ hF.connectedComponentIn
    (mem_connectedComponentIn hxF)
  have h1 := connectedComponentIn_eq hux
  have h2 := connectedComponentIn_eq huR
  exact hx.2 (by rw [h2, ← h1]; exact mem_connectedComponentIn hxF)

/-- An outside-ball component reaches the old domain boundary at a point
whose image is still outside the ball. In particular it cannot be an interior
finger whose entire frontier maps into the small ball. -/
theorem outside_component_access {U : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f U)
    (p : ℂ) (r : ℝ) {x : ℂ}
    (hx : x ∈ U ∩ f ⁻¹' (Metric.closedBall p r)ᶜ) :
    ∃ q ∈ closure (connectedComponentIn (U ∩ f ⁻¹' (Metric.closedBall p r)ᶜ) x),
      q ∈ frontier U ∧ r < dist (f q) p := by
  let F := U ∩ f ⁻¹' (Metric.closedBall p r)ᶜ
  let C := connectedComponentIn F x
  have hF : IsOpen F := hf.continuousOn.mono subset_closure |>.isOpen_inter_preimage
    hU Metric.isClosed_closedBall.isOpen_compl
  have hCU : C ⊆ U := (connectedComponentIn_subset F x).trans inter_subset_left
  have hxC : x ∈ C := mem_connectedComponentIn hx
  by_contra! hn
  have hb : ∀ q ∈ frontier C, ‖f q - p‖ ≤ r := by
    intro q hq
    have hqc : q ∈ closure C := frontier_subset_closure hq
    have hqU : q ∈ closure U := closure_mono hCU hqc
    by_cases hqi : q ∈ U
    · have hqF : q ∉ F := component_frontier hF x hq
      have hball : f q ∈ Metric.closedBall p r := by
        by_contra h
        exact hqF ⟨hqi, h⟩
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hball
    · have hfront : q ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hqU, hqi⟩
      simpa only [dist_eq_norm] using hn q hqc hfront
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
    (hUb.subset hCU) ((hf.mono hCU).sub_const p) hb (subset_closure hxC)
  exact hx.2 (show f x ∈ Metric.closedBall p r by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hle)

/-- Protected old collars and a small new frontier exclude fingers.

`V` is the retained region, including any open seam joining a terminal positive
cut to the post domain. The collar condition is a neighborhood statement in the
original domain; equality of boundary images alone does not replace it. -/
theorem protected_collar_no_finger {U V : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f U)
    (hV : IsOpen V) (p : ℂ) (r : ℝ)
    (hnew : ∀ q ∈ U, q ∈ frontier V → dist (f q) p ≤ r)
    (hcollar : ∀ q ∈ frontier U, r < dist (f q) p → V ∈ 𝓝[U] q) :
    U ∩ f ⁻¹' (Metric.closedBall p r)ᶜ ⊆ V := by
  intro x hx
  let F := U ∩ f ⁻¹' (Metric.closedBall p r)ᶜ
  let C := connectedComponentIn F x
  have hCF : C ⊆ F := connectedComponentIn_subset F x
  have hCU : C ⊆ U := hCF.trans inter_subset_left
  obtain ⟨q, hqC, hqU, hqr⟩ := outside_component_access hU hUb hf p r hx
  obtain ⟨N, hN, hNV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hcollar q hqU hqr)
  obtain ⟨O, hON, hOo, hqO⟩ := mem_nhds_iff.1 hN
  obtain ⟨y, hyO, hyC⟩ := mem_closure_iff.1 hqC O hOo hqO
  have hCV : (C ∩ V).Nonempty := ⟨y, hyC, hNV ⟨hON hyO, hCU hyC⟩⟩
  have hprop : closure V ∩ C ⊆ V := by
    intro y hy
    by_contra hyV
    have hyfront : y ∈ frontier V := by
      rw [hV.frontier_eq]
      exact ⟨hy.1, hyV⟩
    have hle := hnew y (hCU hy.2) hyfront
    exact (hCF hy.2).2 (show f y ∈ Metric.closedBall p r from hle)
  exact (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    hV hCV hprop) (mem_connectedComponentIn hx)

/-- An intermediate trace excluded from the retained interiors is in the
small ball. The separate boundary-access argument is responsible for trace
points on the old domain boundary. -/
theorem protected_collar_trace_bound {U V T : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f U)
    (hV : IsOpen V) (p : ℂ) (r : ℝ)
    (hnew : ∀ q ∈ U, q ∈ frontier V → dist (f q) p ≤ r)
    (hcollar : ∀ q ∈ frontier U, r < dist (f q) p → V ∈ 𝓝[U] q)
    (hTU : T ⊆ U) (hTV : Disjoint T V) : f '' T ⊆ Metric.closedBall p r := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra h
  have hxV := protected_collar_no_finger hU hUb hf hV p r hnew hcollar ⟨hTU hx, h⟩
  exact Set.disjoint_left.1 hTV hx hxV

/-- The complete-boundary version for a trace in the pre-state. The old
boundary contacts are excluded separately by prefix protection. Taking the
closure retains the two limiting tips. -/
theorem protected_collar_closed_trace_bound {U V T : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f U)
    (hV : IsOpen V) (p : ℂ) (r : ℝ)
    (hnew : ∀ q ∈ U, q ∈ frontier V → dist (f q) p ≤ r)
    (hcollar : ∀ q ∈ frontier U, r < dist (f q) p → V ∈ 𝓝[U] q)
    (hTU : T ⊆ U) (hTV : Disjoint T V)
    (hold : ∀ q ∈ frontier U, r < dist (f q) p → q ∉ closure T) :
    f '' closure T ⊆ Metric.closedBall p r := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra hball
  have hxr : r < dist (f x) p := lt_of_not_ge hball
  have hxU : x ∈ closure U := closure_mono hTU hx
  by_cases hxi : x ∈ U
  · have hxV := protected_collar_no_finger hU hUb hf hV p r hnew hcollar ⟨hxi, hball⟩
    obtain ⟨y, hyV, hyT⟩ := mem_closure_iff.1 hx V hV hxV
    exact Set.disjoint_left.1 hTV hyT hyV
  · apply hold x _ hxr hx
    rw [hU.frontier_eq]
    exact ⟨hxU, hxi⟩

/-- A genuine relative collar excludes the closure of an interior trace.
This also applies to accesses inherited by the terminal negative-cut disk. -/
theorem collar_excludes_trace_closure {U V T : Set ℂ} {q : ℂ}
    (hc : V ∈ 𝓝[U] q) (hTU : T ⊆ U) (hTV : Disjoint T V) :
    q ∉ closure T := by
  obtain ⟨N, hN, hNV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hc
  obtain ⟨O, hON, hOo, hqO⟩ := mem_nhds_iff.1 hN
  intro hq
  obtain ⟨x, hxO, hxT⟩ := mem_closure_iff.1 hq O hOo hqO
  exact Set.disjoint_left.1 hTV hxT (hNV ⟨hON hxO, hTU hxT⟩)

/-- With access-filter collars the old-boundary exclusion follows from
interior trace exclusion itself. No separate boundary-avoidance input is needed. -/
theorem protected_collar_closure_bound {U V T : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f U)
    (hV : IsOpen V) (p : ℂ) (r : ℝ)
    (hnew : ∀ q ∈ U, q ∈ frontier V → dist (f q) p ≤ r)
    (hcollar : ∀ q ∈ frontier U, r < dist (f q) p → V ∈ 𝓝[U] q)
    (hTU : T ⊆ U) (hTV : Disjoint T V) :
    f '' closure T ⊆ Metric.closedBall p r :=
  protected_collar_closed_trace_bound hU hUb hf hV p r hnew hcollar hTU hTV
    fun q hq hqr => collar_excludes_trace_closure (hcollar q hq hqr) hTU hTV

/-- The image-ball conclusion controls the distance between any two tips. -/
theorem oscillation_of_image_ball {T : Set ℂ} {f : ℂ → ℂ} {p : ℂ} {r : ℝ}
    (h : f '' T ⊆ Metric.closedBall p r) {s t : ℂ} (hs : s ∈ T) (ht : t ∈ T) :
    dist (f s) (f t) ≤ 2 * r := by
  have hs' : dist (f s) p ≤ r := h (mem_image_of_mem f hs)
  have ht' : dist (f t) p ≤ r := h (mem_image_of_mem f ht)
  calc
    dist (f s) (f t) ≤ dist (f s) p + dist p (f t) := dist_triangle _ _ _
    _ ≤ 2 * r := by rw [dist_comm p (f t)]; linarith

#print axioms outside_component_access
#print axioms protected_collar_no_finger
#print axioms protected_collar_trace_bound
#print axioms protected_collar_closed_trace_bound
#print axioms protected_collar_closure_bound
#print axioms oscillation_of_image_ball

end CriticalFK.P147
