import CriticalFK.P38PlaneExhaustion

/-! A separating tree cell bounds the effect of deleting every loop outside a
fixed disk. The estimate is in the spherical matching metric. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem sphere_outside_disk_small {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ x : Sphere, x ∉ S43.disk r → dist x OnePoint.infty < ε := by
  have ht : Tendsto (fun z : ℂ => (OnePoint.some z : Sphere))
      (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have he := ht.eventually (Metric.ball_mem_nhds OnePoint.infty hε)
  rw [← comap_norm_atTop, eventually_comap] at he
  obtain ⟨R, hR⟩ := eventually_atTop.1 he
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  induction x using OnePoint.rec with
  | infty => simpa only [dist_self] using hε
  | coe z =>
    have hz : max R 1 ≤ ‖z‖ := by
      by_contra hn
      apply hx
      exact ⟨z, by simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hn, rfl⟩
    exact hR _ ((le_max_left _ _).trans hz) z rfl

theorem loop_diameter_le_of_outside {r ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ x : Sphere, x ∉ S43.disk r → dist x OnePoint.infty < ε / 2)
    {a : Loop} (ha : Disjoint a.trace (S43.disk r)) : a.diameter ≤ ε := by
  apply Metric.diam_le_of_forall_dist_le hε
  intro x hx y hy
  have hx' := hr x (fun hi => disjoint_left.1 ha hx hi)
  have hy' := hr y (fun hi => disjoint_left.1 ha hy hi)
  have hd := dist_triangle_right x y OnePoint.infty
  linarith

theorem annularCell_localCollection_dist_le {U : Window} {c : ℝ} {k : Fld U}
    (hc : ChildClosureInside U c k)
    (hs : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
      Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
        (frontier (onSphere (nodeState U c k (j :: s)).1)))
    {Γ : LoopCollection} (hΓ : S43.IsNestedReadout U c k Γ)
    {r N M ε : ℝ} (hε : 0 ≤ ε) (hNM : N ≤ M)
    (hr : ∀ x : Sphere, x ∉ S43.disk r → dist x OnePoint.infty < ε / 2)
    (ha : AnnularCell U c k 0 r N) :
    dist Γ (localCollection (S43.disk M) Γ) ≤ ε := by
  obtain ⟨t, _, ht, hi, ho⟩ := ha
  let T := nestingDomainTree U c k hc hs
  obtain ⟨⟨e, he⟩, _⟩ := s43_readout_iff.1 hΓ
  rw [dist_comm]
  apply P12.epsilon_dist_le ε hε
  apply epsilonMatching_of_large_agreement _ Γ (localCollection_sub _ _) hε
  intro a hlarge
  by_cases hz : Γ.multiplicity a = 0
  · exact (Nat.eq_zero_of_le_zero (hz ▸ localCollection_sub _ Γ a)).trans hz.symm
  · have htrace : a.val.trace ⊆ S43.disk M := by
      by_contra hn
      let i : Occurrence Γ := ⟨(a, 0), Nat.pos_of_ne_zero hz⟩
      let s := e.symm i
      have htr : a.val.trace = frontier (T.domain s.val) := by
        have hh := he s
        rw [show e s = i from e.apply_symm_apply i] at hh
        exact hh
      have hdis : Disjoint a.val.trace (S43.disk r) := by
        apply disjoint_left.2
        intro x hx hxr
        have hxt : x ∈ T.domain t :=
          (image_mono (Metric.ball_subset_closedBall.trans hi)) hxr
        obtain ⟨v, hv, hev⟩ := T.frontier_hits_domain s.val t s.property.2 ht
          ⟨x, htr ▸ hx, hxt⟩
        apply hn
        rw [htr, hev]
        exact (frontier_subset_closure.trans (T.closure_proper_suffix hv t
          (hev ▸ s.property.2))).trans ((image_mono ho).trans (disk_mono hNM))
      exact (not_le_of_gt hlarge) (loop_diameter_le_of_outside hε hr hdis)
    exact if_pos htrace

theorem annularCell_reader_distance_error_le (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {r N M ε : ℝ}
    (hε : 0 ≤ ε) (hNM : N ≤ M)
    (hr : ∀ x : Sphere, x ∉ S43.disk r → dist x OnePoint.infty < ε / 2) :
    (gffLaw U (fun _ => 0)) {k | ε < dist (nestingCollectionReader U 0 k)
      (localCollection (S43.disk M) (nestingCollectionReader U 0 k))} ≤
        (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} := by
  apply measure_mono_ae
  filter_upwards [ae_childClosureInside h.1 hU 0,
    s43_ae_sibling_boundaries h hU 0,
    s43_ae_nestingCollectionReader h hU 0] with k hc hs hΓ hd ha
  exact (not_le_of_gt hd) (annularCell_localCollection_dist_le hc
    (fun s i j hi hj hij => (hs s hi.1).2 i j hi hj hij) hΓ.1 hε hNM hr ha)

theorem uniform_disk_truncation (h : S43.U6_1a) (hsep : UniformAnnularSeparation)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N > (0 : ℝ), ∃ R₀ > N, ∀ M ≥ N,
      ∀ U : Window, ∀ hU : S43.BoundedDisk U, roundWindow R₀ ≤ U →
        levyProkhorovDist (s43DiskLaw h U hU : Measure LoopCollection)
          ((s43DiskLaw h U hU).map (localCollection (S43.disk M)) : Measure _) ≤ ε := by
  obtain ⟨r, hr, hfar⟩ := sphere_outside_disk_small (ε := ε / 2) (by positivity)
  obtain ⟨N, hN, R₀, hR₀, hb⟩ := hsep r ε hr hε
  refine ⟨N, hr.trans hN, R₀, hR₀, ?_⟩
  intro M hNM U hU hRU
  have : IsProbabilityMeasure (gffLaw U (fun _ => 0)) :=
    P202.isProbability_gff (LQGMetric.zbAdmissible_of_isBounded hU.2) 0
  have hm := measurable_nestingCollectionReader_at h.1 hU.2 0
  have hl := measurable_localCollection (U := S43.disk M)
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
  have hd := levyProkhorov_map_le_of_error (gffLaw U (fun _ => 0))
    hm (hl.comp hm) hε.le
    ((annularCell_reader_distance_error_le h hU hε.le hNM hfar).trans (hb U hU hRU))
  rw [← Measure.map_map hl hm] at hd
  exact hd

#print axioms annularCell_localCollection_dist_le
#print axioms uniform_disk_truncation

end CriticalFK.P38
