import CriticalFK.P147Access

/-! The no-finger lemma applied to the precise protected-prefix clause of
L4.8. The remaining geometric obligations are explicit: the small new frontier,
the old-boundary prefix cover, and exclusion of the trace from retained interiors.
No Jordan-boundary assumption is made. -/

noncomputable section
open Set Filter Topology
open scoped NNReal

namespace CriticalFK.P147

/-- No intermediate trace finger when the outside-ball old boundary is covered
by protected prefixes. A terminal negative jump additionally uses the aperture
collars in `negative_aperture_collar`. -/
theorem protected_prefix_trace_bound {e : S05.E} {S : ℕ → ℝ≥0}
    (hstack : S05.StackRule e S) {n : ℕ} {a : S05.Component S05.D}
    (ha : e.remaining (S n) = some a) {u : ℝ≥0} (hu : S05.Survives e u)
    (hgt η : Bool → ℝ)
    (hp : ∀ i, 0 < hgt i ∧ S05.Protected e.lengths i (S n) u (hgt i) (η i))
    (hf : DiffContOnCl ℂ a.chart IGBlueprint.D) (hinj : InjOn a.chart IGBlueprint.D)
    {V : Set ℂ} (hV : IsOpen V) (hVD : V ⊆ IGBlueprint.D) (p : ℂ) (r : ℝ)
    (hnew : ∀ q ∈ IGBlueprint.D, q ∈ frontier V → dist (a.chart q) p ≤ r)
    (hret : ∀ b, e.remaining u = some b → b.chart '' IGBlueprint.D ⊆ a.chart '' V)
    (hcover : ∀ q ∈ frontier IGBlueprint.D, r < dist (a.chart q) p →
      ∃ i v, v ∈ Icc 0 (hgt i) ∧ a.prime i v = q)
    (htrace : Disjoint (IGBlueprint.D ∩ a.chart ⁻¹'
      (e.geometry.full '' Ioc (e.geometry.complete (S n)) (e.geometry.complete u))) V) :
    a.chart '' closure (IGBlueprint.D ∩ a.chart ⁻¹'
      (e.geometry.full '' Ioc (e.geometry.complete (S n)) (e.geometry.complete u))) ⊆
        Metric.closedBall p r := by
  have hprefix := hstack.2.1
  have hnu : S n ≤ u := (hp false).2.1
  refine protected_collar_closed_trace_bound Metric.isOpen_ball Metric.isBounded_ball hf hV
    p r hnew ?_ inter_subset_left htrace ?_
  · intro q hq hqr
    obtain ⟨i, v, hv, rfl⟩ := hcover q hq hqr
    obtain ⟨b, hb, hab, _, _⟩ :=
      hprefix n i u (hgt i) (η i) hu (hp i).1 (hp i).2 a ha u ⟨hnu, le_rfl⟩
    exact access_retains_domain_collar hinj hVD (hab v hv).2.symm (hret b hb)
  · intro q hq hqr
    obtain ⟨i, v, hv, rfl⟩ := hcover q hq hqr
    exact prefix_excludes_trace_closure hprefix hu (hp i).1 (hp i).2 ha ⟨hnu, le_rfl⟩ hv

#print axioms protected_prefix_trace_bound

end CriticalFK.P147
