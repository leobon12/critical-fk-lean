import CriticalFK.P706Coupling
import CriticalFK.P39Inside
import CriticalFK.P38CollectionAction
import CriticalFK.P170Chain

/-! P870: the points which no bounded side covers. Closedness, joint measurability, affine maps. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical ENNReal

namespace CriticalFK.P870
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- The interior side of every loop is open, also when the loop meets the pole. -/
theorem isOpen_loopInterior (a : Loop) : IsOpen (loopInterior a) := by
  have ho : IsOpen a.traceᶜ := (P170.trace_isClosed a).isOpen_compl
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxt : x ∈ a.traceᶜ := fun h => hx (Or.inl h)
  filter_upwards [ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxt)] with y hy
  rintro (h | h)
  · exact connectedComponentIn_subset _ _ hy h
  · apply hx
    right
    have h1 := connectedComponentIn_eq hy
    have h2 := connectedComponentIn_eq h
    rw [h2, ← h1]
    exact mem_connectedComponentIn hxt

/-- The component of a point of the interior side stays away from the pole. -/
theorem pole_notMem_closure {a : Loop} (hp : (OnePoint.infty : ST3.Sphere) ∉ a.trace)
    {x : ST3.Sphere} (hx : x ∈ loopInterior a) :
    OnePoint.infty ∉ closure (connectedComponentIn a.traceᶜ x) := by
  intro h
  have ho : IsOpen a.traceᶜ := (P170.trace_isClosed a).isOpen_compl
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h _ ho.connectedComponentIn
    (mem_connectedComponentIn (F := a.traceᶜ) hp)
  apply hx
  right
  rw [connectedComponentIn_eq hy1, ← connectedComponentIn_eq hy2]
  exact mem_connectedComponentIn fun h => hx (Or.inl h)

theorem loopInterior_nonempty {a : Loop} (ha : a.IsSimple)
    (hp : (OnePoint.infty : ST3.Sphere) ∉ a.trace) :
    ∃ z : ℂ, OnePoint.some z ∈ loopInterior a := by
  have hJ := P39.planeTrace_jordan ha hp
  have hne : (InteractingSLE.WangWu.jordanIn (P39.planeTrace a)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 := InteractingSLE.WangWu.closure_jordanIn hJ
    rw [h, closure_empty, empty_union] at h1
    obtain ⟨x, hx⟩ := P170.trace_nonempty a
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : x = OnePoint.infty => hp (h ▸ hx))
    exact (h1 ▸ (show z ∈ P39.planeTrace a from hx) : z ∈ (∅ : Set ℂ))
  obtain ⟨z, hz⟩ := hne
  exact ⟨z, P39.inside_eq_loopInterior ha hp ▸ mem_image_of_mem _ hz⟩

theorem loopInterior_map {f : ST3.Sphere ≃ₜ ST3.Sphere} (hf : f OnePoint.infty = OnePoint.infty)
    (a : Loop) (x : ST3.Sphere) : f x ∈ loopInterior (a.map f) ↔ x ∈ loopInterior a := by
  have hc : f '' connectedComponentIn a.traceᶜ OnePoint.infty =
      connectedComponentIn (f '' a.trace)ᶜ OnePoint.infty := by
    by_cases h : (OnePoint.infty : ST3.Sphere) ∈ a.traceᶜ
    · rw [f.image_connectedComponentIn h, hf, image_compl_eq f.bijective]
    · have h' : (OnePoint.infty : ST3.Sphere) ∉ (f '' a.trace)ᶜ := fun h2 =>
        h2 ⟨_, not_not.1 h, hf⟩
      rw [connectedComponentIn_eq_empty h, connectedComponentIn_eq_empty h', image_empty]
  unfold ST3.loopInterior
  rw [P38.loop_map_trace, ← hc, ← image_union, ← image_compl_eq f.bijective,
    f.injective.mem_set_image]

/-- No bounded side contains `z`. -/
def Out (Γ : LoopCollection) (z : ℂ) : Prop :=
  ∀ i : Occurrence Γ, (OnePoint.some z : ST3.Sphere) ∉ loopInterior (occurrenceLoop i)

theorem isClosed_out (Γ : LoopCollection) : IsClosed {z | Out Γ z} := by
  simp only [Out, ofPred_forall]
  exact isClosed_iInter fun i =>
    ((isOpen_loopInterior _).preimage OnePoint.continuous_coe).isClosed_compl

theorem out_map {f : ST3.Sphere ≃ₜ ST3.Sphere} (hf : f OnePoint.infty = OnePoint.infty)
    (Γ : LoopCollection) {z w : ℂ} (hz : f (OnePoint.some z) = OnePoint.some w) :
    Out (ST3.mapCollection f Γ) w ↔ Out Γ z := by
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
  unfold Out
  rw [← e.forall_congr_right]
  refine forall_congr' fun i => ?_
  rw [he, ← hz, loopInterior_map hf]

theorem measurableSet_out : MeasurableSet {p : LoopCollection × ℂ | Out p.1 p.2} := by
  have hc : Continuous (OnePoint.some : ℂ → ST3.Sphere) := OnePoint.continuous_coe
  have hm : MeasurableSet {q : (LoopCollection × ℂ) × Loop |
      (OnePoint.some q.1.2 : ST3.Sphere) ∈ loopInterior q.2} :=
    (measurable_snd.prodMk (hc.measurable.comp (measurable_snd.comp measurable_fst)) :
      Measurable fun q : (LoopCollection × ℂ) × Loop =>
        ((q.2, OnePoint.some q.1.2) : Loop × ST3.Sphere)) P170.measurableSet_inner
  have h1 : Measurable (Function.uncurry fun (p : LoopCollection × ℂ) (L : Loop) =>
      {L : Loop | (OnePoint.some p.2 : ST3.Sphere) ∈ loopInterior L}.indicator
        (1 : Loop → ℝ≥0∞) L) := measurable_one.indicator hm
  have h2 := Measurable.lintegral_kernel_prod_right
    (κ := P170.countingKernel.comap Prod.fst measurable_fst) h1
  convert h2 (measurableSet_singleton 0) using 1
  ext ⟨Γ, z⟩
  have hs : MeasurableSet {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ loopInterior L} :=
    (measurable_id.prodMk measurable_const) P170.measurableSet_inner
  have h3 := P170.count_sum (Γ := Γ) (measurable_one.indicator hs :
    Measurable ({L : Loop | (OnePoint.some z : ST3.Sphere) ∈ loopInterior L}.indicator
      (1 : Loop → ℝ≥0∞)))
  change Out Γ z ↔ ∫⁻ L, _ ∂S08.loopCounting Γ = 0
  rw [h3, ENNReal.tsum_eq_zero]
  refine forall_congr' fun i => ?_
  simp [indicator_apply]

end CriticalFK.P870
