import CriticalFK.P1656Stage

/-! P1656: the placed central loop converges in every recoupling. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1656
open I01 P1382 P1655

/-- The marked loop of a stage in its chart. -/
def centre (s : StagePart) : ST3.Loop := ST3.loopOf (loopAt s.1 s.2.2 (markedLoop s.1).loop)

theorem centre_measurable {U : Set ST3.Loop} (hU : IsOpen U) :
    @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) (centre ⁻¹' U) := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  refine measurableSet_sigma_prod fun n => ?_
  let X := fun c : ST1.F (ST4.size n) => ST1.MarkTriple (ST1.representative c).1.val
  let W := ST1.Flag (ST4.size n) × ChartPair
  let φ : (FiniteSample n × ST1.Flag (ST4.size n)) × ChartPair → (Σ c, X c) × W :=
    fun q => (q.1.1.1, (q.1.2, q.2))
  have hφ : Measurable φ := measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  let T : Set ((Σ c, X c) × W) := {q | ST3.loopOf (q.2.2.2.comp (P266.ring (ST1.representative q.1.1).1
    (ST1.representative q.1.1).2 q.1.2 ((ST1.interfaceGraph (ST1.representative q.1.1).1.val
      (ST1.representative q.1.1).2).connectedComponentMk q.2.1))) ∈ U}
  suffices hT : MeasurableSet T from hφ hT
  refine measurableSet_sigma_prod fun c => ?_
  let G : ST1.Flag (ST4.size n) → X c × ChartPair → ST3.Loop := fun t q => ST3.loopOf (q.2.2.comp
    (P266.ring (ST1.representative c).1 (ST1.representative c).2 q.1
      ((ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t)))
  have hG : ∀ t, Measurable (G t) := fun t => by
    have h1 : Continuous fun p : SphereContinuous × ST3.ParametrizedLoop => ST3.loopOf (p.1.comp p.2) :=
      ST3.loopOf_continuous.comp (continuous_fst.compCM continuous_snd)
    exact h1.measurable.comp (measurable_snd.snd.prodMk ((ring_continuous _ _ _).measurable.comp measurable_fst))
  have e : {q : X c × W | ((⟨c, q.1⟩ : Σ c, X c), q.2) ∈ T} =
      ⋃ t, {q : X c × W | q.2.1 = t} ∩ (fun q : X c × W => (q.1, q.2.2)) ⁻¹' (G t ⁻¹' U) := by
    ext ⟨m, t, p⟩
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, T, G]
    exact ⟨fun h => ⟨t, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun t => (measurable_snd.fst (measurableSet_singleton t)).inter
    ((measurable_fst.prodMk measurable_snd.snd) (hG t hU.measurableSet))

/-- The placed central loop converges. -/
theorem centre_transfers : Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, ∃ η : ℕ → ST3.ParametrizedLoop,
    (∀ j, Function.Injective (η j) ∧ Set.range (η j) =
      y.primary.placement ω j '' ST1.interfaceTrace
        (ST1.representative (y.primary.finite j ω).2.1.1.1).1.val
        (ST1.representative (y.primary.finite j ω).2.1.1.1).2
        (markedLoop (y.primary.finite j ω)).loop) ∧
    Tendsto (fun j => ST3.dLoop (ST3.loopOf (η j)) (y.sphere ω).2.1) atTop (𝓝 0) := by
  intro κ Ω _ x hx _
  have := P12.loop_secondCountable
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ST3.Loop
  have hne : b.Nonempty := by
    obtain ⟨t, ht, -⟩ := hb.exists_subset_of_mem_open
      (mem_univ (ST3.loopOf (ContinuousMap.const _ OnePoint.infty))) isOpen_univ
    exact ⟨t, ht⟩
  obtain ⟨U, hU⟩ := hbc.exists_eq_range hne
  refine ⟨tailEvents x fun c _ => centre ⁻¹' U c, tailEvents_valid (stage_measurable hx) fun c _ =>
    centre_measurable (hb.isOpen (hU ▸ mem_range_self c)), fun Ω' _ y r hf => ?_⟩
  obtain ⟨π, h1, h2, h3, h4⟩ := tail_transfer hf
  filter_upwards [h4, ae_limit h1 h2 (spatial_of_surface hx)] with ω h5 h6
  obtain ⟨η, k1, k2⟩ := h6.2.2.2.2.2.1
  have hc : Tendsto (fun j => centre (partOf (rawStage x j (π ω)))) atTop (𝓝 (x.sphere (π ω)).2.1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine k2.congr fun j => congrArg (fun a => ST3.dLoop a (x.sphere (π ω)).2.1) ?_
    exact P266.loop_of_trace (k1 j).1 (loopAt_spec x (π ω) j _).1
      ((k1 j).2.trans (loopAt_spec x (π ω) j _).2.symm)
  have hy : Tendsto (fun j => centre (partOf (rawStage y j ω))) atTop (𝓝 (x.sphere (π ω)).2.1) :=
    tendsto_transfer hb hc fun V hV => by
      obtain ⟨c, rfl⟩ := hU ▸ hV
      exact h5 c
  refine ⟨fun j => loopAt _ (partOf (rawStage y j ω)).2.2 (markedLoop (y.primary.finite j ω)).loop,
    fun j => loopAt_spec y ω j _, ?_⟩
  rw [(h3 ω).2.1]
  exact tendsto_iff_dist_tendsto_zero.1 hy

end CriticalFK.P1656
