import CriticalFK.P1761Final
import CriticalFK.P781Loops

/-! P1767: **every loop of the added field but the central one is the rim of a disk of the tree** (`found_ae`), for almost every painted input.
`P1761.loop_core` says it on the sample space of the surface; to pass to the law of the input the event is written as a Borel set (`Found`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 P1586 P1761 ST3 TopologicalSpace

/-- Code of the closed side of the loop M which contains the point number k of a dense sequence. -/
def sideCode (M : Loop) (k : ℕ) : Code := fun i =>
  decide (∃ j, denseSeq ST1.Sphere j ∈ connectedComponentIn M.traceᶜ (denseSeq ST1.Sphere k) ∧ denseSeq ST1.Sphere j ∈ ballUnion i)

theorem side_open (M : Loop) (q : ST1.Sphere) : IsOpen (connectedComponentIn M.traceᶜ q) :=
  (P170.trace_isClosed M).isOpen_compl.connectedComponentIn

theorem sideCode_eq (M : Loop) (k : ℕ) : sideCode M k = codeOf (closure (connectedComponentIn M.traceᶜ (denseSeq ST1.Sphere k))) := by
  funext i
  refine decide_eq_decide.2 ?_
  rw [closure_inter_open_nonempty_iff (P1602.ballUnion_open i)]
  constructor
  · rintro ⟨j,h1,h2⟩; exact ⟨_,h1,h2⟩
  · intro h
    obtain ⟨j,hj⟩ := (denseRange_denseSeq ST1.Sphere).exists_mem_open ((side_open M _).inter (P1602.ballUnion_open i)) h
    exact ⟨j,hj.1,hj.2⟩

theorem sideCode_measurable (k : ℕ) : Measurable fun M : Loop => sideCode M k := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have e : (fun M : Loop => sideCode M k i) ⁻¹' {true} = ⋃ j : ℕ, {M : Loop | denseSeq ST1.Sphere j ∈ connectedComponentIn M.traceᶜ (denseSeq ST1.Sphere k)} ∩
      {_M : Loop | denseSeq ST1.Sphere j ∈ ballUnion i} := by
    ext M; simp [sideCode]
  rw [e]
  exact .iUnion fun j => (P704.component_measurable measurable_id measurable_const measurable_const).inter (.const _)

/-- Every loop of the input but the central one is the rim of a positive disk, in the chart `marks`. -/
def Found (v : SurfaceInput) : Prop := ∀ᵐ M ∂S08.loopCounting (gaugeTarget .marks v.2.1.1.1).2,
  M.trace ≠ (gaugeLoop .marks v.2.1.1).trace → ∃ a k, denseSeq ST1.Sphere k ∉ M.trace ∧ P1761.Positive v a ∧ coreCode v a = sideCode M k

theorem positive_measurable (a : S12.Address) : MeasurableSet {v : SurfaceInput | P1761.Positive v a} := by
  let N : Set (Unit ⊕ S12.PrimaryNode) := Sum.inr '' {p | p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0}
  have side (k : Fin 2) : Measurable fun p : S12.PrimaryNode => P598.sideOf p k 0 := by
    have h : Measurable fun p : S12.PrimaryNode => p.2.2.2.2.2.2.1 := by fun_prop
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp ((GMCTilings.CadlagPath.measurable_eval (d := 2) 0).comp h)
  have hN : MeasurableSet N := by
    refine measurableSet_inr_image.2 ((measurable_snd.fst (measurableSet_singleton true)).inter ((measurableSet_lt measurable_const
      ((side 0).add (side 1))).inter ?_))
    exact (measurable_snd.snd.snd.fst (measurableSet_singleton (0:ℝ))).compl
  have e : {v : SurfaceInput | P1761.Positive v a} = {_v | a ≠ [] ∧ a ≠ [0]} ∩ (fun v : SurfaceInput => v.1 a) ⁻¹' N := by
    ext v
    have hn : (∃ p, P598.nodeAt v a = some p ∧ p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0) ↔ v.1 a ∈ N := by
      unfold P598.nodeAt
      cases v.1 a <;> simp [N]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, ← hn, P1761.Positive]
    tauto
  rw [e]
  exact (MeasurableSet.const _).inter ((by fun_prop : Measurable fun v : SurfaceInput => v.1 a) hN)

theorem trace_eq_measurable {X : Type*} [MeasurableSpace X] {A B : X → Loop} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {x | (A x).trace = (B x).trace} := by
  have e : {x | (A x).trace = (B x).trace} = ⋂ i, {x | ((A x).trace ∩ ballUnion i).Nonempty ↔ ((B x).trace ∩ ballUnion i).Nonempty} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i => by rw [h],fun h => (closed_of_places (P170.trace_isClosed _) h).antisymm (closed_of_places (P170.trace_isClosed _) fun i => (h i).symm)⟩
  rw [e]
  exact .iInter fun i => (hA (P781.isOpen_hit (P1602.ballUnion_open i)).measurableSet).iff (hB (P781.isOpen_hit (P1602.ballUnion_open i)).measurableSet)

theorem found_measurable : MeasurableSet {v : SurfaceInput | Found v} := by
  have := ST3.loop_polish
  let := P12.loop_secondCountable
  have mt : Measurable fun v : SurfaceInput => gaugeTarget .marks v.2.1.1.1 := (P589.gaugeTarget_measurable .marks).comp (by fun_prop)
  have ml : Measurable fun v : SurfaceInput => gaugeLoop .marks v.2.1.1 := (P704.gaugeLoop_measurable .marks).comp (by fun_prop)
  let κ : Kernel SurfaceInput Loop := P170.countingKernel.comap (fun v => (gaugeTarget .marks v.2.1.1.1).2) mt.snd
  let E : Set (SurfaceInput × Loop) := {p | p.2.trace ≠ (gaugeLoop .marks p.1.2.1.1).trace → ∃ a k, denseSeq ST1.Sphere k ∉ p.2.trace ∧ P1761.Positive p.1 a ∧
    coreCode p.1 a = sideCode p.2 k}
  have hE : MeasurableSet E := by
    have e : E = {p | p.2.trace = (gaugeLoop .marks p.1.2.1.1).trace} ∪ ⋃ a : S12.Address, ⋃ k : ℕ,
        {p | denseSeq ST1.Sphere k ∈ p.2.trace}ᶜ ∩ ({p | P1761.Positive p.1 a} ∩ {p | coreCode p.1 a = sideCode p.2 k}) := by
      ext p
      simp only [E, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      tauto
    rw [e]
    have m0 : MeasurableSet {p : SurfaceInput × Loop | p.2.trace = (gaugeLoop .marks p.1.2.1.1).trace} :=
      trace_eq_measurable measurable_snd (ml.comp measurable_fst)
    refine m0.union (.iUnion fun a => .iUnion fun k => ?_)
    have m1 : MeasurableSet {p : SurfaceInput × Loop | denseSeq ST1.Sphere k ∈ p.2.trace} :=
      (measurable_snd.prodMk measurable_const) P170.measurableSet_trace
    refine m1.compl.inter ((measurable_fst (positive_measurable a)).inter (measurableSet_eq_fun ?_ ((sideCode_measurable k).comp measurable_snd)))
    exact ((measurable_pi_apply a).comp coreCode_measurable).comp measurable_fst
  have h1 : Measurable fun v => κ v (Prod.mk v ⁻¹' Eᶜ) := Kernel.measurable_kernel_prodMk_left hE.compl
  exact h1 (measurableSet_singleton 0)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem found_input (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hC : S02.T1_1) (h9 : S08.P5_9) (hx : IsSurface .free x) :
    ∀ᵐ v ∂inputLaw x, Found v := by
  have hi := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  refine (ae_map_iff hi found_measurable).2 ?_
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [sound_ae h1 h3 hC h9 hx, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2.2.1, gap_ae (.inl hp)] with ω H hm hc hg
  set v := surfaceInput x ω with hv
  set f := gaugeMap .marks v.2.1.1.1 with hf
  obtain ⟨e,he⟩ := mapCollection_spec f v.2.1.1.1.1.2
  have h2 : (gaugeTarget .marks v.2.1.1.1).2 = mapCollection f v.2.1.1.1.1.2 := by simp [gaugeTarget, hf, gaugeMap]
  change Found v
  unfold Found
  rw [h2]
  refine P189.ae_counting.2 (e.surjective.forall.2 fun o hi => ?_)
  rw [he o] at hi ⊢
  change (chartLoop v o).trace ≠ _ at hi
  change ∃ a k, denseSeq ST1.Sphere k ∉ (chartLoop v o).trace ∧ P1761.Positive v a ∧ coreCode v a = sideCode (chartLoop v o) k
  have hne : (occurrenceLoop o).trace ≠ (x.sphere ω).2.1.trace := fun h => hi (by
    change ((occurrenceLoop o).map f).trace = ((x.sphere ω).2.1.map f).trace
    rw [P38.loop_map_trace, P38.loop_map_trace, h])
  obtain ⟨a,D,hr,⟨q,hq,rfl⟩,hcore,-⟩ := loop_core H hm hc.1 hg o hne
  obtain ⟨g1,g2⟩ := chart_side v o hq
  obtain ⟨k,hk⟩ := (denseRange_denseSeq ST1.Sphere).exists_mem_open (side_open (chartLoop v o) (f q)) ⟨_,mem_connectedComponentIn g2⟩
  refine ⟨a,k,connectedComponentIn_subset _ _ hk,hr,?_⟩
  rw [sideCode_eq, ← connectedComponentIn_eq hk]
  change codeOf (P598.core .marks v a) = _
  rw [P1587.core_eq, hcore, ← hf, f.image_closure, g1]

/-- **The rims of the disks.** -/
theorem found_ae (H : WallInputs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hC : S02.T1_1) (h9 : S08.P5_9) (hx : IsSurface .free x) :
    ∀ᵐ s : FieldInput ∂painted (inputLaw x), ∀ W, S10.Occurs (S10.walls false s.2.1) W → W.loop.trace ≠ (gaugeLoop .marks s.1.2.1.1).trace →
      ∃ a t, P1761.Positive s.1 a ∧ coreCode s.1 a = codeOf (closure (W.side t)) := by
  filter_upwards [painted_fst H.cle H.six.1 hx (found_input h1 h3 hC h9 hx), walls_are_loops H hx] with s hs hw W hW hne
  obtain ⟨hv,o,ho⟩ := hw.1 W hW
  set f := gaugeMap .marks s.1.2.1.1.1 with hf
  obtain ⟨e,he⟩ := mapCollection_spec f s.1.2.1.1.1.1.2
  have h2 : (gaugeTarget .marks s.1.2.1.1.1).2 = mapCollection f s.1.2.1.1.1.1.2 := by simp [gaugeTarget, hf, gaugeMap]
  have hs' : Found s.1 := hs
  unfold Found at hs'
  rw [h2] at hs'
  have h4 := P189.ae_counting.1 hs' (e o)
  rw [he o] at h4
  obtain ⟨a,k,h5,h6,h7⟩ := h4 (by change (chartLoop s.1 o).trace ≠ _; rw [← ho]; exact hne)
  change denseSeq ST1.Sphere k ∉ (chartLoop s.1 o).trace at h5
  change _ = sideCode (chartLoop s.1 o) k at h7
  rw [← ho] at h5 h7
  obtain ⟨b,hb⟩ := side_of_wall hv (q := denseSeq ST1.Sphere k) h5
  exact ⟨a,if b then .left else .right,h6,by rw [h7, sideCode_eq, hb]; rfl⟩

end CriticalFK.P1767
#print axioms CriticalFK.P1767.found_ae
