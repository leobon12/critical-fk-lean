import CriticalFK.P650Law
import CriticalFK.P485Noise

/-! P650: a step whose data are measurable up to null sets, with the right laws and almost surely the right geometry, gives `S48.StepExists`:
outside of a Borel set of full measure it is replaced by one fixed step. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P650
open S48 (StepData LoopDisk unitLaw StepGeometry StepExists)
open S44 (levelLaw)

theorem step_exists {Ω : Type} [mΩ : MeasurableSpace Ω] [hΩ : StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → StepData}
    (hd : AEMeasurable (fun ω => (S ω).disk) μ) (hp : AEMeasurable (fun ω => (S ω).path) μ)
    (hk : ∀ n, AEMeasurable (fun ω => (S ω).kids n) μ) (hs : ∀ (n : ℕ) (z : S07.ClosedDisk), AEMeasurable (fun ω => (S ω).shut n z) μ)
    (l1 : μ.map (fun ω => (S ω).disk) = unitLaw)
    (l2 : μ.map (fun ω => ((S ω).path, (S ω).kids)) = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => unitLaw))
    (hg : ∀ᵐ ω ∂μ, StepGeometry (S ω))
    (l3 : μ.map (fun ω => ((S ω).disk, S07.sidePath (S ω).path .left 0)) = unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1))) : StepExists := by
  have : Nonempty S07.ClosedDisk := ⟨⟨0, by simp⟩⟩
  let e : ℕ → S07.ClosedDisk := TopologicalSpace.denseSeq _
  have h : ∀ᵐ ω ∂μ, (S ω).disk = hd.mk _ ω ∧ (S ω).path = hp.mk _ ω ∧ (∀ n, (S ω).kids n = (hk n).mk _ ω) ∧
      ∀ n k, (S ω).shut n (e k) = (hs n (e k)).mk _ ω := by
    filter_upwards [hd.ae_eq_mk, hp.ae_eq_mk, ae_all_iff.2 fun n => (hk n).ae_eq_mk,
      ae_all_iff.2 fun n => ae_all_iff.2 fun k => (hs n (e k)).ae_eq_mk] with ω a b c d using ⟨a, b, c, d⟩
  obtain ⟨G, h0, mG, hG⟩ := h.exists_measurable_mem
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let S' : Ω → StepData := fun ω => if ω ∈ G then S ω else S ω₀
  have hS : ∀ᵐ ω ∂μ, S' ω = S ω := by filter_upwards [h0] with ω hω using ite_eq_left hω
  have key : ∀ {A : Type} [MeasurableSpace A] (F : StepData → A) (f : Ω → A), Measurable f → (∀ ω ∈ G, F (S ω) = f ω) →
      Measurable fun ω => F (S' ω) := by
    intro A _ F f mf hf
    have : (fun ω => F (S' ω)) = fun ω => if ω ∈ G then f ω else F (S ω₀) := by
      funext ω
      by_cases hω : ω ∈ G
      · simp only [S', ite_eq_left hω]; exact hf ω hω
      · simp only [S', ite_eq_right hω]
    rw [this]; exact Measurable.ite mG mf measurable_const
  refine ⟨Ω, mΩ, hΩ, μ, S', inferInstance, key StepData.disk _ hd.measurable_mk fun ω hω => (hG ω hω).1,
    key StepData.path _ hp.measurable_mk fun ω hω => (hG ω hω).2.1,
    fun n => key (fun s => s.kids n) _ (hk n).measurable_mk fun ω hω => (hG ω hω).2.2.1 n, fun n z => ?_, ?_, ?_, ?_, ?_⟩
  · have m : ∀ k, Measurable fun ω => (S' ω).shut n (e k) := fun k =>
      key (fun s => s.shut n (e k)) _ (hs n (e k)).measurable_mk fun ω hω => (hG ω hω).2.2.2 n k
    obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 ((TopologicalSpace.denseRange_denseSeq S07.ClosedDisk) z)
    choose k hk' using hx
    refine measurable_of_tendsto_metrizable (fun i => m (k i)) (tendsto_pi_nhds.2 fun ω => ?_)
    have : (fun i => (S' ω).shut n (e (k i))) = fun i => (S' ω).shut n (x i) := funext fun i => congrArg _ (hk' i)
    rw [this]
    exact ((S' ω).shut n).continuous.continuousAt.tendsto.comp hl
  · rw [← l1]; exact Measure.map_congr (hS.mono fun ω h => congrArg StepData.disk h)
  · rw [← l2]; exact Measure.map_congr (hS.mono fun ω h => by show ((S' ω).path, (S' ω).kids) = _; rw [h])
  · filter_upwards [hS, hg] with ω a b; rw [a]; exact b
  · rw [← l3]; exact Measure.map_congr (hS.mono fun ω h => by show ((S' ω).disk, S07.sidePath (S' ω).path .left 0) = _; rw [h])

/-- The laws of path and kids, from the laws of the disks and of the fields. -/
theorem kids_law (hp : AEMeasurable path law) (hd : ∀ n, AEMeasurable (fun w => dsk w n) law) (hf : ∀ n, AEMeasurable (fun w => fld w n) law)
    (h1 : law.map (fun w => (path w, dsk w)) = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1))
    (h2 : law.map (fun w => ((path w, dsk w), fld w)) = (law.map fun w => (path w, dsk w)).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0)) :
    law.map (fun w => ((step w).path, (step w).kids)) = (S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => unitLaw) := by
  have aD : AEMeasurable dsk law := AEMeasurable.of_eval hd
  have aF : AEMeasurable fld law := AEMeasurable.of_eval hf
  have aX : AEMeasurable (fun w => ((path w, dsk w), fld w)) law := (hp.prodMk aD).prodMk aF
  have pU : IsProbabilityMeasure (S07.uniformSplitLaw 1) := by
    have h : law.map path = S07.uniformSplitLaw 1 := by
      have h := congrArg (Measure.map Prod.fst) h1
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hp.prodMk aD), Measure.map_fst_prod, measure_univ, one_smul] at h
    rw [← h]; exact (Measure.isProbabilityMeasure_map_iff hp).2 inferInstance
  have hN : MeasurePreserving nst (levelLaw 0) (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) :=
    ⟨nst_spec.1, nst_spec.2.1⟩
  have mz : MeasurePreserving (fun f : ℕ → Fld dWin => fun n => nst (f n)) (Measure.infinitePi fun _ : ℕ => levelLaw 0)
      (Measure.infinitePi fun _ : ℕ => (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) := by
    refine ⟨Measurable.of_eval fun n => hN.measurable.comp (measurable_pi_apply n), ?_⟩
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => levelLaw 0) (f := fun _ => nst) fun _ => hN.measurable
    rw [hN.map_eq] at h; exact h
  have a1 := measurePreserving_prodAssoc (S07.uniformSplitLaw 1) (Measure.infinitePi fun _ : ℕ => S05.K 2 1) (Measure.infinitePi fun _ : ℕ => levelLaw 0)
  have a2 := (MeasurePreserving.id (S07.uniformSplitLaw 1)).prod ((MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => S05.K 2 1)).prod mz)
  have a3 := (MeasurePreserving.id (S07.uniformSplitLaw 1)).prod
    (P485.zip_law (S05.K 2 1) (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection))
  have a4 := a3.comp (a2.comp a1)
  rw [h1] at h2
  have h := a4.map_eq
  rw [← h2, AEMeasurable.map_map_of_aemeasurable a4.measurable.aemeasurable aX] at h
  exact h

end CriticalFK.P650
