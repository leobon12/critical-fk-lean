import CriticalFK.P1382Tail
import CriticalFK.P1157
import CriticalFK.P661Joint

/-! P1650: sources, targets and nodes of the finite trees converge in every recoupling which follows the tails of the basis
sets of one space `LabelSpace`. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1650
open I01 P1382

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem seeds_measurable : Measurable fun z : PalmSample => z.2.1.2 :=
  P191.measurable_sigma_out _ fun _ => measurable_fst.snd

theorem label_measurable {f : Seeds → S12.Address → ℝ} (hf : ∀ k, Measurable fun u => f u k) {g : PalmSample → S12.Address}
    (hg : Measurable g) : Measurable fun z : PalmSample => f z.2.1.2 (g z) := by
  have : MeasurableSingletonClass S12.Address := ⟨fun _ => trivial⟩
  exact P505.measurable_varying (f := fun (z : PalmSample) k => f z.2.1.2 k) (fun k => (hf k).comp seeds_measurable) hg

theorem source_measurable (a : S12.Address) : Measurable fun z => finitePrimarySource z a :=
  label_measurable (f := sourceSeed) (fun _ => measurable_pi_apply _) (P1157.two_callers a [] fun _ M
    (o : Option (FanCaller (ST1.representative M))) _ => (((o.map fun c => c.disk.key).getD (2 :: a)) : S12.Address))

theorem target_measurable (a : S12.Address) (i : ℕ) : Measurable fun z => finitePrimaryTarget z a i :=
  label_measurable (f := fun u k => targetSeed u k i) (fun _ => measurable_pi_apply _) (P1157.two_callers a [] fun _ M
    (o : Option (FanCaller (ST1.representative M))) _ => (((o.map (·.poolKey)).getD (2 :: a)) : S12.Address))

theorem tree_measurable (P : ℝ) : Measurable fun z : PalmSample => finitePrimary z P (pairAreaUnit P) :=
  Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a

/-- Sources, targets and nodes of all addresses. -/
abbrev LabelSpace := (S12.Address → ℝ) × (S12.Address → ℕ → ℝ) × S12.PrimaryInput

theorem label_borel : BorelSpace LabelSpace ∧ SecondCountableTopology LabelSpace := by
  obtain ⟨a1, a2⟩ := P661.borel_node
  have a3 : BorelSpace (Unit ⊕ S12.PrimaryNode) := P661.sum_borel
  have a4 : SecondCountableTopology (Unit ⊕ S12.PrimaryNode) := instSecondCountableTopologySum
  have a5 : BorelSpace S12.PrimaryInput := Pi.borelSpace
  have a6 : SecondCountableTopology S12.PrimaryInput := instSecondCountableTopologyForallOfCountable
  exact P661.borel_add (P661.borel_add ⟨a5, a6⟩)

def labelRead (P : ℝ) (z : PalmSample) : LabelSpace :=
  (fun a => finitePrimarySource z a, fun a i => finitePrimaryTarget z a i, finitePrimary z P (pairAreaUnit P))

theorem labelRead_measurable (P : ℝ) : Measurable (labelRead P) :=
  (Measurable.of_eval source_measurable).prodMk
    ((Measurable.of_eval fun a => Measurable.of_eval (target_measurable a)).prodMk (tree_measurable P))

theorem exists_basis_seq (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X] :
    ∃ B : ℕ → Set X, IsTopologicalBasis (range B) := by
  have hb := isBasis_countableBasis X
  have hn : (countableBasis X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨t, ht, -⟩ := mem_sUnion.1 (hb.sUnion_eq ▸ mem_univ x)
    exact ⟨t, ht⟩
  obtain ⟨B, hB⟩ := (countable_countableBasis X).exists_eq_range hn
  exact ⟨B, hB ▸ hb⟩

/-- The tests of the stages: the labels at the scale of the stage lie in a basis set. -/
def labelTests (x : RawSurfaceData Ω) (B : ℕ → Set LabelSpace) (c i : ℕ) : Set StagePart :=
  {s | labelRead (x.primary.scale i) s.1 ∈ B c}

theorem labelTests_measurable (x : RawSurfaceData Ω) {B : ℕ → Set LabelSpace} (hB : ∀ c, IsOpen (B c)) (c i : ℕ) :
    @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) (labelTests x B c i) := by
  let _ : MeasurableSpace ChartPair := pairMeasurable
  have := label_borel.1
  exact ((labelRead_measurable (x.primary.scale i)).comp measurable_fst) (hB c).measurableSet

theorem labels_of_follows {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} {B : ℕ → Set LabelSpace}
    (hB : IsTopologicalBasis (range B)) (hx : PrimaryLabels x.primary)
    (h : Follows x (tailEvents x (labelTests x B)) y r) : PrimaryLabels y.primary := by
  have hs : y.primary.scale = x.primary.scale ∘ r := h.2.2.1
  obtain ⟨π, h1, h2, h3, h4⟩ := tail_transfer h
  filter_upwards [ae_limit h1 h2 hx, h4] with ω h5 h6
  have t1 : Tendsto (fun j => labelRead (x.primary.scale j) (x.primary.finite j (π ω))) atTop
      (𝓝 ((fun a => (x.primary.limit (π ω)).sources (Encodable.encode a)), (x.primary.limit (π ω)).targets,
        (x.primary.limit (π ω)).tree)) :=
    (tendsto_pi_nhds.2 fun a => (h5 a).1).prodMk_nhds
      ((tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun i => (h5 a).2.1 i).prodMk_nhds
        (tendsto_pi_nhds.2 fun a => (h5 a).2.2.2))
  have t2 : Tendsto (fun j => labelRead (y.primary.scale j) (y.primary.finite j ω)) atTop
      (𝓝 ((fun a => (x.primary.limit (π ω)).sources (Encodable.encode a)), (x.primary.limit (π ω)).targets,
        (x.primary.limit (π ω)).tree)) := by
    refine tendsto_transfer hB t1 ?_
    rintro _ ⟨c, rfl⟩ hc
    rw [hs]
    exact h6 c hc
  rw [(h3 ω).1]
  intro a
  exact ⟨tendsto_pi_nhds.1 t2.fst_nhds a, fun i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t2.snd_nhds.fst_nhds a) i,
    (h5 a).2.2.1, tendsto_pi_nhds.1 t2.snd_nhds.snd_nhds a⟩

end CriticalFK.P1650
