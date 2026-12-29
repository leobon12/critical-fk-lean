import CriticalFK.P931Readers
import CriticalFK.P931Measure

/-! Separating the retained disks and labels from the auxiliary fields. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P931
open S07

abbrev ForkBase (ι : Type) (m : ℕ) :=
  CornerPath × (ι → S05.D) × (ι → Fin m → ℝ)

abbrev ForkSeed (ι : Type) (m : ℕ) := ForkBase ι m × (ι → Fld dWin)

def chosenDisk (c : ℝ) (w : P474.FieldInput) (j : ℝ≥0 × S07.Side) : S05.D :=
  (jumpComponent (S44.branchInField w.1 c w.2) j.1 j.2).elim w.1.1 (·.disk)

def chosenField (c : ℝ) (w : P474.FieldInput) (j : ℝ≥0 × S07.Side) : Fld dWin :=
  (jumpComponent (S44.branchInField w.1 c w.2) j.1 j.2).elim w.2 (S44.cutField w.2)

def forkBase {ι : Type} {m : ℕ} (c : ℝ)
    (pick : CornerPath → ι → ℝ≥0 × S07.Side) (lab : CornerPath → ι → Fin m → ℝ)
    (w : P474.FieldInput) : ForkBase ι m :=
  (P474.inputPath c w, (fun i => chosenDisk c w (pick (P474.inputPath c w) i)),
    lab (P474.inputPath c w))

def forkSeed {ι : Type} {m : ℕ} (c : ℝ)
    (pick : CornerPath → ι → ℝ≥0 × S07.Side) (lab : CornerPath → ι → Fin m → ℝ)
    (w : P474.FieldInput) : ForkSeed ι m :=
  (forkBase c pick lab w, fun i => chosenField c w (pick (P474.inputPath c w) i))

def seedReadout {ι : Type} {m : ℕ} (c : ℝ) (p : ForkSeed ι m) :
    CornerPath × (ι → Fin m → CornerPath) :=
  (p.1.1, fun i => S44.familyPaths (p.1.2.1 i) c (p.2 i) (p.1.2.2 i))

def fieldsLaw (c : ℝ) (ι : Type) [Fintype ι] : Measure (ι → Fld dWin) :=
  Measure.pi fun _ => S44.levelLaw c

theorem fields_prob (c : ℝ) (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (fieldsLaw c ι) := by
  have := P474.field_prob c
  unfold fieldsLaw
  infer_instance

theorem seedReadout_aemeasurable (ht : S44.Q13_transport) (c : ℝ)
    {ι : Type} [Countable ι] {m : ℕ} (μ : Measure (ForkSeed ι m)) [IsFiniteMeasure μ] :
    AEMeasurable (seedReadout c) μ := by
  refine measurable_fst.fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 ?_)
  intro i
  let f : ForkSeed ι m → S05.D × (Fin m → ℝ) × Fld dWin :=
    fun p => (p.1.2.1 i, p.1.2.2 i, p.2 i)
  have hf : Measurable f :=
    ((measurable_pi_apply i).comp measurable_fst.snd.fst).prodMk
      (((measurable_pi_apply i).comp measurable_fst.snd.snd).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  exact (family_aemeasurable ht c (μ.map f)).comp_aemeasurable hf.aemeasurable

theorem fixed_family_aemeasurable (ht : S44.Q13_transport) (c : ℝ)
    {m : ℕ} (d : S05.D) (u : Fin m → ℝ) :
    AEMeasurable (fun J => S44.familyPaths d c J u) (S44.levelLaw c) := by
  have := P474.field_prob c
  let f : Fld dWin → S05.D × (Fin m → ℝ) × Fld dWin := fun J => (d, u, J)
  have hf : Measurable f := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact (family_aemeasurable ht c ((S44.levelLaw c).map f)).comp_aemeasurable
    hf.aemeasurable

theorem seed_fiber_law (ht : S44.Q13_transport) (c : ℝ)
    {ι : Type} [Fintype ι] {m : ℕ} (b : ForkBase ι m) :
    (fieldsLaw c ι).map (fun J => seedReadout c (b, J)) =
      (Measure.pi fun i => (S44.levelLaw c).map
        (fun J => S44.familyPaths (b.2.1 i) c J (b.2.2 i))).map (Prod.mk b.1) := by
  have := P474.field_prob c
  have hm := fun i => fixed_family_aemeasurable ht c (b.2.1 i) (b.2.2 i)
  rw [← Measure.pi_map_pi hm]
  have hpi : AEMeasurable
      (fun J : ι → Fld dWin => fun i => S44.familyPaths (b.2.1 i) c (J i) (b.2.2 i))
      (fieldsLaw c ι) := by
    apply aemeasurable_pi_iff.2
    intro i
    exact (hm i).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  exact (AEMeasurable.map_map_of_aemeasurable
    (measurable_const.prodMk measurable_id : Measurable
      (Prod.mk b.1 : (ι → Fin m → CornerPath) → _)).aemeasurable hpi).symm

theorem negative_child (c : ℝ) (w : P474.FieldInput) (j : ℝ≥0 × S07.Side)
    (hm : MatchedJumps (S44.branchInField w.1 c w.2))
    (hj : IsJump (P474.inputPath c w) j)
    (hn : sideJump (P474.inputPath c w) j.2 j.1 < 0) :
    ∃ ch, jumpComponent (S44.branchInField w.1 c w.2) j.1 j.2 = some ch ∧
      ch.positive = false := by
  obtain ⟨ch, hc⟩ := P229.component_some hm hj
  refine ⟨ch, hc, Bool.eq_false_iff.2 ?_⟩
  intro hp
  exact (not_lt_of_ge hn.le) ((P229.component_jump hm hc).2.2.1 hp)

theorem seed_eq_child {ι : Type} {m : ℕ} (c : ℝ)
    (pick : CornerPath → ι → ℝ≥0 × S07.Side) (lab : CornerPath → ι → Fin m → ℝ)
    (w : P474.FieldInput)
    (hc : ∀ i, ∃ ch, jumpComponent (S44.branchInField w.1 c w.2)
      (pick (P474.inputPath c w) i).1 (pick (P474.inputPath c w) i).2 = some ch ∧
      ch.positive = false) :
    seedReadout c (forkSeed c pick lab w) = P474.forkReadout c pick lab w := by
  refine Prod.ext rfl ?_
  funext i
  obtain ⟨ch, he, hp⟩ := hc i
  simp only [seedReadout, forkSeed, forkBase, chosenDisk, chosenField, he,
    Option.elim_some, P474.forkReadout, S44.childPaths]
  simp only [S44.childLaunch, S44.inheritedConstant, hp,
    Bool.false_eq_true, ↓reduceIte, S44.initialLaunch, S44.cutField]
  rfl

theorem seed_fiber_eq_fresh (ht : S44.Q13_transport) {ι : Type} [Fintype ι]
    {m : ℕ} (c : ℝ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ) (w : P474.FieldInput)
    (hc : ∀ i, (jumpComponent (S44.branchInField w.1 c w.2)
      (pick (P474.inputPath c w) i).1 (pick (P474.inputPath c w) i).2).isSome) :
    (fieldsLaw c ι).map (fun J => seedReadout c (forkBase c pick lab w, J)) =
      (Measure.pi fun i => P474.freshFieldFamily c w (pick (P474.inputPath c w) i)
        (lab (P474.inputPath c w) i)).map (Prod.mk (P474.inputPath c w)) := by
  rw [seed_fiber_law ht]
  congr 2
  funext i
  obtain ⟨ch, he⟩ := Option.isSome_iff_exists.1 (hc i)
  simp only [forkBase, chosenDisk, P474.freshFieldFamily, he, Option.elim_some]

end CriticalFK.P931
