import CriticalFK.P534Unit

/-! P534: how the sphere of an extraction of exact sizes was drawn: from the two rooted disks of a pair of total area one, blindly to all else. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open S08 S48 I01 P1637 P1699

/-- The two rooted disks have a density which reads their total area only (so it reads the length only, as the whole area is one). -/
def AreaDensity {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (μ : Measure (Core Z)) : Prop :=
  ∃ ψ : ℝ → ℝ≥0∞, Measurable ψ ∧ μ.map (rootsOf Φ) = twoDisks.withDensity fun y => ψ (y.1.totalArea + y.2.totalArea)

/-- The sphere is drawn from a pair `q` of total area one with the same tree: given the tree, `q` and the sphere do not look at the finite maps; given `q`,
the sphere is drawn from the two rooted disks of `q` only. -/
def Framed {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Prop :=
  ∃ (Ω₀ Z : Type) (_ : MeasurableSpace Ω₀) (_ : StandardBorelSpace Ω₀) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (T : TreeSpace Ω₀)
    (Φ : FanSpace T Z) (q : Ω → Core Z) (S : Kernel (LoopDisk × LoopDisk) S09.SphereMarked) (k : Kernel S12.PrimaryInput (Core Z × S09.SphereMarked))
    (hR : Measurable (rootsOf Φ)),
    IsFan Φ ∧ Φ.start = none ∧ Measurable q ∧ UnitCore Φ (x.primary.law.map q) ∧ AreaDensity Φ (x.primary.law.map q) ∧
    (∀ᵐ ω ∂x.primary.law, (x.primary.limit ω).tree = coreTree Φ (q ω)) ∧
    (∀ᵐ ω ∂x.primary.law, Glued Φ (q ω) (embeddedPart x ω)) ∧ IsMarkovKernel S ∧ IsMarkovKernel k ∧
    x.primary.law.map (fun ω => (q ω, x.sphere ω)) = x.primary.law.map q ⊗ₘ S.comap (rootsOf Φ) hR ∧
    x.primary.law.map (fun ω => (neutralPast x ω, (q ω, x.sphere ω))) =
      x.primary.law.map (neutralPast x) ⊗ₘ k.comap Prod.fst measurable_fst

/-- The part of the drawing which is the marked sphere. -/
def drawnSphere (v : Draw × Marks) : S09.SphereMarked := ((((recordOf v.1).1.1, (recordOf v.1).1.2.1), v.2), ((recordOf v.1).1.2.2.1, false))

theorem drawnSphere_measurable : Measurable drawnSphere := by
  have m1 : Measurable fun v : Draw × Marks => recordOf v.1 := recordOf_measurable.comp measurable_fst
  exact ((m1.fst.fst.prodMk m1.fst.snd.fst).prodMk measurable_snd).prodMk (m1.fst.snd.snd.fst.prodMk measurable_const)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem embedK_sphere (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)) [IsMarkovKernel κ] (h : IsFan Φ) (h0 : Φ.start = none) :
    (embedK κ h h0).map (fun E : EmbeddedPart => E.1.1) = ((allK κ).map drawnSphere).comap (rootsOf Φ) (rootsOf_measurable h h0) := by
  ext1 q
  have hb : Measurable fun v : Draw × Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
  rw [Kernel.map_apply _ measurable_fst.fst, embedK_apply, Measure.map_map measurable_fst.fst hb, Kernel.comap_apply,
    Kernel.map_apply _ drawnSphere_measurable]
  rfl

end CriticalFK.P534
