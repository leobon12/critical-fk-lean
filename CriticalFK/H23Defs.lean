import CriticalFK.P534Near
import CriticalFK.P534Bare
import CriticalFK.P1816Mixed

/-! H23: **repaired texts for the plan P534.** (1) The law of the limit pair of area one is written down (`unitFans`), and the partners of the exact maps converge to
it on all Borel boxes; before, the plan asked for the law of the two rooted disks for EVERY choice of partners, which needs that the topological picture
(areas, loops, lengths, tree) determines the two fields. (2) The marked sphere is drawn by the kernel of P1699 (fresh frame, third point red) and has its exact law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.H23
open S08 S48 I01 P1637 P1699 P534

/-! The pair of area one. -/

/-- Density of two unit disks of total area A = 1/u² when a pair with common length u, density exp(-u-1/u) du, is asked to have area one: u exp(-u-1/u). -/
def unitWeight (y : LoopDisk × LoopDisk) : ℝ≥0∞ :=
  ENNReal.ofReal (P494.scaleOf y * Real.exp (-P494.scaleOf y - 1 / P494.scaleOf y))

/-- The law of the two rooted disks of a pair of area one. -/
def unitRoots : Measure (LoopDisk × LoopDisk) := S09.normalizedFinite (twoDisks.withDensity unitWeight)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

def rootsAt (Φ : FanSpace T Z) (z : Z × Z) : LoopDisk × LoopDisk := (Φ.rooted z.1 [], Φ.rooted z.2 [])

/-- **The law of the pair of fans of area one**: fair sign, two independent fans with the density `unitWeight`, the length from the areas. -/
def unitFans (Φ : FanSpace T Z) : Measure (Core Z) :=
  fairBit.prod ((S09.normalizedFinite ((Φ.law.prod Φ.law).withDensity fun z => unitWeight (rootsAt Φ z))).map
    fun z => (P494.scaleOf (rootsAt Φ z), putSide false z.1 z.2))

/-- The event of a box: sign and Borel sets for both fans. -/
def box (b : Bool) (A B : Set Z) : Set (Core Z) := {q | q.1 = b ∧ q.2.2 false ∈ A ∧ q.2.2 true ∈ B}

/-- Convergence on all Borel boxes of the two fans, with any bounded continuous reading of the length. -/
def BoxTo (ν : ℕ → Measure (Core Z)) (ν' : Measure (Core Z)) : Prop :=
  ∀ (b : Bool) (φ : BoundedContinuousFunction ℝ ℝ≥0) (A B : Set Z), MeasurableSet A → MeasurableSet B →
    Tendsto (fun j => ∫⁻ q in box b A B, φ q.2.1 ∂ν j) atTop (𝓝 (∫⁻ q in box b A B, φ q.2.1 ∂ν'))

theorem BoxTo.along {ν : ℕ → Measure (Core Z)} {ν' : Measure (Core Z)} (h : BoxTo ν ν') {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    BoxTo (ν ∘ r) ν' := fun b φ A B hA hB => (h b φ A B hA hB).comp hr

/-- The exact law of the two rooted disks. -/
def AreaExact (Φ : FanSpace T Z) (μ : Measure (Core Z)) : Prop := μ.map (rootsOf Φ) = unitRoots

/-! The marked sphere. -/

/-- The kernel which finds the cut record of two rooted disks, with the exact law of the records (`P1816.dens` = constant times s^4). -/
def IsRecordKernel (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)) : Prop :=
  IsMarkovKernel κ ∧ ∃ J : Measure CutRecord, SigmaFinite J ∧ J.map Prod.fst = criticalDecoratedPalm ∧ J.map P495.recordPair = pairsLaw ∧
    (∀ᵐ r ∂J, PalmGood r.1 ∧ P495.RecordGood r) ∧
    (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm ∧
    twoDisks ⊗ₘ κ = ((J.prod P494.unif).withDensity P1816.dens).map fun x => (diskPair x, x)

/-- `P534.Framed` with the kernel of P1699 in place of any kernel, and with the exact law of the two disks. -/
def FramedR {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Prop :=
  ∃ (Ω₀ Z : Type) (_ : MeasurableSpace Ω₀) (_ : StandardBorelSpace Ω₀) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (T : TreeSpace Ω₀)
    (Φ : FanSpace T Z) (q : Ω → Core Z) (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ))
    (k : Kernel S12.PrimaryInput (Core Z × S09.SphereMarked)) (hR : Measurable (rootsOf Φ)),
    IsFan Φ ∧ Φ.start = none ∧ Measurable q ∧ UnitCore Φ (x.primary.law.map q) ∧ AreaExact Φ (x.primary.law.map q) ∧
    (∀ᵐ ω ∂x.primary.law, (x.primary.limit ω).tree = coreTree Φ (q ω)) ∧ IsRecordKernel κ ∧ IsMarkovKernel k ∧
    x.primary.law.map (fun ω => (q ω, x.sphere ω)) = x.primary.law.map q ⊗ₘ ((allK κ).map drawnSphere).comap (rootsOf Φ) hR ∧
    x.primary.law.map (fun ω => (neutralPast x ω, (q ω, x.sphere ω))) =
      x.primary.law.map (neutralPast x) ⊗ₘ k.comap Prod.fst measurable_fst

def palmOf (z : S09.SphereMarked) : DecoratedPalmPoint := (z.1.1.1, z.1.1.2, z.2.1, z.2.2)
def markedOf (d : DecoratedPalmPoint) (m : Fin 3 → ST3.Sphere) : S09.SphereMarked := (((d.1, d.2.1), m), (d.2.2.1, false))

/-- The mean of `g` over a fresh frame (three area points, the third one on the red side of the marked loop) and over fresh marks. -/
def reframed (g : S09.SphereMarked → ℝ≥0∞) (z : S09.SphereMarked) : ℝ≥0∞ :=
  ∫⁻ p, ∫⁻ m, g (markedOf (P623.movedPalm (palmOf z) p) m) ∂P782.palmMarks (P623.movedPalm (palmOf z) p) ∂redMarks (palmOf z)

/-- **The frame of the sphere is fresh**, given the tree and all finite maps without marks. -/
def FreshFrame {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Prop :=
  ∀ (f : S12.PrimaryInput × (ℕ → UnmarkedSample) → ℝ≥0∞) (g : S09.SphereMarked → ℝ≥0∞), Measurable f → Measurable g →
    ∫⁻ ω, f (neutralPast x ω) * g (x.sphere ω) ∂x.primary.law = ∫⁻ ω, f (neutralPast x ω) * reframed g (x.sphere ω) ∂x.primary.law

/-- s^5 exp(-s-1/s), s the length of the marked loop, divided by the area of the side which contains ∞. -/
def exactWeight (ℓ : ST2.State × ST3.Loop → ℝ) (z : S09.SphereMarked) : ℝ≥0∞ :=
  ENNReal.ofReal (P1816.shape.weight (ℓ (z.1.1.1, z.2.1))) / (z.1.1.1.2 : Measure ST3.Sphere) (sideDomain z.2.1 true)

/-- **The exact law of the marked sphere** of area one (compare `P1816.MixedPair` for all sizes). -/
def ExactSphere {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Prop :=
  ∀ ℓ, P1758.IsLength ℓ → x.primary.law.map x.sphere =
    S09.normalizedFinite ((S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).withDensity (exactWeight ℓ))

end CriticalFK.H23
