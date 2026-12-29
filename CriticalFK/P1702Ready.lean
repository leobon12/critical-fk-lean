import CriticalFK.P1637Plan
import CriticalFK.P1374Good
import CriticalFK.P1378Rim
import CriticalFK.P1161Area
import CriticalFK.P874
import CriticalFK.P1311Estimate
import CriticalFK.P1701Area
import CriticalFK.P1701Loops

/-! P1702: `P1637.Gap5` at one sample. `Ready` collects everything which is known at one good sample; almost every sample
is `Ready`. The clauses of `P1637.BareSpatial` are then deterministic. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open I01 S48 P1637

section defs
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}

/-- Finite facts of one sample of `pairLaw`. -/
structure FiniteGood (z : PalmSample) : Prop where
  bit : z.2.2.2 = false
  cut : ∃ pair, embeddedCut (markedLoop z) = some pair
  blue : 0 < palmBlue z
  window : S03.centralWindow (palmBlue z) (palmRed z)
  split : P594.diskSize [] z + P594.diskSize [0] z + (palmBlue z + palmRed z) = P594.sphereSize z
  red : palmRed z ≤ 2 * palmBlue z
  code : ∃ e, S48.CutDarts ⟨⟨ST4.size z.1,z.2.1.1⟩,(markedLoop z).loop,false⟩ z.2.2 (P659.readCode z) e

/-- The limit coordinates with the tree of the extraction and the cells of the glued sphere. -/
def seenLimit (Φ : FanSpace T Z) (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y) :
    PrimaryLimit := { x.primary.limit y with cell := gluedCell Φ (q y).2 (e y) }

/-- The placed maps of one sample as an extraction on one point. -/
def oneOf (Φ : FanSpace T Z) (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y) :
    PrimaryData Unit :=
  P660.oneData x.primary.scale (fun j => x.primary.finite j y) (fun j => x.primary.placement y j) (seenLimit Φ x q e y)

/-- Everything which is known at one good sample. -/
structure Ready (Φ : FanSpace T Z) (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y) :
    Prop where
  start : Φ.start = none
  upright : Upright (e y)
  placed : P661.Placed Φ (rawOf x q e) y
  fits : Fits Φ (q y).2 (e y) (embeddedPart x y)
  tame : P1374.Tame Φ (q y).2
  fine : ∀ s, P1378.Fine Φ ((q y).2.2 s)
  good : ∀ s, P913.SampleGood Φ ((q y).2.2 s)
  finite : ∀ j, FiniteGood (x.primary.finite j y)
  seen : P660.Seen Φ x.primary.scale (fun j => x.primary.finite j y) (q y).2 (e y) (fun j => x.primary.placement y j)
    (seenLimit Φ x q e y)
  mesh : ExplorationMesh (oneOf Φ x q e y)
  requests : PrimaryRequests (oneOf Φ x q e y)

end defs

theorem finiteGood_ae (P : ℝ) : ∀ᵐ z ∂pairLaw P, FiniteGood z := by
  filter_upwards [P1311.start_bit P, P872.palm_ae P, P874.window_ae P, P1161.sphere_split P, P1161.window_perimeters P,
    P659.pairLaw_readCode_cut P505.ring_law P] with z h1 h2 h3 h4 h5 h6 using ⟨h1, h2.1, h2.2, h3.2, h4, h5, h6⟩

theorem ready_ae (hM : CriticalFK.S48.FanMesh) (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z) (hΦ : IsFan Φ) (h0 : Φ.start = none)
    (Y : Type) [MeasurableSpace Y] (x : RawSurfaceData Y) (q : Y → Core Z)
    (e : Y → Bool → S08.SphereClosureMap) (hx : IsPrimaryExtraction x.primary) (hq : Measurable q)
    (hl : x.primary.law.map q = coreLaw Φ)
    (h : ∀ᵐ y ∂x.primary.law, 0 < (q y).2.1 ∧ Welded Φ (q y).2 (e y) ∧ Upright (e y) ∧ P661.Placed Φ (rawOf x q e) y ∧
        Fits Φ (q y).2 (e y) (embeddedPart x y)) : ∀ᵐ y ∂x.primary.law, Ready Φ x q e y := by
  obtain ⟨hs, hfin, -, -, -, -, -, hlab, hmesh, -, hreq, -⟩ := hx
  have hprob := hΦ.2.2.2.1
  have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have htame : ∀ᵐ y ∂x.primary.law, P1374.Tame Φ (q y).2 := by
    refine ae_of_ae_map (p := fun c : Core Z => P1374.Tame Φ c.2) hq.aemeasurable ?_
    rw [hl]
    exact Measure.quasiMeasurePreserving_snd.ae (P1374.tame_ae hM hΦ)
  have hfine : ∀ᵐ y ∂x.primary.law, ∀ s, P1378.Fine Φ ((q y).2.2 s) :=
    both_sides (R := rawOf x q e) hΦ hq hl (P1378.fine_ae hM hΦ)
  have hsam : ∀ᵐ y ∂x.primary.law, ∀ s, P913.SampleGood Φ ((q y).2.2 s) :=
    both_sides (R := rawOf x q e) hΦ hq hl (P913.sampleGood_ae hΦ)
  have hgood : ∀ᵐ y ∂x.primary.law, ∀ j, FiniteGood (x.primary.finite j y) := ae_all_iff.2 fun j => by
    have h1 := finiteGood_ae (x.primary.scale j)
    rw [← (hfin j).2.2] at h1
    exact ae_of_ae_map (hfin j).2.1.aemeasurable h1
  filter_upwards [h, htame, hfine, hgood, hlab, hmesh, hreq, hsam] with y ⟨a1, a2, a3, a4, a5⟩ a6 a7 a8 a9 a10 a11 a12
  refine ⟨h0, a3, a4, a5, a6, a7, a12, a8, ⟨fun j => (hfin j).1, hs, a1, a2, fun ε hε => ⟨a4.flags ε hε, a4.callers ε hε⟩,
    fun a => (a9 a).2.2.2, fun side a => ?_⟩, ?_, ?_⟩
  · change gluedCell Φ (q y).2 (e y) (sideAddress side a) = _
    have h1 : P661.sideOf (sideAddress side a) = (side, a) := by cases side <;> cases a <;> rfl
    unfold gluedCell
    rw [h1]
  · change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _
    rw [ae_dirac_eq, eventually_pure]
    exact a10
  · change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _
    rw [ae_dirac_eq, eventually_pure]
    exact a11

end CriticalFK.P1702
#print axioms CriticalFK.P1702.ready_ae
