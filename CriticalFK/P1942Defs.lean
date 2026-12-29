import CriticalFK.P1854Facts
import CriticalFK.P1816Mixed
import CriticalFK.P1853Seen

/-! P1942: definitions for the plan of `P1854.Gap3`. ONE cut record r (sphere, central loop, two disks, charts) is seen in the frame of three free
marks n; there the signed field J' is drawn. What J' shows in the two charts of the moved record are the fields of the two root disks.
* `skel`: a record without its loops. The records are drawn again so that, given the skeleton, the loops are those of a fresh field (`Loose`).
* `IsHalves`: given central loop and colour, J' is drawn by one kernel Q, and in any two charts it is a fair coin and two free fields.
* `castLaw`, `sceneOf`: record, label u, frame p (third mark red), frame n, common length, J'; and the scene which is read from them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1942
open ST3 S08 S48 P495 I01 P1637 P1699 P1816
open S44 (levelLaw)
open S10 (AuxiliaryField)

/-! ### Reading J' in two charts -/

/-- e b is a conformal chart of a side of L, up to the rim: e false of the blue side `sideDomain L c`, e true of the other one. -/
def SideCharts (L : Loop) (c : Bool) (e : Bool → SphereClosureMap) : Prop :=
  ∀ b, Function.Injective (e b) ∧ ∃ (M : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius M ∧ DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
    InjOn φ (Metric.ball 0 1) ∧ (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 = sideDomain L (xor c b) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, closureExtension (e b) z = M (OnePoint.some (φ z))

/-- The number of the wall of J' (odd parity) with the loop L. -/
def central (J' : AuxiliaryField) (L : Loop) : ℕ := sInf {n | n % 2 = 1 ∧ ∃ W, S11.comparisonWalls J' n = some W ∧ W.loop = L}
/-- J' with the central wall L; every caller has the chart e. The real field and the disk of the chart play no part. -/
def sliceOf (J' : AuxiliaryField) (L : Loop) (e : SphereClosureMap) : K13.Slice := K13.withBase (J',0,central J' L,fun _ => ⟨(0,0,0),e⟩)
/-- Number of the caller on the side b of L (`false`: blue). -/
def rootAt (J' : AuxiliaryField) (L : Loop) (e : SphereClosureMap) (b : Bool) : ℕ := K13.rootCaller (sliceOf J' L e) (!b)
/-- The loops of all walls. -/
def loopsOf (J' : AuxiliaryField) : LoopCollection := S10.unmarked (S10.walls false J')

/-- **What J' shows**: coin of L and the fields in the two charts, without their constants. -/
structure ReadsAt (J' : AuxiliaryField) (L : Loop) (e : Bool → SphereClosureMap) (v : Bool × (Bool → Fld dWin)) : Prop where
  wall : ∃ W, S11.comparisonWalls J' (central J' L) = some W ∧ S10.WallParity false W ∧ W.loop = L
  roots : ∀ b, K13.IsRoot (sliceOf J' L (e b)) (!b) (rootAt J' L (e b) b)
  region : ∀ b, points (K13.caller (sliceOf J' L (e b)) (rootAt J' L (e b) b)).node.domain = pt ⁻¹' (closureExtension (e b) '' Metric.ball 0 1)
  coin : v.1 = (K13.caller (sliceOf J' L (e false)) (rootAt J' L (e false) false)).interiorSide
  scalar : ∀ b, S11.unitScalar K13.depth (K13.alone (sliceOf J' L (e b))).1 0 (rootAt J' L (e b) b) =
    shift (v.2 b) ((K13.caller (sliceOf J' L (e b)) (rootAt J' L (e b) b)).node.mean * S10.heightGap)

/-- A fair coin and two free fields. -/
def halfLaw : Measure (Bool × (Bool → Fld dWin)) := fairBit.prod (Measure.pi fun _ => levelLaw 0)

/-- What J' needs to know of a sphere with a central loop: here the colour bit is the colour of the point 0. -/
def tgt (d : DecoratedPalmPoint) : MarkedTarget := ((d.1,d.2.1),(d.2.2.1,decide (pt 0 ∈ sideDomain d.2.2.1 d.2.2.2)),0)

theorem tgt_measurable : Measurable tgt := by
  have h1 : Measurable fun d : DecoratedPalmPoint => decide (pt 0 ∈ sideDomain d.2.2.1 d.2.2.2) := by
    refine measurable_to_bool ?_
    have k : Measurable fun d : DecoratedPalmPoint => (((d.2.2.1,d.2.2.2),pt 0) : (Loop × Bool) × ST3.Sphere) := by fun_prop
    convert k P170.measurableSet_side using 1
    ext d; simp
  exact (by fun_prop : Measurable fun d : DecoratedPalmPoint => (d.1,d.2.1)).prodMk
    (((by fun_prop : Measurable fun d : DecoratedPalmPoint => d.2.2.1).prodMk h1).prodMk measurable_const)

/-- The critical sphere with its loops, a counted loop and a colour; then J' with these loops and this colour. -/
def signedPalm : Measure (DecoratedPalmPoint × AuxiliaryField) := criticalDecoratedPalm ⊗ₘ P1853.seenKernel.comap tgt tgt_measurable

/-- **Given central loop and colour, J' is drawn by Q, independent of the sphere; in two charts it is a fair coin and two free fields**, whatever law
the charts have, as long as they are drawn without J'. -/
structure IsHalves (Q : Kernel (Loop × Bool) AuxiliaryField) : Prop where
  markov : IsMarkovKernel Q
  given : signedPalm.map (fun y => ((y.1.1,y.1.2.2),y.2)) = (criticalDecoratedPalm.map fun d => (d.1,d.2.2)) ⊗ₘ Q.comap Prod.snd measurable_snd
  loops : ∀ᵐ y ∂signedPalm, y.1.2.1 = loopsOf y.2
  free : ∀ ν : Measure ((Loop × Bool) × (Bool → SphereClosureMap)), SFinite ν → ν.map Prod.fst ≪ criticalDecoratedPalm.map (fun d => d.2.2) →
    (∀ᵐ k ∂ν, SideCharts k.1.1 k.1.2 k.2) → ∃ F : ((Loop × Bool) × (Bool → SphereClosureMap)) × AuxiliaryField → Bool × (Bool → Fld dWin),
      Measurable F ∧ (ν ⊗ₘ Q.comap Prod.fst measurable_fst).map (fun y => (y.1,F y)) = ν.prod halfLaw ∧
      ∀ᵐ y ∂ν ⊗ₘ Q.comap Prod.fst measurable_fst, ReadsAt y.2 y.1.1.1 y.1.2 (F y)

/-- **The walls inside a side of L are the nested loops of the field in the chart.** -/
def Nested (Q : Kernel (Loop × Bool) AuxiliaryField) : Prop :=
  ∀ ν : Measure ((Loop × Bool) × (Bool → SphereClosureMap)), SFinite ν → ν.map Prod.fst ≪ criticalDecoratedPalm.map (fun d => d.2.2) →
    (∀ᵐ k ∂ν, SideCharts k.1.1 k.1.2 k.2) → ∀ᵐ y ∂ν ⊗ₘ Q.comap Prod.fst measurable_fst, ∀ v, ReadsAt y.2 y.1.1.1 y.1.2 v →
      ∀ b, InteriorDecoration (loopsOf y.2) (P650.nst (v.2 b)) (sideDomain y.1.1.1 (xor y.1.1.2 b)) (y.1.2 b) ∧ (P650.nst (v.2 b)).IsSimpleDisjoint

/-! ### Records -/

/-- A record without its loops: sphere, central loop with its flag; pair of disks; charts. -/
abbrev Skel := (ST2.State × Loop × Bool) × QuantumPair × (Bool → SphereClosureMap)
def skel (r : CutRecord) : Skel := ((r.1.1,r.1.2.2),r.2.1,r.2.2.1)
theorem skel_measurable : Measurable skel := by unfold skel; fun_prop

/-- The conclusions of `P1699.records`. -/
structure IsRec (J : Measure CutRecord) : Prop where
  sigma : SigmaFinite J
  palm : J.map Prod.fst = criticalDecoratedPalm
  pairs : J.map recordPair = pairsLaw
  good : ∀ᵐ r ∂J, PalmGood r.1 ∧ RecordGood r
  moved : (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm
  good' : ∀ᵐ x ∂J ⊗ₘ freeMarks, RecordGood (P782.moveRecord x)

/-- Given the skeleton, the loops of the sphere are the walls of a field which reads central loop and flag only. (The records of `S08.P5_9` need not have
this: their charts could be turned by a function of the loops.) -/
def Loose (Q : Kernel (Loop × Bool) AuxiliaryField) (J : Measure CutRecord) : Prop :=
  J.map (fun r => (skel r,r.1.2.1)) = ((J.map skel) ⊗ₘ Q.comap (fun k => k.1.2) (by fun_prop)).map fun y => (y.1,loopsOf y.2)

/-- A record, three free marks, and J' in the frame of these marks. -/
def drawn (J : Measure CutRecord) : Measure ((CutRecord × P1699.Marks) × AuxiliaryField) :=
  (J ⊗ₘ freeMarks) ⊗ₘ P1853.seenKernel.comap (fun x => tgt (P782.moveRecord x).1) (tgt_measurable.comp P782.measurable_moveRecord.fst)

/-- **J' splits into a coin and two fields**, independent of the skeleton and the marks; the nested loops of the fields are the loops of the record. -/
structure IsSplit (J : Measure CutRecord) (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)) : Prop where
  meas : Measurable F
  law : (drawn J).map (fun y => ((skel y.1.1,y.1.2),F y)) = ((J ⊗ₘ freeMarks).map fun x => (skel x.1,x.2)).prod halfLaw
  loops : ∀ᵐ y ∂drawn J, ∀ b, y.1.1.2.2.2 b = P650.nst ((F y).2 b)
  reads : ∀ᵐ y ∂drawn J, ReadsAt y.2 (P782.moveRecord y.1).1.2.2.1 (P782.moveRecord y.1).2.2.1 (F y)

/-! ### Casts and scenes -/

/-- ((record, label u of the start of the ring), frame p of the embedded sphere), frame n of J', common length. -/
abbrev Pre := (Draw × P1699.Marks) × ℝ
/-- The records with their exact density (`P1816.reweighted`). -/
def rho (J : Measure CutRecord) : Measure (CutRecord × ℝ) := (J.prod P494.unif).withDensity dens
def preLaw (J : Measure CutRecord) : Measure Pre :=
  ((rho J ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop)) ⊗ₘ
    P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop)).prod mixedLength

/-- The embedded sphere: seen in the frame p, with the marks n. -/
def faceAt (v : Pre) : K13.Sphered := seen v.2 v.1.1 (readIn v.1.1.2 v.1.2)

theorem readIn_measurable : Measurable fun q : P1699.Marks × P1699.Marks => readIn q.1 q.2 :=
  measurable_pi_iff.2 fun i => P49.measurable_normalizingMap_inverse.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem faceAt_measurable : Measurable faceAt :=
  Measurable.comp (g := fun v : (ℝ × Draw) × P1699.Marks => seen v.1.1 v.1.2 v.2) (f := fun v : Pre => ((v.2,v.1.1),readIn v.1.1.2 v.1.2)) seen_measurable
    ((by fun_prop : Measurable fun v : Pre => (v.2,v.1.1)).prodMk
      (readIn_measurable.comp (by fun_prop : Measurable fun v : Pre => (v.1.1.2,v.1.2))))

abbrev Cast := Pre × AuxiliaryField
/-- J' is drawn from the embedded sphere, by the kernel of `K13.fieldPair`. -/
def castLaw (J : Measure CutRecord) : Measure Cast :=
  preLaw J ⊗ₘ P1853.seenKernel.comap (fun v => markedTarget (faceAt v).1 (faceAt v).2) (P705.markedTarget_measurable.comp faceAt_measurable)

/-- The record in the frame of J'. -/
def here (v : Pre) : CutRecord := P782.moveRecord (v.1.1.1.1,v.1.2)
/-- **The scene.** Sides: the charts of the record in the frame of J'. Germs: the rooted disks without loops, with the fields which J' shows. -/
def sceneOf (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)) (y : Cast) : P1854.Scene :=
  ((faceAt y.1,y.2,central y.2 (here y.1).1.2.2.1),
    (y.1.2,(fun b => ((ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1,(F ((y.1.1.1.1.1,y.1.1.2),y.2)).2 b)),(here y.1).2.2.1))

/-- The clauses of `P1854.IsScene` on laws, without the class of the sphere. -/
structure SceneLaws (Λ : Measure P1854.Scene) : Prop where
  prob : IsProbabilityMeasure Λ
  field : Λ.map (fun S => (S.face,S.field)) = (Λ.map P1854.Scene.face).bind P1854.fieldOf
  disks : Λ.map (fun S => (S.len,fun b => (S.germ b).1)) = S48.mixedLength.prod (Measure.pi fun _ => S05.K 2 1)
  free : Λ.map (fun S => ((S.len,(fun b => (S.germ b).1),S.side),fun b => (S.germ b).2)) =
    (Λ.map fun S => (S.len,(fun b => (S.germ b).1),S.side)).prod (Measure.pi fun _ => levelLaw 0)
  turned : (Λ.prod P1854.unif).map (fun p => (p.1.turn p.2,p.2)) = Λ.prod P1854.unif

end CriticalFK.P1942
