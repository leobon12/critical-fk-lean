import CriticalFK.P1942Face
import CriticalFK.P192Push
import CriticalFK.P1854Plan

/-! P1942: **the plan for `P1854.Gap3`** (the embedding of a pair of fans with its scene). PROVED here: the kernel K, `IsEmbedding`, `MixedShown`, all clauses of `IsScene` and `IsReading` from the eight pieces below. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1942
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1758
open S10 (AuxiliaryField)

instance castTapes : MeasurableSpace (Cast × P1854.Tapes) := Prod.instMeasurableSpace

/-- **What the casts know.** All that Gap5, Gap6, Gap7 need of the way in which J' was drawn. -/
structure CastFacts (J : Measure CutRecord) (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)) : Prop where
  prob : IsProbabilityMeasure (castLaw J)
  records : (castLaw J).map (fun y => (y.1.1.1.1.1,y.1.1.2)) ≪ J ⊗ₘ freeMarks
  frame : ∀ᵐ y ∂castLaw J, y.1.1.1.2 2 ∈ redSide y.1.1.1.1.1.1 ∧ ST2.DistinctMarks y.1.1.1.2 ∧ ST2.DistinctMarks y.1.1.2 ∧ 0 < y.1.2
  law : (castLaw J).map (fun y => ((((skel y.1.1.1.1.1,y.1.1.1.1.2),y.1.1.1.2),y.1.1.2,y.1.2),F ((y.1.1.1.1.1,y.1.1.2),y.2))) =
    ((preLaw J).map fun v => (((skel v.1.1.1.1,v.1.1.1.2),v.1.1.2),v.1.2,v.2)).prod halfLaw
  loops : ∀ᵐ y ∂castLaw J, ∀ b, y.1.1.1.1.1.2.2.2 b = P650.nst ((F ((y.1.1.1.1.1,y.1.1.2),y.2)).2 b)
  reads : ∀ᵐ y ∂castLaw J, ReadsAt y.2 (here y.1).1.2.2.1 (here y.1).2.2.1 (F ((y.1.1.1.1.1,y.1.1.2),y.2))

/-- **Halves: given central loop and colour, J' is one coin and two free fields.** Q = conditional law of J' given (L,flag) under `signedPalm`
(sigma-finite: cut by the diameter of L; `Measure.condKernel` or `condDistrib` after a change of density). `given`: the sphere is independent of the loops
(`criticalDecoratedPalm` = state x loops, then counting; `I01.FieldCompanionExtension` from `P513.FieldCompanionExtension_of`), and `seenKernel` reads no
state up to null sets. `loops`: `FieldCompanionKernelSpec`, `P1761.flip_eq`. `free`: `P1170.ae_goodWall` with `jointSideLaws` (given the wall, the fields on its
two sides are independent and free), `S10.FairWalls` (coin), painting = flip or not (`P705.paintTarget`, `P1827.flip_blue`: blue = side with mean 4k, so
`sideDomain L flag`), then into the charts: `P212.pull_law`, `P1864Slots` (`Tame`, `tame_field`), `P226.map_pullAdd_zero`. `region`, `roots`: `P1853Tour`,
`P209.ae_nice`. F reads the pull of the root callers. Constants: `S02.CLE4SphereLaw`, `S10.P6_1`. -/
def Gap1 : Prop := ∃ Q, IsHalves Q

/-- **Nested: the walls inside a side are the nested loops of the field in its chart.** `ReadsAt` fixes v up to nothing (`coin`, `scalar`), so take v = F of
`IsHalves.free`. Q is fixed by `IsHalves.given` for almost every (L,flag), so walls and fields may be read from `signedPalm`, that is from the walls of
`S10.walls false J'` under `FieldCompanionKernelSpec`. Inside a side: the walls of J' below L are the walls of the field on this side (hierarchy of S10:
`P1171Facts`, `P1171Final`), and nested loops go through conformal maps: `P38ConformalReadout`, `P38S43Readout`, `P38NestedReadout`; the same step for a kid
of a disk is `P1723`, `P1724`. `P650.nst` is the readout of the field in the disk (`IsNest`). Outer side: it is a disk of the sphere too, use a Moebius map.
Simple and disjoint: `P650.IsNest` and the law of the free field. -/
def Gap2 : Prop := ∀ Q, IsHalves Q → Nested Q

/-- **Records with fresh loops.** Take J0 from `S08.P5_9` (`h9.1`), forget the loops, and draw J' by Q(L,flag) from the skeleton: new record = (state, `loopsOf` J',
L, flag; pair; charts; loops `P650.nst` of the fields F.2 b), F from `IsHalves.free` with nu = law of ((L,flag),charts). SideCharts: from `Valid` of J0
(`ActualPair`, `InteriorCut`). The three facts which `P1699.good_of_law` asks: `palm` by `IsHalves.given` and `loops`; `pairs` by the law of F (the nested
loops of a free field have the law `P494.loops`, P650); `Valid 2`: cut part of J0, decorations by `Nested`. Then the rest of `IsRec` word for word as
in the proof of `P1699.records` (it uses only these three facts; hypotheses `S08.P5_9`, `S48.LengthAgreement`, `S02.CLE4SphereLaw`). `Loose` by
construction (`loopsOf` is a.e. equal to a Borel map: `P1628.U6_1f_measurability_of`). -/
def Gap3 : Prop := ∀ Q, IsHalves Q → Nested Q → ∃ J, IsRec J ∧ Loose Q J

/-- **Split: J' in the frame of three free marks.** F = the map of `IsHalves.free` for nu = law of ((L,flag),charts) of the moved record under J x marks; nu is
allowed by `IsRec.moved` (law of central loop and flag) and `good'` (charts). To prove: given (skeleton, marks), J' under `drawn J` has the law Q(moved L,
moved flag). By `Loose` the loops are those of Q(L,flag); moved by the frame map they are those of Q(moved L, moved flag): the kernel Q followed by
`loopsOf` is Moebius covariant for almost every loop, since `criticalDecoratedPalm` is unchanged by `IsRec.moved` and the marks depend on the state only
(`IsHalves.given`; `S02.CLE4SphereLaw`, `P1699.palm_refresh`). Then `seenKernel` draws J' from the loops: `IsHalves.given` once more. `loops`: `Nested` and
`RecordGood (moveRecord x)` give two decorations of one side by one chart, so the collections are equal (as in P1723: one trace, one loop; use
`P589`/`P38` for equality of collections). `reads`: by `free`. -/
def Gap4 : Prop := ∀ Q, IsHalves Q → Nested Q → ∀ J, IsRec J → Loose Q J → ∃ F, IsSplit J F

/-- **Shape: every scene is well formed.** No laws: fix y with `CastFacts.reads`, `frame`, and `IsRec.good`, `good'` carried by `CastFacts.records`
(`ae_of_ae_map`, `ae_le`). The callers of `Scene.bare` are those of `sliceOf` (`P1942.root_number`, `root_caller`, both `rfl`), so `roots` is
`ReadsAt.roots`, `central` is `ReadsAt.wall` with `P49.normalizingMap_trans` (frame p, then its marks = frame n; compare `P1942.face_target`). `disk`, `weld`:
`RecordGood.valid` with `P1699Fits` (`ringDisk`; both roots move by the label u in opposite directions). `cells`: gift at [] is the root disk itself
(`P1854.gift_nil`); `met` = roots, `scalar` = `ReadsAt.scalar`, `valid`: cut identity `InteriorCut` in the frame n (`P782.moved_valid`), scaled from length l
to s: the height is log s - log l (`heightOf`), `P494.scaleDisk_eq`, `P1701`/`P1864.fits_of`. -/
def Gap5 : Prop := ∀ J F, IsRec J → CastFacts J F → ∀ᵐ y ∂castLaw J, P1854.Shape (sceneOf F y)

/-- **Laws of the scene.** `sceneOf F` is a.e. Borel: `faceAt_measurable`, `diskPair_measurable`, `IsSplit.meas`; the number `central` reads the walls
(`P1628.U6_1f_measurability_of`, `P203.measurable_unmarked`). `disks`: `P1816.reweighted` (`rho J` seen by `diskPair` is `twoDisks`), common length independent.
`free`: length, disks and maps are read from skeleton, u, n, s; `CastFacts.law`. `field`: castLaw is drawn by `seenKernel` from `markedTarget`; this is
`K13.fieldPair` by `P705.targetKernel_eq` (the computation at the end of `P1853.field_seen`; marks of the face distinct by `P1942.Framed`).
`turned`: only `ringDisk` reads u; `birthDisk (ringDisk r u b).1 (+-t)` is `ringDisk r (u+t) b`, the law of u is uniform and `dens` does not read u, so
`P651.turn_law` or the invariance of `P494.unif` modulo 1 (labels have period 1). -/
def Gap6 : Prop := ∀ J F, IsRec J → IsSplit J F → CastFacts J F →
  AEMeasurable (sceneOf F) (castLaw J) ∧ SceneLaws ((castLaw J).map (sceneOf F))

/-- **Fans over the casts.** Y = Cast x (Bool -> Z), y = first part. For b the fan z_b is drawn from the conditional law of `Phi.law` given
`(zeta z).1 = (ringDisk r u b).1, F.2 b` (`condDistrib`; `IsWorld.law`: germ and tape independent, so the tapes are independent of y). q = (F.1, s, z),
E = `P1699.body Phi q ((r,u),p) (readIn p n)`. Law of (q,E): by `CastFacts.law` the fields are independent of record without loops, u, p, n, s, and the loops of
the record are `nst` of the fields (`CastFacts.loops`), so given the two disks with loops the fans are independent of (r,u): this is
`coreLaw x kappa` (use the equation for kappa; `P1699.roots_law`); then frame p by `redMarks`, and `readIn p` takes the free marks of r to those of
`recordOf` (`P49.resampledState_area`, `threeAreaMarks`): `embedK_push`. Reading: `coin` = `ReadsAt.coin` with `P1942.root_caller`; `germ`, `len`, `face` by
construction; `glued` by `P1699.glued_of_good`, with `Phi.rooted (z b) [] = ringDisk r u b` from `IsWorld.node`, `marks`, `P660.rooted_eq` and `loops`; maps in the
frame n = frame of the marks after frame p (`P49.normalizingMap_trans`). -/
def Gap7 : Prop := ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
  (Φ : FanSpace T Z) (ζ : Z → P1854.Seed) (w : P1854.IsWorld Φ ζ) (J : Measure CutRecord)
  (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)), IsRec J → IsSplit J F → CastFacts J F →
    ∀ (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)) [IsMarkovKernel κ], twoDisks ⊗ₘ κ = (rho J).map (fun x => (diskPair x,x)) →
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (μ : Measure Y) (q : Y → Core Z) (E : Y → EmbeddedPart) (y : Y → Cast),
        Measurable q ∧ Measurable E ∧ Measurable y ∧ μ.map y = castLaw J ∧
        μ.map (fun o => (q o,E o)) = coreLaw Φ ⊗ₘ embedK κ w.fan w.start ∧
        μ.map (fun o => (y o,P1854.tapesOf ζ (q o))) = (castLaw J).prod P1854.tapesLaw ∧
        ∀ᵐ o ∂μ, P1854.Reading Φ ζ (q o) (E o) (sceneOf F (y o))

/-- **From the records to the casts.** `castLaw J` draws (r,u) with the density `dens`, then p, n, s, then J' by the kernel of `drawn` (`P1942.face_kernel`, proved, for
`Framed v`; the off-trace clause by `P1699.third_off`, red mark by `red_lintegral`). So castLaw is `drawn J` with the density `dens` and the extra variables
u, p, s, which are drawn from kernels that read the SKELETON only (`redMarks` and `dens` do not read the loops: replace the loops by the empty collection,
`rfl`). Hence `law` from `IsSplit.law` by `lintegral` and Tonelli, `records` and with it `loops`, `reads` by absolute continuity. `prob`: `P1816.reweighted`
(positive length by `IsRec.good`), Markov kernels, `P1361.mixedLength_prob`. `seenKernel` is Markov by `P513.FieldCompanionExtension_of`
(`S02.CLE4SphereLaw`, `S10.P6_1`). No geometry. -/
def Gap8 : Prop := ∀ J F, IsRec J → IsSplit J F → CastFacts J F

/-! ### The kernel -/

/-- `P1816.embedding_mixed` for any records with `IsRec`, with the kernel kept. -/
theorem embedding_of (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) {J : Measure CutRecord} (hJ : IsRec J) {Ω Z : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) :
    ∃ (κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)) (_ : IsMarkovKernel κ), twoDisks ⊗ₘ κ = (rho J).map (fun x => (diskPair x,x)) ∧
      IsEmbedding Φ (embedK κ h h0) ∧ MixedShown ((coreLaw Φ ⊗ₘ embedK κ h h0).map Prod.snd) := by
  have sJ := hJ.sigma
  have hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1 := hJ.good.mono fun r hr => hr.2.valid.1.1
  obtain ⟨pρ, hρ, a1, a2⟩ := P1816.reweighted hJ.pairs hv
  let ρ := (J.prod P494.unif).withDensity dens
  have := P189.record_standard
  have hne : Nonempty (CutRecord × ℝ) := ρ.nonempty_of_neZero
  let κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ) := condDistrib id diskPair ρ
  have hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x) := by
    rw [← hρ]; exact compProd_map_condDistrib diskPair_measurable.aemeasurable aemeasurable_id
  have hg : ∀ᵐ r ∂J, PalmGood r.1 := hJ.good.mono fun r hr => hr.1
  have pu : IsProbabilityMeasure P494.unif := inferInstance
  have hg' : ∀ᵐ x ∂ρ, PalmGood x.1.1 := a1.ae_le (Measure.quasiMeasurePreserving_fst.ae hg)
  refine ⟨κ, inferInstance, hκ, ⟨inferInstance, embedK_glued hκ hg a1 h h0 hJ.good', ?_, ?_, ae_of_all _ fun q => embedK_marks κ h h0 q,
    embedK_even hκ hg a1 h h0⟩, ?_⟩
  · exact Measure.AbsolutelyContinuous.mk fun N hN h3 => (embedK_class hκ hg a1 a2 hJ.moved h h0 hN).2 h3
  · exact Measure.AbsolutelyContinuous.mk fun N hN h3 => (embedK_class hκ hg a1 a2 hJ.moved h h0 hN).1 h3
  · obtain ⟨ℓ, hℓ, -⟩ := exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)
    refine ⟨ℓ, hℓ, lengthMass * ENNReal.ofReal factor, fun B hB => ?_⟩
    have mf : Measurable (B.indicator (1 : MarkedTarget → ℝ≥0∞)) := measurable_one.indicator hB
    have mE : MeasurableSet {s : Core Z × EmbeddedPart | shown s.2 ∈ B} := (shown_measurable.comp measurable_snd) hB
    have mS : MeasurableSet {E | shown E ∈ B} := shown_measurable hB
    rw [Measure.map_apply measurable_snd mS, ← record_int mf hC h9 hJ.palm hv hJ.moved hJ.good' hℓ, ← core_shown hκ hg' h h0 mf]
    exact (lintegral_indicator_one mE).symm

/-! ### The scene on the sample space of the fans -/

/-- **All clauses of `IsReading`** from casts and fans on one sample space. -/
theorem reading_of {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}
    {Φ : FanSpace T Z} {ζ : Z → P1854.Seed} (w : P1854.IsWorld Φ ζ) {J : Measure CutRecord}
    {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)} (hp : IsProbabilityMeasure (castLaw J))
    (h5 : ∀ᵐ y ∂castLaw J, P1854.Shape (sceneOf F y)) (h6 : AEMeasurable (sceneOf F) (castLaw J))
    (h6' : SceneLaws ((castLaw J).map (sceneOf F))) {K : Kernel (Core Z) EmbeddedPart} (hK : IsEmbedding Φ K)
    {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {q : Y → Core Z} {E : Y → EmbeddedPart} {y : Y → Cast}
    (mq : Measurable q) (mE : Measurable E) (my : Measurable y) (e1 : μ.map y = castLaw J)
    (e2 : μ.map (fun o => (q o,E o)) = coreLaw Φ ⊗ₘ K)
    (e3 : μ.map (fun o => (y o,P1854.tapesOf ζ (q o))) = (castLaw J).prod P1854.tapesLaw)
    (hr : ∀ᵐ o ∂μ, P1854.Reading Φ ζ (q o) (E o) (sceneOf F (y o))) :
    ∃ S : Y → P1854.Scene, P1854.IsReading Φ ζ K μ q E S := by
  have := P189.record_standard
  obtain ⟨G, mk, hG⟩ := h6
  have ek : ∀ᵐ o ∂μ, sceneOf F (y o) = G (y o) := ae_of_ae_map my.aemeasurable (by rw [e1]; exact hG)
  have e0 : (castLaw J).map (sceneOf F) = (castLaw J).map (G) := Measure.map_congr hG
  have eS : μ.map (fun o => G (y o)) = (castLaw J).map (sceneOf F) := by
    rw [e0, ← e1, Measure.map_map mk my]; rfl
  have hr' : ∀ᵐ o ∂μ, P1854.Reading Φ ζ (q o) (E o) (G (y o)) := by
    filter_upwards [hr, ek] with o h1 h2; rwa [← h2]
  have mt : Measurable (P1854.tapesOf (Z := Z) ζ) := by
    have := w.seed
    unfold P1854.tapesOf; fun_prop
  refine ⟨fun o => G (y o), mq, mE, mk.comp my, e2, ?_, ?_, hr'⟩
  · rw [eS]
    refine ⟨h6'.prob, h6'.field, ?_, h6'.disks, h6'.free, h6'.turned, ?_⟩
    · have mf : Measurable P1854.Scene.face := measurable_fst.fst
      rw [← eS]; erw [Measure.map_map mf (mk.comp my)]
      have k : μ.map (P1854.Scene.face ∘ fun o => G (y o)) = (coreLaw Φ ⊗ₘ K).map (fun s => s.2.1) := by
        rw [← e2, Measure.map_map (by fun_prop) (mq.prodMk mE)]
        exact Measure.map_congr (hr'.mono fun o h => h.face.symm)
      exact (congrArg (· ≪ pairContinuumClass) k).mpr hK.small
    · rw [e0]
      refine P192.ae_map_push mk ?_
      filter_upwards [h5, hG] with v h1 h2; rwa [← h2]
  · rw [eS, e0]
    have mp : Measurable (Prod.map (G) id : Cast × P1854.Tapes → P1854.Scene × P1854.Tapes) := mk.prodMap measurable_id
    have k : μ.map (fun o => (G (y o),P1854.tapesOf ζ (q o))) = ((castLaw J).prod P1854.tapesLaw).map (Prod.map (G) id) := by
      rw [← e3]; exact (Measure.map_map mp (my.prodMk (mt.comp mq))).symm
    rw [k, ← Measure.map_prod_map _ _ mk measurable_id, Measure.map_id]

/-- **The plan.** -/
theorem Gap3_plan (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) (g1 : CriticalFK.P1942.Gap1) (g2 : CriticalFK.P1942.Gap2)
    (g3 : CriticalFK.P1942.Gap3) (g4 : CriticalFK.P1942.Gap4) (g5 : CriticalFK.P1942.Gap5) (g6 : CriticalFK.P1942.Gap6)
    (g7 : CriticalFK.P1942.Gap7) (g8 : CriticalFK.P1942.Gap8) : CriticalFK.P1854.Gap3 := by
  intro Ω Z i1 i2 i3 i4 T Φ ζ w
  obtain ⟨Q, hQ⟩ := g1
  have hN := g2 Q hQ
  obtain ⟨J, hJ, hl⟩ := g3 Q hQ hN
  obtain ⟨F, hF⟩ := g4 Q hQ hN J hJ hl
  have hc := g8 J F hJ hF
  obtain ⟨κ, iκ, hκ, hK, hm⟩ := embedding_of h9 hC hJ w.fan w.start
  obtain ⟨Y, j1, j2, μ, q, E, y, mq, mE, my, e1, e2, e3, hr⟩ := g7 Ω Z T Φ ζ w J F hJ hF hc κ hκ
  obtain ⟨m6, h6⟩ := g6 J F hJ hF hc
  obtain ⟨S, hS⟩ := reading_of w hc.prob (g5 J F hJ hc) m6 h6 hK mq mE my e1 e2 e3 hr
  exact ⟨_, hK, hm, Y, j1, j2, μ, q, E, S, hS⟩

end CriticalFK.P1942
#print axioms CriticalFK.P1942.Gap3_plan
