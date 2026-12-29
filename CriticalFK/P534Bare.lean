import CriticalFK.P534Determine
import CriticalFK.P534Spatial
import CriticalFK.P534Frame
import CriticalFK.P1637Bare
import CriticalFK.P1456Mass

/-! P534: **an extraction of exact sizes before its marks are placed**, from a near sequence of exact pairs (after `P1637.bare_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open I01 S48 P1637

/-- Freshness of the sources in the limit of exact maps, for every experiment whose labels converge. -/
def SourceFree : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : PrimaryData Ω) (n : ℕ → ℕ), IsProbabilityMeasure x.law → Tendsto n atTop atTop →
    x.scale = unitScale ∘ n → (∀ j, Measurable (x.finite j) ∧ x.law.map (x.finite j) = exactPalmLaw (n j) (x.scale j)) →
    Measurable (fun ω => (x.limit ω).tree) → PrimaryLabels x →
    (∀ ω a, (x.limit ω).inherited a = P661.inheritedOf ((x.limit ω).tree a)) → SourceClause x

/-- `P1637.Bare` for exact sizes: the total area is one, so the height is 0. -/
structure UnitBare {Ω : Type} [MeasurableSpace Ω] (n : ℕ → ℕ) (x : RawSurfaceData Ω) : Prop where
  primary : IsUnitPrimaryExtraction n x.primary
  past : ∀ a, primaryPast x.primary a ≤ ‹MeasurableSpace Ω›
  sources : Measurable fun ω => (x.primary.limit ω).sources
  sphere : Measurable x.sphere
  height : Measurable x.height
  flat : ∀ᵐ ω ∂x.primary.law, x.height ω = 0
  small : x.primary.law.map x.sphere ≪ S09.sphereMarkedLaw.restrict {z | z.2.2 = false}
  large : S09.sphereMarkedLaw.restrict {z | z.2.2 = false} ≪ x.primary.law.map x.sphere
  neutral : IsNeutralEmbedding x
  explored : K13.HasExploration (x.primary.law.map (surfaceInput x))
  marks : FreeMarksGiven x.primary.law (mapsRead x) (embeddedPart x)
  spatial : ∀ᵐ ω ∂x.primary.law, BareSpatial x ω
  whole : ∀ᵐ ω ∂x.primary.law, P1456.Conserves (x.primary.limit ω).tree

theorem unit_shift {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {H : Ω → ST1.Sphere ≃ₜ ST1.Sphere} {n : ℕ → ℕ}
    (h : IsUnitPrimaryExtraction n p) : IsUnitPrimaryExtraction n (shifted p H) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, mesh_shift h6, joint_shift h7, cells_shift h8, h9, exploration_shift h10, fill_shift h11, h12, cauchy_shift h13⟩

theorem unit_pull {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (p : PrimaryData Ω) {μ : Measure Ω'} {ψ : Ω' → Ω} {n : ℕ → ℕ}
    (hψ : MeasurePreserving ψ μ p.law) (hpast : ∀ a, primaryPast p a ≤ ‹MeasurableSpace Ω›)
    (hsrc : Measurable fun ω => (p.limit ω).sources) (h : IsUnitPrimaryExtraction n p) : IsUnitPrimaryExtraction n (P599.pullData p μ ψ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have ha := hψ.quasiMeasurePreserving
  have h7' : PrimaryCellComparison (P599.pullData p μ ψ) := by
    unfold PrimaryCellComparison
    simp only [P599.cell_pull]
    exact ha.ae h7
  refine ⟨h0, h1, fun j => ⟨(h2 j).1.comp hψ.measurable, (P599.map_pull hψ (h2 j).1.aemeasurable).trans (h2 j).2⟩, P599.pull_D7_1 p hψ hpast hsrc h3,
    ⟨ha.ae h4.1, ?_⟩, ha.ae h5, P599.pull_joint p hψ h6, h7', ha.ae h8, ha.ae h9, ha.ae h10, ha.ae h11, fun k => ha.ae (h12 k)⟩
  obtain ⟨rd, hrd, hr⟩ := h4.2
  exact ⟨rd, hrd, ha.ae hr⟩

/-- **One extraction of exact sizes without its marks**, if its input law has the exploration (K13). Superseded by `P1906.side_bare`, which proves this clause from `K15.UnitRealizedSome`. -/
theorem unit_bare (hF : I01.FiniteFanRealization) (hM : S48.FanMesh) (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw)
    (hfree : SourceFree) {Ω Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace Y] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) {m' : Z → List ℕ → ℕ → ℝ}
    (hm0 : ∀ z a i, 0 < m' z a i) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {law : Measure Y} {v : ℕ → Y → P660.Full} {p : Y → Core Z}
    (hnear : NearSequence Φ m' n law v p) (hden : AreaDensity Φ (law.map p)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (x : RawSurfaceData Ω),
      (K13.HasExploration (x.primary.law.map (surfaceInput x)) → UnitBare n x) ∧ Framed x := by
  obtain ⟨J, sJ, j₁, j₂, hgood, hJ, hr⟩ := P1699.records h9 hL hC
  obtain ⟨ρ, pρ, hρ, a1, a2⟩ := P1699.reweighted j₂ (hgood.mono fun r hr => hr.2.valid.1.1)
  have := P189.record_standard
  have hne : Nonempty (S08.CutRecord × ℝ) := ρ.nonempty_of_neZero
  let κ : Kernel (LoopDisk × LoopDisk) (S08.CutRecord × ℝ) := condDistrib id P1699.diskPair ρ
  have hκ : P1699.twoDisks ⊗ₘ κ = ρ.map fun x => (P1699.diskPair x, x) := by
    rw [← hρ]; exact compProd_map_condDistrib P1699.diskPair_measurable.aemeasurable aemeasurable_id
  have hg : ∀ᵐ r ∂J, P1699.PalmGood r.1 := hgood.mono fun r hr => hr.1
  let K : Kernel (Core Z) EmbeddedPart := P1699.embedK κ h h0
  have iK : IsMarkovKernel K := inferInstance
  -- the placement
  obtain ⟨e, H, hy, hgeom⟩ := placed_unit hM h h0 hm0 hn hnear
  let R : P661.Raw Z Y := ⟨law, fun j => unitScale (n j), fun j y => (v j y).1, p, e, H⟩
  have hp : IsProbabilityMeasure R.law := hnear.prob
  have hq : Measurable R.q := hnear.limit
  have hμ : UnitCore Φ (R.law.map R.q) := hnear.core
  have hs : ∀ j, 0 < R.scale j := fun j => unitScale_pos _
  have hsl : Tendsto R.scale atTop atTop := unitScale_tendsto.comp hn
  have hx' : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = exactPalmLaw (n j) (R.scale j) := fun j => ⟨(hnear.finite j).1.fst, (hnear.finite j).2⟩
  have hy' : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := hy.mono fun y a => ⟨a.1, a.2.2.2⟩
  obtain ⟨hN, hc, hga, hf, htree⟩ := unit_tree hF h h0 hs hsl (fun j => (hx' j).1) hq hμ hy'
  have ht := P661.tree_measurable hN
  have hlab : PrimaryLabels (R.data Φ) := by
    filter_upwards [hy', hga, hc] with y h1 h2 h3 A using P661.labels_of h0 h1.2 h2 h3 A
  have hsrc : SourceClause (R.data Φ) := hfree Y (R.data Φ) n hp hn rfl hx' ht hlab fun _ _ => rfl
  have hext := unit_primary hF hM h h0 hn rfl hp hx' hq hμ hy' hgeom hsrc
  -- the law of the pair with the new sphere
  let μ := R.law
  let L : Kernel Y EmbeddedPart := K.comap R.q hq
  have hne : Nonempty (Y × EmbeddedPart) := by
    obtain ⟨y⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure R.law
    obtain ⟨E⟩ : Nonempty EmbeddedPart := nonempty_of_isProbabilityMeasure (K (R.q y))
    exact ⟨(y,E)⟩
  let ν := twin μ L ht
  have hfst : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst, twin_fst μ L ht⟩
  have hsnd : MeasurePreserving Prod.snd ν (μ ⊗ₘ L) := ⟨measurable_snd, twin_snd μ L ht⟩
  have hpair : (μ ⊗ₘ L).map (fun w => (R.q w.1,w.2)) = μ.map R.q ⊗ₘ K :=
    P599.map_compProd_pull μ L K hq.aemeasurable (ae_of_all _ fun _ => rfl)
  have mpair : Measurable fun w : Y × EmbeddedPart => (R.q w.1,w.2) := (hq.comp measurable_fst).prodMk measurable_snd
  have hsf : MeasurePreserving (fun s : Y × (Y × EmbeddedPart) => s.2.1) ν μ :=
    ⟨measurable_snd.fst, by
      have a1 : (ν.map Prod.snd).map Prod.fst = μ := by rw [hsnd.map_eq]; exact Measure.fst_compProd μ L
      rwa [Measure.map_map measurable_fst measurable_snd] at a1⟩
  have hread : ∀ᵐ y ∂μ, ReadPair Φ (R.q y) := ae_of_ae_map hq.aemeasurable (hμ.read hM h)
  have hglued' : ∀ᵐ s ∂ν, Glued Φ (R.q s.2.1) s.2.2 := by
    have a1 : ∀ᵐ s ∂(μ.map R.q ⊗ₘ K), Glued Φ s.1 s.2 := unit_glued hκ hg a1 hμ h h0 hr
    rw [← hpair] at a1
    exact hsnd.quasiMeasurePreserving.ae (ae_of_ae_map mpair.aemeasurable a1)
  have htree1 : ∀ᵐ s ∂ν, R.tree Φ s.1 = coreTree Φ (R.q s.1) := hfst.quasiMeasurePreserving.ae htree
  have htree2 : ∀ᵐ s ∂ν, R.tree Φ s.2.1 = coreTree Φ (R.q s.2.1) := hsf.quasiMeasurePreserving.ae htree
  have hread1 : ∀ᵐ s ∂ν, ReadPair Φ (R.q s.1) := hfst.quasiMeasurePreserving.ae hread
  have hread2 : ∀ᵐ s ∂ν, ReadPair Φ (R.q s.2.1) := hsf.quasiMeasurePreserving.ae hread
  have hy1 : ∀ᵐ s ∂ν, 0 < (R.q s.1).2.1 ∧ Welded Φ (R.q s.1).2 (R.e s.1) ∧ Upright (R.e s.1) ∧ P661.Placed Φ R s.1 :=
    hfst.quasiMeasurePreserving.ae hy
  have hglued : ∀ᵐ s ∂ν, Glued Φ (R.q s.1) s.2.2 := by
    filter_upwards [twin_same μ L ht, htree1, htree2, hread1, hread2, hy1, hglued'] with s b1 b2 b3 b4 b5 b6 b7
    exact read_glued h0 b4 b5 (by rw [← b2, ← b3, b1]) ⟨_, b6.2.1, b6.2.2.1⟩ b7
  have hgood : ∀ᵐ s ∂ν, ∀ side, P660.GoodFan Φ ((R.q s.1).2.2 side) :=
    hfst.quasiMeasurePreserving.ae (raw_side hq hμ h (P660.goodFan_ae h))
  have harea : ∀ᵐ s ∂ν, (R.q s.1).2.1 ^ 2 * ((P1699.rootsOf Φ (R.q s.1)).1.totalArea + (P1699.rootsOf Φ (R.q s.1)).2.totalArea) = 1 :=
    hfst.quasiMeasurePreserving.ae (ae_of_ae_map hq.aemeasurable hμ.area)
  have hpick : ∀ᵐ s ∂ν, Choice Φ R s (pick Φ R s) := by
    filter_upwards [hglued, hgood, hy1] with s ⟨e, a1, a2, a3⟩ a4 a5
    obtain ⟨H, hH⟩ := weld_homeo h0 (fun side => (a4 side).1) a5.2.1 a1
    exact pick_spec Φ R ⟨(e,H), a1, a2, a3, hH⟩
  let x := bareData Φ R ν
  have hEx : embeddedPart x =ᵐ[ν] fun s => s.2.2 := by
    filter_upwards [hgood, hpick] with s a1 a2 using embedded_eq (fun side => (a1 side).2.2) a2
  have hxlaw : x.primary.law = ν := rfl
  have hprim : IsUnitPrimaryExtraction n x.primary :=
    unit_shift (unit_pull (R.data Φ) hfst (past_le ht) (sources_measurable h hq) hext)
  have hsph : ν.map x.sphere = (μ.map R.q ⊗ₘ K).map fun s => s.2.1.1 := by
    have a1 : ν.map (fun s => s.2.2.1.1) = (μ ⊗ₘ L).map fun w => w.2.1.1 :=
      P599.map_pull hsnd (measurable_snd.fst.fst).aemeasurable
    refine a1.trans ?_
    rw [← hpair, Measure.map_map (measurable_snd.fst.fst) mpair]; rfl
  refine ⟨Y × (Y × EmbeddedPart), inferInstance, inferInstance, x, fun hexp => ?_, ?_⟩
  swap
  · have hq2 : ν.map (fun s => R.q s.2.1) = μ.map R.q := P599.map_pull hsf hq.aemeasurable
    have mt : Measurable fun w : Y × EmbeddedPart => (R.q w.1, w.2.1.1) := (hq.comp measurable_fst).prodMk measurable_snd.fst.fst
    let k : Kernel S12.PrimaryInput (Core Z × S09.SphereMarked) := (redrawn μ L (R.tree Φ)).map fun w => (R.q w.1, w.2.1.1)
    have ik : IsMarkovKernel k := Kernel.IsMarkovKernel.map _ mt
    refine ⟨Ω, Z, inferInstance, inferInstance, inferInstance, inferInstance, T, Φ, fun s => R.q s.2.1, (P1699.allK κ).map drawnSphere, k,
      P1699.rootsOf_measurable h h0, h, h0, hq.comp measurable_snd.fst, ?_, ?_, ?_, ?_, Kernel.IsMarkovKernel.map _ drawnSphere_measurable, ik, ?_, ?_⟩
    · rw [hxlaw, hq2]; exact hμ
    · rw [hxlaw, hq2]; exact hden
    · filter_upwards [twin_same μ L ht, htree2] with s b1 b2
      exact b1.trans b2
    · filter_upwards [hglued', hEx] with s b1 b2
      rw [b2]; exact b1
    · rw [hxlaw, hq2, ← embedK_sphere κ h h0]
      have c1 : ν.map (fun s => (R.q s.2.1, s.2.2.1.1)) = (μ ⊗ₘ L).map fun w => (R.q w.1, w.2.1.1) := P599.map_pull hsnd mt.aemeasurable
      refine c1.trans ?_
      have c2 : Measurable fun w : Core Z × EmbeddedPart => (w.1, w.2.1.1) := measurable_fst.prodMk measurable_snd.fst.fst
      rw [Measure.compProd_map (measurable_fst.fst : Measurable fun E : EmbeddedPart => E.1.1), ← hpair, Measure.map_map _ mpair]
      · rfl
      · exact c2
    · let n' : Y → S12.PrimaryInput × (ℕ → UnmarkedSample) := fun y => (R.tree Φ y,fun j => forgetMarks (R.x j y))
      have hn' : Measurable n' := ht.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (hx' j).1)
      have a2 : ν.map (neutralPast x) = μ.map n' := P599.map_pull hfst hn'.aemeasurable
      rw [hxlaw, a2]
      have b1 := P599.map_compProd_pull μ (k.comap (R.tree Φ) ht) (k.comap Prod.fst measurable_fst) hn'.aemeasurable (ae_of_all _ fun y => rfl)
      rw [← b1]
      have b2 : k.comap (R.tree Φ) ht = ((redrawn μ L (R.tree Φ)).comap (R.tree Φ) ht).map fun w => (R.q w.1, w.2.1.1) := by
        ext1 y
        rw [Kernel.comap_apply, Kernel.map_apply _ mt, Kernel.map_apply _ mt, Kernel.comap_apply]
      have mm : Measurable fun s : Y × (Core Z × S09.SphereMarked) => (n' s.1, s.2) := (hn'.comp measurable_fst).prodMk measurable_snd
      rw [b2, Measure.compProd_map mt]
      exact (Measure.map_map mm (measurable_id.prodMap mt)).symm
  refine ⟨hprim, fun a => ?_, (sources_measurable h hq).comp measurable_fst, measurable_snd.snd.fst.fst, measurable_snd.snd.fst.snd,
    ?_, ?_, ?_, ?_, hexp, ?_, ?_, ?_⟩
  · exact measurable_iff_comap_le.1 ((pastRead_measurable ht a).comp measurable_fst)
  · filter_upwards [hglued, harea] with s b1 b2 using unit_height h0 b2 b1
  · rw [hxlaw, hsph]
    exact Measure.AbsolutelyContinuous.mk fun N hN h3 => (unit_class hκ hg a1 a2 hJ hμ h h0 hN).2 h3
  · rw [hxlaw, hsph]
    exact Measure.AbsolutelyContinuous.mk fun N hN h3 => (unit_class hκ hg a1 a2 hJ hμ h h0 hN).1 h3
  · let n' : Y → S12.PrimaryInput × (ℕ → UnmarkedSample) := fun y => (R.tree Φ y,fun j => forgetMarks (R.x j y))
    have hn' : Measurable n' := ht.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (hx' j).1)
    refine ⟨fresh μ L (R.tree Φ), inferInstance, ?_⟩
    have a1 := twin_neutral μ L ht hn' fun _ => rfl
    have a2 : ν.map (neutralPast x) = μ.map n' := P599.map_pull hfst hn'.aemeasurable
    have a3 : ν.map (fun s => (neutralPast x s,embeddedPart x s)) = ν.map fun s => (n' s.1,s.2.2) :=
      Measure.map_congr (hEx.mono fun s hs => Prod.ext rfl hs)
    rw [hxlaw, a2, a3]; exact a1
  · let n' : Y → S12.PrimaryInput × (ℕ → PalmSample) := fun y => (R.tree Φ y,fun j => R.x j y)
    have hn' : Measurable n' := ht.prodMk (measurable_pi_iff.2 fun j => (hx' j).1)
    have a0 : ∀ᵐ y ∂μ, FreeMarks (L y) := ae_of_all _ fun y => P1699.embedK_marks κ h h0 (R.q y)
    exact freeMarks_congr (Eventually.of_forall fun s => rfl) hEx.symm (twin_marks μ L ht a0 hn')
  · have hcore : UnitCore Φ (x.primary.law.map fun s => R.q s.1) := by
      have : ν.map (fun s => R.q s.1) = μ.map R.q := P599.map_pull hfst hq.aemeasurable
      rw [hxlaw, this]; exact hμ
    refine unit_spatial hM h h0 (x := x) (q := fun s => R.q s.1) (e := fun s => (pick Φ R s).1) hprim (hq.comp measurable_fst) hcore ?_
    filter_upwards [hgood, hpick, hy1, hEx] with s a1 a2 a3 a4
    refine ⟨a3.1, a2.1, a2.2.1, ?_, by rw [a4]; exact a2.2.2.1⟩
    obtain ⟨b1, b2, b3⟩ := a3.2.2.2
    have a5 : P661.Placed Φ (readRaw R ν) s := ⟨b1, b2, b3⟩
    exact placed_shift a5 (pick Φ R s).2 rfl rfl rfl (fun side w => (a2.2.2.2 side w).symm) (fun j => HEq.rfl)
      fun side => (a1 side).2.2
  · filter_upwards [htree1, hfst.quasiMeasurePreserving.ae (raw_side hq hμ h (P1456.whole_ae h))] with s b1 b2
    exact P1456.treeLim_conserves (q := R.q s.1) b2 fun A => congrFun b1 A

end CriticalFK.P534
#print axioms CriticalFK.P534.unit_bare
