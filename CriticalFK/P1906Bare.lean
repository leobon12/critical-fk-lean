import CriticalFK.P1906Law
import CriticalFK.K15Unit

/-! P1906: `H23.unit_bare` with two pairs: `p` stands near the finite maps (only the laws of its sides are known), `w` has the exact law and the same tree. The marked sphere is drawn from `w`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S48 P1637 P534
open H23 (AreaExact FramedR)
open K15 (IsKernelOf)

/-- **One extraction of exact sizes without its marks.** -/
theorem side_bare (hF : I01.FiniteFanRealization) (hM : S48.FanMesh) (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw)
    (hfree : SourceFree) {Ω Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace Y] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) {m' : Z → List ℕ → ℕ → ℝ}
    (hm0 : ∀ z a i, 0 < m' z a i) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {law : Measure Y} {v : ℕ → Y → P660.Full} {p : Y → Core Z}
    {w : Y → Core Z}
    (hnear : NearSide Φ m' n law v p) (hw : Measurable w) (hμ : UnitCore Φ (law.map w)) (hden : AreaExact Φ (law.map w))
    (hsame : ∀ᵐ y ∂law, coreTree Φ (p y) = coreTree Φ (w y)) (hwm : AEMeasurable (coreTree Φ) (law.map w))
    {κ : Kernel (LoopDisk × LoopDisk) (S08.CutRecord × ℝ)} {J : Measure S08.CutRecord} (hκJ : IsKernelOf κ J)
    (hexp : K13.HasExploration ((law.map w ⊗ₘ P1699.embedK κ h h0).map fun s => (coreTree Φ s.1,s.2))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (x : RawSurfaceData Ω), UnitBare n x ∧ FramedR x := by
  obtain ⟨iκ, sJ, j₁, j₂, hgood, hJ, hr, hκ⟩ := id hκJ
  have hrec := hgood
  let ρ : Measure (S08.CutRecord × ℝ) := (J.prod P494.unif).withDensity P1816.dens
  obtain ⟨pρ, hρ, a1, a2⟩ : IsProbabilityMeasure ρ ∧ ρ.map P1699.diskPair = P1699.twoDisks ∧ ρ ≪ J.prod P494.unif ∧ J.prod P494.unif ≪ ρ :=
    P1816.reweighted j₂ (hgood.mono fun r hr => hr.2.valid.1.1)
  have := P189.record_standard
  have hg : ∀ᵐ r ∂J, P1699.PalmGood r.1 := hgood.mono fun r hr => hr.1
  let K : Kernel (Core Z) EmbeddedPart := P1699.embedK κ h h0
  have iK : IsMarkovKernel K := inferInstance
  -- the placement
  obtain ⟨e, H, hy, hgeom⟩ := placed_side hM h h0 hm0 hn hnear
  let R : P661.Raw Z Y := ⟨law, fun j => unitScale (n j), fun j y => (v j y).1, p, e, H⟩
  have hp : IsProbabilityMeasure R.law := hnear.prob
  have hq : Measurable R.q := hnear.limit
  have hμs : SideCore Φ (R.law.map R.q) := hnear.core
  have hs : ∀ j, 0 < R.scale j := fun j => unitScale_pos _
  have hsl : Tendsto R.scale atTop atTop := unitScale_tendsto.comp hn
  have hx' : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = exactPalmLaw (n j) (R.scale j) := fun j => ⟨(hnear.finite j).1.fst, (hnear.finite j).2⟩
  have hy' : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := hy.mono fun y a => ⟨a.1, a.2.2.2⟩
  obtain ⟨hN, hc, hga, hf, htree⟩ := side_tree hF h h0 hs hsl (fun j => (hx' j).1) hq hμs hy'
  have ht := P661.tree_measurable hN
  have hlab : PrimaryLabels (R.data Φ) := by
    filter_upwards [hy', hga, hc] with y h1 h2 h3 A using P661.labels_of h0 h1.2 h2 h3 A
  have hsrc : SourceClause (R.data Φ) := hfree Y (R.data Φ) n hp hn rfl hx' ht hlab fun _ _ => rfl
  have hext := side_primary hF hM h h0 hn rfl hp hx' hq hμs hy' hgeom hsrc
  -- the law of the pair with the new sphere
  let μ := R.law
  let L : Kernel Y EmbeddedPart := K.comap w hw
  have hne : Nonempty (Y × EmbeddedPart) := by
    obtain ⟨y⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure R.law
    obtain ⟨E⟩ : Nonempty EmbeddedPart := nonempty_of_isProbabilityMeasure (K (w y))
    exact ⟨(y,E)⟩
  let ν := twin μ L ht
  have hfst : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst, twin_fst μ L ht⟩
  have hsnd : MeasurePreserving Prod.snd ν (μ ⊗ₘ L) := ⟨measurable_snd, twin_snd μ L ht⟩
  have hpair : (μ ⊗ₘ L).map (fun u => (w u.1,u.2)) = μ.map w ⊗ₘ K :=
    P599.map_compProd_pull μ L K hw.aemeasurable (ae_of_all _ fun _ => rfl)
  have mpair : Measurable fun u : Y × EmbeddedPart => (w u.1,u.2) := (hw.comp measurable_fst).prodMk measurable_snd
  have hsf : MeasurePreserving (fun s : Y × (Y × EmbeddedPart) => s.2.1) ν μ :=
    ⟨measurable_snd.fst, by
      have a1 : (ν.map Prod.snd).map Prod.fst = μ := by rw [hsnd.map_eq]; exact Measure.fst_compProd μ L
      rwa [Measure.map_map measurable_fst measurable_snd] at a1⟩
  have hread : ∀ᵐ y ∂μ, ReadPair Φ (R.q y) := ae_of_ae_map hq.aemeasurable (hμs.read hM h)
  have hreadw : ∀ᵐ y ∂μ, ReadPair Φ (w y) := ae_of_ae_map hw.aemeasurable (hμ.read hM h)
  have hglued' : ∀ᵐ s ∂ν, Glued Φ (w s.2.1) s.2.2 := by
    have a1 : ∀ᵐ s ∂(μ.map w ⊗ₘ K), Glued Φ s.1 s.2 := unit_glued hκ hg a1 hμ h h0 hr
    rw [← hpair] at a1
    exact hsnd.quasiMeasurePreserving.ae (ae_of_ae_map mpair.aemeasurable a1)
  have htree1 : ∀ᵐ s ∂ν, R.tree Φ s.1 = coreTree Φ (R.q s.1) := hfst.quasiMeasurePreserving.ae htree
  have htree2 : ∀ᵐ s ∂ν, R.tree Φ s.2.1 = coreTree Φ (w s.2.1) := by
    filter_upwards [hsf.quasiMeasurePreserving.ae htree, hsf.quasiMeasurePreserving.ae hsame] with s b1 b2 using b1.trans b2
  have hread1 : ∀ᵐ s ∂ν, ReadPair Φ (R.q s.1) := hfst.quasiMeasurePreserving.ae hread
  have hread2 : ∀ᵐ s ∂ν, ReadPair Φ (w s.2.1) := hsf.quasiMeasurePreserving.ae hreadw
  have hy1 : ∀ᵐ s ∂ν, 0 < (R.q s.1).2.1 ∧ Welded Φ (R.q s.1).2 (R.e s.1) ∧ Upright (R.e s.1) ∧ P661.Placed Φ R s.1 :=
    hfst.quasiMeasurePreserving.ae hy
  have hglued : ∀ᵐ s ∂ν, Glued Φ (R.q s.1) s.2.2 := by
    filter_upwards [twin_same μ L ht, htree1, htree2, hread1, hread2, hy1, hglued'] with s b1 b2 b3 b4 b5 b6 b7
    exact read_glued h0 b4 b5 (by rw [← b2, ← b3, b1]) ⟨_, b6.2.1, b6.2.2.1⟩ b7
  have hgood : ∀ᵐ s ∂ν, ∀ side, P660.GoodFan Φ ((R.q s.1).2.2 side) :=
    hfst.quasiMeasurePreserving.ae (side_raw hq hμs h (P660.goodFan_ae h))
  have harea : ∀ᵐ s ∂ν, (w s.2.1).2.1 ^ 2 * ((P1699.rootsOf Φ (w s.2.1)).1.totalArea + (P1699.rootsOf Φ (w s.2.1)).2.totalArea) = 1 :=
    hsf.quasiMeasurePreserving.ae (ae_of_ae_map hw.aemeasurable hμ.area)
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
  have hsph : ν.map x.sphere = (μ.map w ⊗ₘ K).map fun s => s.2.1.1 := by
    have a1 : ν.map (fun s => s.2.2.1.1) = (μ ⊗ₘ L).map fun w => w.2.1.1 :=
      P599.map_pull hsnd (measurable_snd.fst.fst).aemeasurable
    refine a1.trans ?_
    rw [← hpair, Measure.map_map (measurable_snd.fst.fst) mpair]; rfl
  have hinput : ν.map (surfaceInput x) = (μ ⊗ₘ L).map fun w => (R.tree Φ w.1,w.2) := by
    have m1 : Measurable fun v : S12.PrimaryInput × (Y × EmbeddedPart) => (v.1,v.2.2) := measurable_fst.prodMk measurable_snd.snd
    have a1 := congrArg (Measure.map fun v : S12.PrimaryInput × (Y × EmbeddedPart) => (v.1,v.2.2)) (twin_read μ L ht)
    have mw : Measurable fun w : Y × EmbeddedPart => (R.tree Φ w.1,w) := (ht.comp measurable_fst).prodMk measurable_id
    rw [Measure.map_map m1 (read_measurable ht), Measure.map_map m1 mw] at a1
    refine (Measure.map_congr ?_).trans a1
    filter_upwards [hEx] with s a2
    exact Prod.ext rfl a2
  have hexp1 : K13.HasExploration (ν.map (surfaceInput x)) := by
    have ht' : ∀ᵐ y ∂μ, R.tree Φ y = coreTree Φ (w y) := by filter_upwards [htree, hsame] with y b1 b2 using b1.trans b2
    rw [hinput, K15.drawn_law μ K hw (t := R.tree Φ) (f := coreTree Φ) hwm ht']
    exact hexp
  refine ⟨Y × (Y × EmbeddedPart), inferInstance, inferInstance, x, ?_, ?_⟩
  swap
  · have hq2 : ν.map (fun s => w s.2.1) = μ.map w := P599.map_pull hsf hw.aemeasurable
    have mt : Measurable fun u : Y × EmbeddedPart => (w u.1, u.2.1.1) := (hw.comp measurable_fst).prodMk measurable_snd.fst.fst
    let k : Kernel S12.PrimaryInput (Core Z × S09.SphereMarked) := (redrawn μ L (R.tree Φ)).map fun u => (w u.1, u.2.1.1)
    have ik : IsMarkovKernel k := Kernel.IsMarkovKernel.map _ mt
    refine ⟨Ω, Z, inferInstance, inferInstance, inferInstance, inferInstance, T, Φ, fun s => w s.2.1, κ, k,
      P1699.rootsOf_measurable h h0, h, h0, hw.comp measurable_snd.fst, ?_, ?_, ?_,
      ⟨inferInstance, J, sJ, j₁, j₂, hrec, hJ, hκ⟩, ik, ?_, ?_⟩
    · rw [hxlaw, hq2]; exact hμ
    · rw [hxlaw, hq2]; exact hden
    · filter_upwards [twin_same μ L ht, htree2] with s b1 b2
      exact b1.trans b2
    · rw [hxlaw, hq2, ← embedK_sphere κ h h0]
      have c1 : ν.map (fun s => (w s.2.1, s.2.2.1.1)) = (μ ⊗ₘ L).map fun u => (w u.1, u.2.1.1) := P599.map_pull hsnd mt.aemeasurable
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
      have b2 : k.comap (R.tree Φ) ht = ((redrawn μ L (R.tree Φ)).comap (R.tree Φ) ht).map fun u => (w u.1, u.2.1.1) := by
        ext1 y
        rw [Kernel.comap_apply, Kernel.map_apply _ mt, Kernel.map_apply _ mt, Kernel.comap_apply]
      have mm : Measurable fun s : Y × (Core Z × S09.SphereMarked) => (n' s.1, s.2) := (hn'.comp measurable_fst).prodMk measurable_snd
      rw [b2, Measure.compProd_map mt]
      exact (Measure.map_map mm (measurable_id.prodMap mt)).symm
  refine ⟨hprim, fun a => ?_, (sources_measurable h hq).comp measurable_fst, measurable_snd.snd.fst.fst, measurable_snd.snd.fst.snd,
    ?_, ?_, ?_, ?_, hexp1, ?_, ?_, ?_⟩
  · exact measurable_iff_comap_le.1 ((pastRead_measurable ht a).comp measurable_fst)
  · filter_upwards [hglued', harea] with s b1 b2 using unit_height h0 b2 b1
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
    have a0 : ∀ᵐ y ∂μ, FreeMarks (L y) := ae_of_all _ fun y => P1699.embedK_marks κ h h0 (w y)
    exact freeMarks_congr (Eventually.of_forall fun s => rfl) hEx.symm (twin_marks μ L ht a0 hn')
  · have hcore : SideCore Φ (x.primary.law.map fun s => R.q s.1) := by
      have : ν.map (fun s => R.q s.1) = μ.map R.q := P599.map_pull hfst hq.aemeasurable
      rw [hxlaw, this]; exact hμs
    refine side_spatial hM h h0 (x := x) (q := fun s => R.q s.1) (e := fun s => (pick Φ R s).1) hprim (hq.comp measurable_fst) hcore ?_
    filter_upwards [hgood, hpick, hy1, hEx] with s a1 a2 a3 a4
    refine ⟨a3.1, a2.1, a2.2.1, ?_, by rw [a4]; exact a2.2.2.1⟩
    obtain ⟨b1, b2, b3⟩ := a3.2.2.2
    have a5 : P661.Placed Φ (readRaw R ν) s := ⟨b1, b2, b3⟩
    exact placed_shift a5 (pick Φ R s).2 rfl rfl rfl (fun side w => (a2.2.2.2 side w).symm) (fun j => HEq.rfl)
      fun side => (a1 side).2.2
  · filter_upwards [htree1, hfst.quasiMeasurePreserving.ae (side_raw hq hμs h (P1456.whole_ae h))] with s b1 b2
    exact P1456.treeLim_conserves (q := R.q s.1) b2 fun A => congrFun b1 A

end CriticalFK.P1906
#print axioms CriticalFK.P1906.side_bare
