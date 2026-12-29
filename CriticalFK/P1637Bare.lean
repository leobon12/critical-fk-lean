import CriticalFK.P1637Pair
import CriticalFK.P1637Carry
import CriticalFK.P1637Marks
import CriticalFK.P1637Frame
import CriticalFK.P538NeutralContract
import CriticalFK.I01StatementsCoupling
import CriticalFK.K15Clause
import CriticalFK.K15Realized

/-! P1637: **the extraction before its marks are placed**: from the placement of the pair along all sizes, the embedding drawn from
the tree, and the two facts on the glued sphere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1637
open I01 S48

instance embedded_standard : StandardBorelSpace EmbeddedPart := by
  have h2 : StandardBorelSpace S09.SphereMarked := inferInstance
  have h3 : StandardBorelSpace Placements := inferInstance
  infer_instance

theorem freeMarks_congr {W S : Type} [MeasurableSpace W] [MeasurableSpace S] {μ : Measure W} {n n' : W → S} {E E' : W → EmbeddedPart}
    (hn : n =ᵐ[μ] n') (hE : E =ᵐ[μ] E') (h : FreeMarksGiven μ n E) : FreeMarksGiven μ n' E' := by
  intro C A B hC hA hB
  have e1 : ({ω | n' ω ∈ C ∧ erase (E' ω) ∈ A ∧ marksOf (E' ω) ∈ B} : Set W) =ᵐ[μ] {ω | n ω ∈ C ∧ erase (E ω) ∈ A ∧ marksOf (E ω) ∈ B} := by
    filter_upwards [hn, hE] with ω h1 h2
    exact propext (by change (n' ω ∈ C ∧ erase (E' ω) ∈ A ∧ marksOf (E' ω) ∈ B) ↔ (n ω ∈ C ∧ erase (E ω) ∈ A ∧ marksOf (E ω) ∈ B); rw [h1, h2])
  have e2 : ({ω | n' ω ∈ C ∧ erase (E' ω) ∈ A} : Set W) =ᵐ[μ] {ω | n ω ∈ C ∧ erase (E ω) ∈ A} := by
    filter_upwards [hn, hE] with ω h1 h2
    exact propext (by change (n' ω ∈ C ∧ erase (E' ω) ∈ A) ↔ (n ω ∈ C ∧ erase (E ω) ∈ A); rw [h1, h2])
  rw [measure_congr e1, setLIntegral_congr e2, h C A B hC hA hB]
  exact lintegral_congr_ae (ae_restrict_of_ae (hE.mono fun ω h1 => by simp only [h1]))

section one
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω} (Φ : FanSpace T Z)
  (R : P661.Raw Z Y)

/-- A weld to which E fits, with the homeomorphism from the given weld. -/
def Choice (s : Y × (Y × EmbeddedPart)) (v : (Bool → S08.SphereClosureMap) × (ST1.Sphere ≃ₜ ST1.Sphere)) : Prop :=
  Welded Φ (R.q s.1).2 v.1 ∧ Upright v.1 ∧ Fits Φ (R.q s.1).2 v.1 s.2.2 ∧ ∀ side w, v.2 (R.e s.1 side w) = v.1 side w

def pick (s : Y × (Y × EmbeddedPart)) : (Bool → S08.SphereClosureMap) × (ST1.Sphere ≃ₜ ST1.Sphere) :=
  if h : ∃ v, Choice Φ R s v then h.choose else (R.e s.1,Homeomorph.refl _)

theorem pick_spec {s : Y × (Y × EmbeddedPart)} (h : ∃ v, Choice Φ R s v) : Choice Φ R s (pick Φ R s) := by
  unfold pick; rw [dite_eq_left h]; exact h.choose_spec

/-- The extraction of the fans, read at s.1, moved to the sphere s.2.2. -/
def bareData (ν : Measure (Y × (Y × EmbeddedPart))) : RawSurfaceData (Y × (Y × EmbeddedPart)) where
  primary := shifted (P599.pullData (R.data Φ) ν Prod.fst) fun s => (pick Φ R s).2
  sphere s := s.2.2.1.1
  height s := s.2.2.1.2

/-- The placement data read at s.1. -/
def readRaw (ν : Measure (Y × (Y × EmbeddedPart))) : P661.Raw Z (Y × (Y × EmbeddedPart)) :=
  ⟨ν,R.scale,fun j s => R.x j s.1,fun s => R.q s.1,fun s => R.e s.1,fun s j => R.H s.1 j⟩

variable {Φ R}

theorem embedded_eq {ν : Measure (Y × (Y × EmbeddedPart))} {s : Y × (Y × EmbeddedPart)}
    (hv : ∀ side a, MapsTo (Φ.view ((R.q s.1).2.2 side) a) (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (h : Choice Φ R s (pick Φ R s)) : embeddedPart (bareData Φ R ν) s = s.2.2 := by
  obtain ⟨-, -, h3, h4⟩ := h
  refine Prod.ext rfl (funext fun A => funext fun i => ?_)
  rw [h3.cells A i]
  have e : ((bareData Φ R ν).primary.limit s).cell A = gluedCell Φ (R.q s.1).2 (pick Φ R s).1 A := by
    change (pick Φ R s).2 '' (S08.closureExtension (R.e s.1 (P661.sideOf A).1) '' (Φ.view ((R.q s.1).2.2 (P661.sideOf A).1)
      (P661.sideOf A).2 '' Metric.closedBall 0 1)) = _
    unfold gluedCell
    rw [image_image]
    refine image_congr fun u hu => ?_
    obtain ⟨w, hw, rfl⟩ := hu
    have h5 := hv (P661.sideOf A).1 (P661.sideOf A).2 hw
    rw [ext_apply _ h5, ext_apply _ h5]
    exact h4 _ _
  change decide (((bareData Φ R ν).primary.limit s).cell A ∩ ballUnion i).Nonempty = _
  simp only [e]

end one

/-- The tree of a pair of fans is a random variable up to a null set (`P1854.tree_meas`, which stands above this file). -/
def TreeMeas : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → AEMeasurable (coreTree Φ) (coreLaw Φ)

/-- **One extraction along the sizes P without its marks**, from three of the pieces. Tree space, fans and embedding are those of `H18.RealizedExists`: the input law must have the
exploration (K13), and this does not hold for every embedding. -/
theorem bare_of (hR : H18.RealizedExists) (htm : TreeMeas) (hF : I01.FiniteFanRealization) (hM : S48.FanMesh) (hm : MosaicLimitsExist)
    (h1 : PlacedAll) (h3 : TreeDetermines) (h4 : SpatialFromPlaced) {P : ℕ → ℝ} (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (x : RawSurfaceData Ω), Bare x ∧ x.primary.scale = P ∧
      (EvenRed (x.primary.law.map (surfaceInput x)) ∧ P1816.MixedPair (x.primary.law.map (surfaceInput x))) := by
  obtain ⟨Ω, Z, i1, i2, i3, i4, T, Φ, K, -, h, h0, hK, hX, hE⟩ := hR
  have iK := hK.markov
  obtain ⟨Y, i5, i6, R, hp, hsc, hx, hq, hl, hy, hgeom⟩ := h1 Ω Z T Φ h h0 P hP hPl
  have hs : ∀ j, 0 < R.scale j := fun j => by rw [hsc]; exact hP j
  have hsl : Tendsto R.scale atTop atTop := by rw [hsc]; exact hPl
  have hx' : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = pairLaw (R.scale j) := fun j => by rw [hsc]; exact hx j
  have hy' : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := hy.mono fun y a => ⟨a.1, a.2.2.2⟩
  obtain ⟨ht, htree⟩ := tree_facts hF h h0 hs hsl (fun j => (hx' j).1) hq hl hy'
  have hext := P661.extraction_of hF hM P661.fanNodes h h0 hp hs hsl hx' hq hl hy' hgeom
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
  have hpair : (μ ⊗ₘ L).map (fun w => (R.q w.1,w.2)) = coreLaw Φ ⊗ₘ K := by
    rw [P599.map_compProd_pull μ L K hq.aemeasurable (ae_of_all _ fun _ => rfl), hl]
  have mpair : Measurable fun w : Y × EmbeddedPart => (R.q w.1,w.2) := (hq.comp measurable_fst).prodMk measurable_snd
  have hglued' : ∀ᵐ s ∂ν, Glued Φ (R.q s.2.1) s.2.2 := by
    have a1 := hK.glued
    rw [← hpair] at a1
    exact hsnd.quasiMeasurePreserving.ae (ae_of_ae_map mpair.aemeasurable a1)
  have htree1 : ∀ᵐ s ∂ν, R.tree Φ s.1 = coreTree Φ (R.q s.1) := hfst.quasiMeasurePreserving.ae htree
  have hsf : MeasurePreserving (fun s : Y × (Y × EmbeddedPart) => s.2.1) ν μ :=
    ⟨measurable_snd.fst, by
      have a1 : (ν.map Prod.snd).map Prod.fst = μ := by rw [hsnd.map_eq]; exact Measure.fst_compProd μ L
      rwa [Measure.map_map measurable_fst measurable_snd] at a1⟩
  have htree2 : ∀ᵐ s ∂ν, R.tree Φ s.2.1 = coreTree Φ (R.q s.2.1) := hsf.quasiMeasurePreserving.ae htree
  have hsame : ∀ᵐ s ∂ν, coreTree Φ (R.q s.1) = coreTree Φ (R.q s.2.1) := by
    filter_upwards [twin_same μ L ht, htree1, htree2] with s a1 a2 a3
    rw [← a2, ← a3, a1]
  have hl1 : ν.map (fun s => R.q s.1) = coreLaw Φ := (P599.map_pull hfst hq.aemeasurable).trans hl
  have hl2 : ν.map (fun s => R.q s.2.1) = coreLaw Φ := (P599.map_pull hsf hq.aemeasurable).trans hl
  have hglued : ∀ᵐ s ∂ν, Glued Φ (R.q s.1) s.2.2 := by
    filter_upwards [h3 Ω Z T Φ h h0 _ ν _ _ (hq.comp measurable_fst) (hq.comp measurable_snd.fst) hl1 hl2 hsame, hglued'] with s a1 a2
      using a1 _ a2
  have hgood : ∀ᵐ s ∂ν, ∀ side, P660.GoodFan Φ ((R.q s.1).2.2 side) :=
    hfst.quasiMeasurePreserving.ae (both_sides h hq hl (P660.goodFan_ae h))
  have hy1 : ∀ᵐ s ∂ν, 0 < (R.q s.1).2.1 ∧ Welded Φ (R.q s.1).2 (R.e s.1) ∧ Upright (R.e s.1) ∧ P661.Placed Φ R s.1 :=
    hfst.quasiMeasurePreserving.ae hy
  have hpick : ∀ᵐ s ∂ν, Choice Φ R s (pick Φ R s) := by
    filter_upwards [hglued, hgood, hy1] with s ⟨e, a1, a2, a3⟩ a4 a5
    obtain ⟨H, hH⟩ := weld_homeo h0 (fun side => (a4 side).1) a5.2.1 a1
    exact pick_spec Φ R ⟨(e,H), a1, a2, a3, hH⟩
  let x := bareData Φ R ν
  have hEx : embeddedPart x =ᵐ[ν] fun s => s.2.2 := by
    filter_upwards [hgood, hpick] with s a1 a2 using embedded_eq (fun side => (a1 side).2.2) a2
  have hxlaw : x.primary.law = ν := rfl
  -- the clauses
  have hprim : IsPrimaryExtraction x.primary :=
    primary_shift (P599.pull_primary (R.data Φ) hfst (past_le ht) (sources_measurable h hq) ⟨hext, hm _ _ hext⟩).1
  have hnorm : ν.map (fun s => (x.sphere s,x.height s)) = (coreLaw Φ ⊗ₘ K).map fun s => s.2.1 := by
    have a1 : ν.map (fun s => s.2.2.1) = (μ ⊗ₘ L).map fun w => w.2.1 :=
      P599.map_pull hsnd (measurable_snd.fst).aemeasurable
    refine a1.trans ?_
    rw [← hpair, Measure.map_map (measurable_snd.fst) mpair]; rfl
  have hinput : ν.map (surfaceInput x) = (μ ⊗ₘ L).map fun w => (R.tree Φ w.1,w.2) := by
    have m1 : Measurable fun v : S12.PrimaryInput × (Y × EmbeddedPart) => (v.1,v.2.2) := measurable_fst.prodMk measurable_snd.snd
    have a1 := congrArg (Measure.map fun v : S12.PrimaryInput × (Y × EmbeddedPart) => (v.1,v.2.2)) (twin_read μ L ht)
    have mw : Measurable fun w : Y × EmbeddedPart => (R.tree Φ w.1,w) := (ht.comp measurable_fst).prodMk measurable_id
    rw [Measure.map_map m1 (read_measurable ht), Measure.map_map m1 mw] at a1
    refine (Measure.map_congr ?_).trans a1
    filter_upwards [hEx] with s a2
    exact Prod.ext rfl a2
  have hexp : K13.HasExploration (ν.map (surfaceInput x)) := by
    have a1 := K15.drawn_law μ K hq (t := R.tree Φ) (f := coreTree Φ) (by rw [hl]; exact htm Ω Z T Φ h) htree
    rw [hinput, a1, hl]; exact hE
  refine ⟨Y × (Y × EmbeddedPart), inferInstance, inferInstance, x, ?_, hsc, ?_⟩
  · refine ⟨hprim, fun a => ?_, (sources_measurable h hq).comp measurable_fst, measurable_snd.snd.fst.fst, measurable_snd.snd.fst.snd,
      ?_, ?_, ?_, hexp, ?_, ?_⟩
    · exact measurable_iff_comap_le.1 ((pastRead_measurable ht a).comp measurable_fst)
    · rw [hxlaw, hnorm]; exact hK.small
    · rw [hxlaw, hnorm]; exact hK.large
    · let n : Y → S12.PrimaryInput × (ℕ → UnmarkedSample) := fun y => (R.tree Φ y,fun j => forgetMarks (R.x j y))
      have hn : Measurable n := ht.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (hx' j).1)
      refine ⟨fresh μ L (R.tree Φ), inferInstance, ?_⟩
      have a1 := twin_neutral μ L ht hn fun _ => rfl
      have a2 : ν.map (neutralPast x) = μ.map n := P599.map_pull hfst hn.aemeasurable
      have a3 : ν.map (fun s => (neutralPast x s,embeddedPart x s)) = ν.map fun s => (n s.1,s.2.2) :=
        Measure.map_congr (hEx.mono fun s hs => Prod.ext rfl hs)
      rw [hxlaw, a2, a3]; exact a1
    · let n : Y → S12.PrimaryInput × (ℕ → PalmSample) := fun y => (R.tree Φ y,fun j => R.x j y)
      have hn : Measurable n := ht.prodMk (measurable_pi_iff.2 fun j => (hx' j).1)
      have a0 : ∀ᵐ y ∂μ, FreeMarks (L y) := by
        have := hK.marks
        rw [← hl] at this
        exact ae_of_ae_map hq.aemeasurable this
      exact freeMarks_congr (Eventually.of_forall fun s => rfl) hEx.symm (twin_marks μ L ht a0 hn)
    · refine h4 Ω Z T Φ h h0 _ x (fun s => R.q s.1) (fun s => (pick Φ R s).1) hprim (hq.comp measurable_fst) hl1 ?_
      filter_upwards [hgood, hpick, hy1, hEx] with s a1 a2 a3 a4
      refine ⟨a3.1, a2.1, a2.2.1, ?_, by rw [a4]; exact a2.2.2.1⟩
      obtain ⟨b1, b2, b3⟩ := a3.2.2.2
      have a5 : P661.Placed Φ (readRaw R ν) s := ⟨b1, b2, b3⟩
      exact placed_shift a5 (pick Φ R s).2 rfl rfl rfl (fun side w => (a2.2.2.2 side w).symm) (fun j => HEq.rfl)
        fun side => (a1 side).2.2
  · rw [hxlaw, hinput]
    have a0 : ∀ᵐ y ∂μ, EvenFace (L y) := by
      have := hK.face
      rw [← hl] at this
      exact ae_of_ae_map hq.aemeasurable this
    refine ⟨evenRed_of μ L ht a0, P1816.mixedPair_of μ L ht ?_⟩
    have a3 : (μ ⊗ₘ L).map Prod.snd = (coreLaw Φ ⊗ₘ K).map Prod.snd := by
      rw [← hpair, Measure.map_map measurable_snd mpair]; rfl
    rw [a3]; exact hX

end CriticalFK.P1637
#print axioms CriticalFK.P1637.bare_of
