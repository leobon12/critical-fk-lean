import CriticalFK.P107Good
import CriticalFK.P107Past
import CriticalFK.P107Geo
import CriticalFK.P107Tests
import CriticalFK.P100Outer
import CriticalFK.P104Post
import CriticalFK.P106Ae

/-! Almost surely the field of every cut disk lies in a given invariant Borel set of full measure,
first for the wedge (Poisson cuts), then for the disk (likelihood of the past). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open S04 (DiskAut autMap uncayley)
open P88 (moved)

/-- An invariant Borel set of good fields of full measure. -/
structure Nice (γ : ℝ) (A : Set HField) : Prop where
  meas : MeasurableSet A
  fine : ∀ k ∈ A, P104.Fine γ k
  inv : ∀ g : DiskAut, ∀ k ∈ A, moved γ g k ∈ A
  full : ∀ s : ℝ, ∀ᵐ ω ∂S04.shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A

theorem exists_nice {γ : ℝ} (h : Subcritical γ) : ∃ A, Nice γ A := by
  obtain ⟨A, a, b, c, d⟩ := P104.exists_fine (P107.sub4 h)
  exact ⟨A, a, b, c, d⟩

variable {γ : ℝ} {A : Set HField}

theorem unit_read (γ : ℝ) (d : S04.DiskState) : unitField γ d = chg γ dWin uncayley (ofStrip γ d.1) :=
  P104.unit_eq (d := S04.diskState γ d.1) rfl

theorem read_unit (γ : ℝ) (d : S04.DiskState) : ofStrip γ d.1 = chg γ hWin S04.cayley (unitField γ d) := by
  rw [unit_read, chg_comp γ P88.conf_uncayley P88.conf_cayley]
  refine ((S03S2.chg_congr' (V := hWin) γ (f := uncayley ∘ S04.cayley) (g := id) (fun w hw => ?_) _).trans (chg_id γ _)).symm
  have h0 : 0 < w.im := hw
  exact P88.uncayley_cayley h0.le

theorem moved_unit (γ : ℝ) (g : DiskAut) {d d' : S04.DiskState}
    (h : unitField γ d' = chg γ dWin (autMap g) (unitField γ d)) : ofStrip γ d'.1 = moved γ g (ofStrip γ d.1) := by
  rw [read_unit, h, unit_read, chg_comp γ (P88.conf_aut g) P88.conf_cayley, chg_comp γ P88.conf_uncayley ((P88.conf_aut g).comp P88.conf_cayley)]
  rfl

theorem Nice.moved_iff (hA : Nice γ A) (g : DiskAut) (k : HField) : moved γ g k ∈ A ↔ k ∈ A :=
  ⟨fun h => by rw [← P104.moved_one k g]; exact hA.inv _ _ h, hA.inv g k⟩

/-- the disks whose field is not in `A` -/
def off (γ : ℝ) (A : Set HField) : Set S05.D := {d | ofStrip γ d.1.1 ∉ A}

theorem Nice.off_meas (hA : Nice γ A) : MeasurableSet (off γ A) :=
  ((P91.measurable_ofStrip γ).comp measurable_fst.fst hA.meas).compl

theorem Nice.off_inv (hA : Nice γ A) : RootInvariant γ (fun d => d ∈ off γ A) := by
  intro d d' f _ _ hf hc hs _ _
  obtain ⟨g, hg⟩ := P104.exists_aut hf hc
  have h1 : unitField γ d'.1 = chg γ dWin f (unitField γ d.1) := by
    unfold rootSurface Srf.pull at hs
    injection hs
  have h2 : unitField γ d'.1 = chg γ dWin (autMap g) (unitField γ d.1) := by
    rw [h1]; exact S03S2.chg_congr' γ (fun w hw => hg (Metric.ball_subset_closedBall (P104.ptsD ▸ hw))) _
  show (ofStrip γ d.1.1 ∉ A) = (ofStrip γ d'.1.1 ∉ A)
  rw [moved_unit γ g h2, hA.moved_iff]

theorem Nice.kernel (h : Subcritical γ) (hA : Nice γ A) {s : ℝ} (hs : 0 < s) : K γ s (off γ A) = 0 := by
  have h4 := P107.sub4 h
  have h1 := P91.diskLaw_good h4 hs
  have h2 : ∀ᵐ d ∂S04.diskLaw γ s, ofStrip γ d.1 ∈ A :=
    (ae_map_iff (P91.measurable_sample h4 s).aemeasurable (((P91.measurable_ofStrip γ).comp measurable_fst) hA.meas)).2 (hA.full s)
  have h3 : ∀ᵐ d ∂K γ s, d ∈ {d : S05.D | ofStrip γ d.1.1 ∈ A} := by
    rw [show K γ s = S04.sampledRootLaw γ s from rfl, P91.sampled_eq]
    refine P91.ae_graph _ (((P91.measurable_ofStrip γ).comp measurable_fst.fst) hA.meas) ?_
    filter_upwards [h1, h2] with d _ d2
    exact Eventually.of_forall fun z => d2
  exact h3

/-- **A null set of the disk kernel is not hit** by the Poisson configuration. -/
theorem poisson_null (h : Subcritical γ) {B : Set S05.D} (hB : MeasurableSet B) (h0 : ∀ l > 0, K γ l B = 0) (t : ℝ≥0) :
    ∀ᵐ c ∂poissonCuts γ t, c {a : CutAtom | a.2.2.2.2 ∈ B} = 0 := by
  have hK : Measurable (K γ) := P101.measurable_K (Or.inl (P107.sub4 h))
  have h1 : ∀ l > 0, IsProbabilityMeasure (K γ l) := fun l hl => P107.K_probability (P107.sub4 h) hl
  have mC : MeasurableSet {a : CutAtom | a.2.2.2.2 ∈ B} := P107.measurable_disk hB
  have cb : allCutIntensity γ {a : CutAtom | a.2.2.2.2 ∈ B} = 0 := by
    unfold allCutIntensity
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have mm : Measurable fun a : ℝ × ℝ × S05.D => ((a.1, i, p, a.2.1, a.2.2) : CutAtom) :=
      measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
    rw [Measure.map_apply mm mC]
    have := posKernel_finite hK h1
    have mB : MeasurableSet {q : ℝ × S05.D | q.2 ∈ B} := measurable_snd hB
    have e : (fun a : ℝ × ℝ × S05.D => ((a.1, i, p, a.2.1, a.2.2) : CutAtom)) ⁻¹' {a : CutAtom | a.2.2.2.2 ∈ B} =
        univ ×ˢ {q : ℝ × S05.D | q.2 ∈ B} := by ext a; simp
    rw [e]
    unfold markedIntensity
    rw [marked_bind hK h1 p, Measure.prod_prod]
    have z : ((sizeIntensity γ p).bind (Kernel.id ×ₖ posKernel hK)) {q : ℝ × S05.D | q.2 ∈ B} = 0 := by
      rw [Measure.bind_apply mB (Kernel.measurable _).aemeasurable]
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      filter_upwards [ae_size_pos γ p] with l hl
      have := h1 l hl
      have e1 : posKernel hK l = K γ l := ite_eq_left hl
      show (Kernel.id ×ₖ posKernel hK) l _ = 0
      rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, e1, Measure.map_apply measurable_prodMk_left mB]
      exact h0 l hl
    rw [z, mul_zero]
  have := tag_sigmaFinite h false
  have := tag_sigmaFinite h true
  set I : Measure CutAtom := (allCutIntensity γ).restrict {a | a.1 ≤ t} with hI
  have sI : SigmaFinite I := by
    have : SigmaFinite (allCutIntensity γ) := by
      have : SigmaFinite ((allCutIntensity γ).map forget) := by rw [forget_intensity hK h1]; infer_instance
      exact SigmaFinite.of_map _ measurable_forget.aemeasurable this
    rw [hI]; infer_instance
  have e : poissonCuts γ t = (poissonSeq I).map pointMeasure := by
    unfold poissonCuts
    exact dite_eq_left (inferInstance : SFinite I)
  have ms : MeasurableSet {c : CutConfiguration | c {a : CutAtom | a.2.2.2.2 ∈ B} = 0} :=
    (Measure.measurable_coe mC) (measurableSet_singleton 0)
  have h2 : ∀ᵐ a ∂I, a ∉ {a : CutAtom | a.2.2.2.2 ∈ B} := by
    rw [ae_iff]
    simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans cb.le) zero_le
  rw [e]
  refine (ae_map_iff S04J0.measurable_pointMeasure.aemeasurable ms).2 ?_
  filter_upwards [S04J0.ae_points I h2] with r hr
  exact (S04J0.pointMeasure_eq_zero mC).2 hr

/-- All cuts have a field in `A`. -/
def AllGood (γ : ℝ) (A : Set HField) (d : MarkedD) (g : Geometry) : Prop :=
  ∀ n c, rawCut γ d g n = some c → ofStrip γ c.disk.1.1 ∈ A

theorem observed_term (e : E) (t : ℝ≥0) {n : ℕ} {c : PinchDisk S05.D} (h : e.offspring n = some c) (ht : c.time ≤ t)
    {S : Set CutAtom} (mS : MeasurableSet S) (hS : observedCuts e t S = 0) : cutAtom c ∉ S := by
  intro hc
  unfold observedCuts at hS
  rw [Measure.sum_apply _ mS, ENNReal.tsum_eq_zero] at hS
  have h1 := hS n
  rw [h, Option.elim_some, ite_eq_left ht, Measure.dirac_apply' _ mS, indicator_of_mem hc] at h1
  exact one_ne_zero h1

theorem good_wedge (h1 : U4_4_strip) (h : Subcritical γ) (hA : Nice γ A) :
    ∀ᵐ p ∂(sigmaW γ).prod (branchLaw (kappa γ)), AllGood γ A (fieldParent (liftField p.1)) p.2 := by
  obtain ⟨s1, -, -, -, -, -, -, -, -, H⟩ := h1 γ h
  set S : Set CutAtom := {a : CutAtom | a.2.2.2.2 ∈ off γ A}
  have mS : MeasurableSet S := P107.measurable_disk hA.off_meas
  have key : ∀ t : ℕ, ∀ᵐ p ∂(sigmaW γ).prod (branchLaw (kappa γ)), (stripOutput γ (t : ℝ≥0) p).1 S = 0 := by
    intro t
    obtain ⟨a, b⟩ := H (t : ℝ≥0)
    have mf : Measurable fun o : StripOutput => o.1 S := (Measure.measurable_coe mS).comp measurable_fst
    have hi : OutputInvariant γ fun o : StripOutput => o.1 S := by
      intro x y k hs
      have := hs (S.indicator 1) (measurable_one.indicator mS) fun i p q l => by
        intro d d' f a1 a2 a3 a4 a5 a6 a7
        have := hA.off_inv d d' f a1 a2 a3 a4 a5 a6 a7
        have e : (d ∈ off γ A) = (d' ∈ off γ A) := this
        show S.indicator 1 _ = S.indicator 1 _
        by_cases hh : d' ∈ off γ A
        · rw [indicator_of_mem (show (i, p, q, l, d') ∈ S from hh), indicator_of_mem (show (i, p, q, l, d) ∈ S from e ▸ hh)]; rfl
        · rw [indicator_of_notMem (show (i, p, q, l, d') ∉ S from hh), indicator_of_notMem (show (i, p, q, l, d) ∉ S from fun k => hh (e ▸ k))]
      rwa [lintegral_indicator_one mS, lintegral_indicator_one mS] at this
    have e := b _ mf hi
    have z : ∫⁻ o, o.1 S ∂(poissonCuts γ t).prod ((sigmaW γ).map liftField) = 0 := by
      have := P107.cuts_prob h t
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      exact Measure.quasiMeasurePreserving_fst.ae (poisson_null h (B := off γ A) hA.off_meas (fun l hl => hA.kernel h hl) t)
    rw [z] at e
    exact (lintegral_eq_zero_iff' (mf.comp_aemeasurable a)).1 e
  filter_upwards [ae_all_iff.2 key] with p hp n c hc
  by_contra hbad
  obtain ⟨m, hm⟩ := exists_nat_ge (quantumClock γ (fieldParent (liftField p.1)) p.2 c.time).toNNReal
  exact observed_term _ _ (c := pinchChild γ _ p.2 c)
    (show (rawCut γ (fieldParent (liftField p.1)) p.2 n).map _ = _ by rw [hc]; rfl) hm mS (hp m) hbad

/-- **The disk**: for almost every branch, almost every field. -/
theorem good_disk (h0 : U4_4_exploration) (h1 : U4_4_strip) (h : Subcritical γ) (hA : Nice γ A) :
    ∀ᵐ g ∂branchLaw (kappa γ), ∀ᵐ l ∂sigmaD γ, AllGood γ A (fieldParent (liftField l)) g := by
  obtain ⟨s1, s2, -, -, H, -⟩ := h1 γ h
  have : IsProbabilityMeasure (branchLaw (kappa γ)) := (h0.2.2 γ h).2.1
  filter_upwards [P107.ae_swap (good_wedge h1 h hA), P106.ae_gen h0 h] with g hg hG
  have hf : P107.Fair g := ⟨hG.tame, hG.full0⟩
  have key : ∀ r : ℕ, ∀ᵐ l ∂sigmaD γ, ∀ n c, rawCut γ (fieldParent (liftField l)) g n = some c → c.time ≤ r →
      ofStrip γ c.disk.1.1 ∈ A := by
    intro r
    obtain ⟨N, hN⟩ := P107.exists_before hf.1 (r : ℝ≥0)
    set V : Set Lift := {l | ¬ ∀ n c, rawCut γ (fieldParent (liftField l)) g n = some c → c.time ≤ r → ofStrip γ c.disk.1.1 ∈ A}
    have sat : P107.look N ⁻¹' (P107.look N '' V) = V := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro l ⟨l', hl', e⟩ hl
      refine hl' fun n c hc ht => hl n c ?_ ht
      exact P107.cut_congr hf hN (P107.look_eq e).2.symm hc ht
    have z : (sigmaW γ).map (P107.look N) (P107.look N '' V) = 0 := by
      rw [map_any (P107.measurable_look N), sat]
      refine measure_mono_null (fun l hl => ?_) (ae_iff.1 hg)
      exact fun k => hl fun n c hc _ => k n c hc
    set T := toMeasurable ((sigmaW γ).map (P107.look N)) (P107.look N '' V)
    have mT : MeasurableSet T := measurableSet_toMeasurable _ _
    have z1 : sigmaW γ (P107.look N ⁻¹' T) = 0 := by
      rw [← Measure.map_apply (P107.measurable_look N) mT, measure_toMeasurable, z]
    have z2 : sigmaD γ (P107.look N ⁻¹' T) = 0 := by
      rw [H N _ (P107.look_past N mT)]
      exact setLIntegral_measure_zero _ _ z1
    refine measure_mono_null (fun l hl => ?_) z2
    exact subset_toMeasurable _ _ (mem_image_of_mem _ hl)
  filter_upwards [ae_all_iff.2 key] with l hl n c hc
  obtain ⟨r, hr⟩ := exists_nat_ge c.time
  exact hl r n c hc hr

end CriticalFK.P100
#print axioms CriticalFK.P100.good_disk
