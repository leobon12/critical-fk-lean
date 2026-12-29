import CriticalFK.P589Charts
import CriticalFK.P495LoopTransport
import CriticalFK.P1166Defs
import CriticalFK.P170Count
import CriticalFK.P203Kernels
import CriticalFK.P49NormalizeMeasurable

/-! P705: the colouring `paintSample` is a Borel function of the marked limit sphere and the plain sample (lemmas of P704 and
K10, moved down). So the auxiliary field of a surface and of an ordinary extraction are drawn by ONE kernel, `paintedKernel`,
from the marked limit sphere: `surfaceLaw_painted`, `ordinaryFieldLaw_painted`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P589.Colours
open I01

theorem dLoop_map_change (f g : P589.HomeoCode) (a : ST3.Loop) :
    dist (a.map f.homeo) (a.map g.homeo) ≤ dist f.val g.val := by
  have h : ST3.dLoop (a.map f.homeo) (a.map g.homeo) ≤ dist f.val g.val := by
    unfold ST3.Loop.map
    rw [ST3.dLoop_loopOf]
    refine (P12.frechet_le _ _ (Homeomorph.refl _)).trans ((ContinuousMap.dist_le dist_nonneg).mpr fun x => ?_)
    change dist (f.homeo _) (g.homeo _) ≤ _
    rw [P589.HomeoCode.homeo_apply, P589.HomeoCode.homeo_apply]
    exact ContinuousMap.dist_apply_le_dist _
  exact h

theorem loop_map_continuous (f : ST3.Sphere ≃ₜ ST3.Sphere) : Continuous fun a : ST3.Loop => a.map f := by
  refine Metric.continuous_iff.mpr fun a ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun b hb => (P352.dLoop_map_le (half_pos hε).le (fun x y hxy => h hxy) hb).trans_lt (half_lt_self hε)⟩

theorem loop_map_joint_continuous : Continuous fun x : P589.HomeoCode × ST3.Loop => x.2.map x.1.homeo := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨f, a⟩
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (loop_map_continuous f.homeo).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨g, b⟩ hg
  have h1 : dist g.val f.val < ε / 2 := (le_max_left _ _).trans_lt (hg.trans_le (min_le_right _ _))
  have h2 : dist b a < δ := (le_max_right _ _).trans_lt (hg.trans_le (min_le_left _ _))
  calc _ ≤ dist (b.map g.homeo) (b.map f.homeo) + dist (b.map f.homeo) (a.map f.homeo) := dist_triangle _ _ _
    _ < ε := by linarith [dLoop_map_change g f b, hd h2]

theorem gaugeLoop_measurable (g : ReadChart) : Measurable (gaugeLoop g) := by
  have hn : Measurable fun s : S09.SphereMarked => P589.homeoCode (gaugeMap g s.1) := by
    refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.mpr fun z => ?_)
    by_cases hg : g = .marks
    · simpa [gaugeMap, hg, S16.prescribedNormalization, Function.comp_def] using
        P49.measurable_normalizingMap_inverse.comp
          ((measurable_snd.comp measurable_fst : Measurable fun s : S09.SphereMarked => s.1.2).prodMk measurable_const)
    · simp [gaugeMap, hg]
  have := loop_map_joint_continuous.measurable.comp (hn.prodMk (measurable_fst.comp measurable_snd))
  simp only [Function.comp_def, P589.homeoCode_homeo] at this
  exact this

theorem component_measurable {X : Type*} [MeasurableSpace X] {L : X → ST3.Loop} {p q : X → ST1.Sphere}
    (hL : Measurable L) (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | q x ∈ connectedComponentIn (L x).traceᶜ (p x)} := by
  let := P12.loop_secondCountable
  exact (hL.prodMk (hp.prodMk hq)) P205.isOpen_component.measurableSet

theorem wallBlue_measurable {X : Type*} [MeasurableSpace X] {L : X → ST3.Loop} {p : X → ST1.Sphere} {w : X → S10.WallSample}
    (hL : Measurable L) (hp : Measurable p) (hw : Measurable w) : MeasurableSet {x | wallBlue (L x) (p x) (w x)} := by
  let := P12.loop_secondCountable
  have hW (n : ℕ) : Measurable fun x => S10.selectedWall (w x).2 n := (P203.measurable_selectedWall n).comp hw.snd
  have h1 (n : ℕ) : Measurable fun x => (S10.selectedWall (w x).2 n).loop := (P206.measurable_wallCode.comp (hW n)).fst
  have h2 (n : ℕ) : Measurable fun x => (S10.selectedWall (w x).2 n).leftPoint :=
    (P206.measurable_wallCode.comp (hW n)).snd.fst
  have h3 (n : ℕ) : Measurable fun x => (S10.selectedWall (w x).2 n).level := (P206.measurable_wallCode.comp (hW n)).snd.snd
  have ht (n : ℕ) : MeasurableSet {x | p x ∈ (S10.selectedWall (w x).2 n).loop.trace} :=
    ((h1 n).prodMk hp) P170.measurableSet_trace
  have hd (s : Side) (n : ℕ) (k : ℤ) :
      MeasurableSet {x | (S10.selectedWall (w x).2 n).datum s = 4 * k * S10.heightGap} :=
    (h3 n) (MeasurableSet.of_discrete (s := {l : ℤ | S10.sideHeight (S10.integerHeight l) s = 4 * k * S10.heightGap}))
  have hs (s : Side) (n : ℕ) : MeasurableSet {x | p x ∈ (S10.selectedWall (w x).2 n).side s} := by
    cases s
    · exact component_measurable (h1 n) (h2 n) hp
    · exact (ht n).compl.diff (component_measurable (h1 n) (h2 n) hp)
  have he : {x | wallBlue (L x) (p x) (w x)} = ⋃ n, ({x | ((w x).2 n).isSome = true} ∩
      ({x | (S10.selectedWall (w x).2 n).loop = L x} ∩ ⋃ s : Side, ({x | p x ∈ (S10.selectedWall (w x).2 n).side s} ∩
        ⋃ k : ℤ, {x | (S10.selectedWall (w x).2 n).datum s = 4 * k * S10.heightGap}))) := by
    ext x; simp [wallBlue]
  rw [he]
  exact MeasurableSet.iUnion fun n => (hw.snd (P203.measurableSet_wallSlot n)).inter
    ((measurableSet_eq_fun (h1 n) hL).inter (((hs .left n).inter (MeasurableSet.iUnion fun k => hd .left n k)).union
      ((hs .right n).inter (MeasurableSet.iUnion fun k => hd .right n k)) |>.congr (by
        ext x; constructor
        · rintro (h | h)
          · exact mem_iUnion.2 ⟨.left, h⟩
          · exact mem_iUnion.2 ⟨.right, h⟩
        · intro h
          obtain ⟨s, h⟩ := mem_iUnion.1 h
          cases s
          · exact Or.inl h
          · exact Or.inr h)))

theorem flipSample_measurable : Measurable flipSample := by
  refine ((Lib.N29_1.measurable_modField_raise S10.commonPeriod_pos _).comp measurable_fst).prodMk
    (Measurable.of_eval fun n => ?_)
  have hW : Measurable fun w : S10.WallSample => S10.selectedWall w.2 n :=
    (P203.measurable_selectedWall n).comp measurable_snd
  have h := P206.measurable_wallCode.comp hW
  have hs : Measurable (some : S10.Wall → Option S10.Wall) := by
    refine measurable_generateFrom ?_
    rintro B (rfl | ⟨A, hA, rfl⟩)
    · convert MeasurableSet.empty using 1
      ext W; exact ⟨fun h => Option.some_ne_none W h, False.elim⟩
    · rwa [preimage_image_eq _ (Option.some_injective _)]
  refine Measurable.ite (measurable_snd (P203.measurableSet_wallSlot n)) (hs.comp ?_) measurable_const
  exact P206.measurable_wallDecode.comp (h.fst.prodMk (h.snd.fst.prodMk
    ((measurable_of_countable fun l : ℤ => (l + 2) % 4).comp h.snd.snd)))

theorem gaugePoint_measurable (g : ReadChart) :
    Measurable fun s : S09.SphereMarked => gaugeMap g s.1 (s.1.2 0) := by
  by_cases hg : g = .marks
  · simpa [gaugeMap, hg, S16.prescribedNormalization, Function.comp_def] using
      P49.measurable_normalizingMap_inverse.comp
        ((measurable_snd.comp measurable_fst : Measurable fun s : S09.SphereMarked => s.1.2).prodMk
          ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst)))
  · have : Measurable fun s : S09.SphereMarked => s.1.2 0 := by fun_prop
    simpa [gaugeMap, hg]

theorem markBlue_measurable : MeasurableSet {s : S09.SphereMarked | markBlue s} := by
  let := P12.loop_secondCountable
  have hL : Measurable fun s : S09.SphereMarked => s.2.1 := by fun_prop
  have hp : Measurable fun s : S09.SphereMarked => s.1.2 0 := by fun_prop
  have hb : Measurable fun s : S09.SphereMarked => s.2.2 := by fun_prop
  have h1 : MeasurableSet {s : S09.SphereMarked | s.1.2 0 ∈ connectedComponentIn s.2.1.traceᶜ (OnePoint.infty : ST3.Sphere)} :=
    component_measurable hL measurable_const hp
  have h2 : MeasurableSet {s : S09.SphereMarked | s.1.2 0 ∈ s.2.1.trace} := (hL.prodMk hp) P170.measurableSet_trace
  have he : {s : S09.SphereMarked | markBlue s} =
      ({s | s.2.2 = true} ∩ {s | s.1.2 0 ∈ connectedComponentIn s.2.1.traceᶜ (OnePoint.infty : ST3.Sphere)}) ∪
        ({s | s.2.2 = true}ᶜ ∩ ({s | s.1.2 0 ∈ s.2.1.trace} ∪
          {s | s.1.2 0 ∈ connectedComponentIn s.2.1.traceᶜ (OnePoint.infty : ST3.Sphere)})ᶜ) := by
    ext s
    cases h : s.2.2 <;> simp [markBlue, S08.sideDomain, h, ST3.loopInterior]
  rw [he]
  have h3 : MeasurableSet {s : S09.SphereMarked | s.2.2 = true} := hb (measurableSet_singleton true)
  exact (h3.inter h1).union (h3.compl.inter (h2.union h1).compl)

theorem paintSample_measurable (g : ReadChart) :
    Measurable fun p : S09.SphereMarked × S10.WallSample => paintSample (gaugeMap g p.1.1) p.1 p.2 := by
  have h1 := wallBlue_measurable ((gaugeLoop_measurable g).comp measurable_fst) ((gaugePoint_measurable g).comp measurable_fst)
    (measurable_snd (α := S09.SphereMarked) (β := S10.WallSample))
  have h2 : MeasurableSet {p : S09.SphereMarked × S10.WallSample | markBlue p.1} := measurable_fst markBlue_measurable
  exact Measurable.ite (h1.iff h2) measurable_snd (flipSample_measurable.comp measurable_snd)

end CriticalFK.P589.Colours

namespace CriticalFK.P705
open I01

/-- The law of the coloured auxiliary field given the marked limit sphere, in the chart g. -/
def paintedKernel (g : ReadChart) : Kernel S09.SphereMarked S10.WallSample :=
  (Kernel.deterministic id measurable_id ×ₖ fieldCompanionKernel.comap (fun s : S09.SphereMarked => gaugeTarget g s.1)
    ((P589.gaugeTarget_measurable g).comp measurable_fst)).map fun p => paintSample (gaugeMap g p.1.1) p.1 p.2

theorem paintedKernel_apply (g : ReadChart) [IsSFiniteKernel fieldCompanionKernel] (s : S09.SphereMarked) :
    paintedKernel g s = (fieldCompanionKernel (gaugeTarget g s.1)).map (paintSample (gaugeMap g s.1) s) := by
  have hm := P589.Colours.paintSample_measurable g
  rw [paintedKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
    Measure.dirac_prod, Measure.map_map hm (by exact measurable_prodMk_left)]
  rfl

instance (g : ReadChart) [IsMarkovKernel fieldCompanionKernel] : IsMarkovKernel (paintedKernel g) :=
  Kernel.IsMarkovKernel.map _ (P589.Colours.paintSample_measurable g)

instance (g : ReadChart) [IsFiniteKernel fieldCompanionKernel] : IsFiniteKernel (paintedKernel g) := by
  unfold paintedKernel; infer_instance

theorem paintedKernel_zero (g : ReadChart) (h : fieldCompanionKernel = 0) : paintedKernel g = 0 := by
  have : IsSFiniteKernel fieldCompanionKernel := by rw [h]; infer_instance
  ext1 s
  rw [paintedKernel_apply, h]
  simp

theorem push_compProd {A T J : Type*} [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace J] {μ : Measure A} [SFinite μ] {κ : Kernel T J} [IsSFiniteKernel κ] {g : A → T}
    (hg : Measurable g) : (μ ⊗ₘ κ.comap g hg).map (Prod.map g id) = μ.map g ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hg.prodMap measurable_id) hs, Measure.compProd_apply ((hg.prodMap measurable_id) hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl

/-- Changing the second coordinate of a composition product by a measurable map which reads both. -/
theorem compProd_map_pair {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A)
    [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K] (L : Kernel A C) [IsSFiniteKernel L] {f : A → B → C}
    (hf : Measurable fun p : A × B => f p.1 p.2) (h : ∀ a, L a = (K a).map (f a)) :
    (μ ⊗ₘ K).map (fun p => (p.1,f p.1 p.2)) = μ ⊗ₘ L := by
  have hp : Measurable fun p : A × B => (p.1,f p.1 p.2) := measurable_fst.prodMk hf
  ext T hT
  rw [Measure.map_apply hp hT, Measure.compProd_apply (hp hT), Measure.compProd_apply hT]
  refine lintegral_congr fun a => ?_
  have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
  rw [h, Measure.map_apply hfa (measurable_prodMk_left hT)]
  rfl

instance (g : ReadChart) [IsSFiniteKernel fieldCompanionKernel] : IsSFiniteKernel (paintedKernel g) := by
  unfold paintedKernel; infer_instance

theorem bind_map_pair {A B C T : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace T]
    (μ : Measure A) [SFinite μ] (K : Kernel T B) [IsSFiniteKernel K] {t : A → T} (ht : Measurable t) (L : Kernel A C)
    [IsSFiniteKernel L] {f : A → B → C} (hf : Measurable fun p : A × B => f p.1 p.2) (h : ∀ a, L a = (K (t a)).map (f a)) :
    (μ.bind fun a => (K (t a)).map (Prod.mk a)).map (fun p => (p.1,f p.1 p.2)) = μ ⊗ₘ L := by
  have h1 := P589.bind_pair_eq_compProd μ (K.comap t ht)
  simp only [Kernel.comap_apply] at h1
  rw [h1]
  exact compProd_map_pair μ _ L hf h

/-- Colouring the plain sample is drawing with the painted kernel. -/
theorem painted_law {Ω : Type*} [MeasurableSpace Ω] (g : ReadChart) [IsSFiniteKernel fieldCompanionKernel] (μ : Measure Ω)
    [SFinite μ] {S : Ω → S09.SphereMarked} (hS : Measurable S) :
    (μ.bind fun ω => (fieldCompanionKernel (gaugeTarget g (S ω).1)).map (Prod.mk ω)).map
        (fun s => (s.1,paintSample (gaugeMap g (S s.1).1) (S s.1) s.2)) = μ ⊗ₘ (paintedKernel g).comap S hS := by
  have ht : Measurable fun ω => gaugeTarget g (S ω).1 := (P589.gaugeTarget_measurable g).comp (measurable_fst.comp hS)
  have hf : Measurable fun p : Ω × S10.WallSample => paintSample (gaugeMap g (S p.1).1) (S p.1) p.2 :=
    (P589.Colours.paintSample_measurable g).comp (f := fun p : Ω × S10.WallSample => (S p.1,p.2))
      ((hS.comp measurable_fst).prodMk measurable_snd)
  have h : ∀ ω, (paintedKernel g).comap S hS ω =
      (fieldCompanionKernel (gaugeTarget g (S ω).1)).map (paintSample (gaugeMap g (S ω).1) (S ω)) := fun ω => by
    rw [Kernel.comap_apply, paintedKernel_apply]
  have : IsSFiniteKernel ((paintedKernel g).comap S hS) := inferInstance
  generalize (paintedKernel g).comap S hS = L at h this ⊢
  generalize fieldCompanionKernel = K at *
  exact bind_map_pair μ K (t := fun ω => gaugeTarget g (S ω).1) ht L
    (f := fun ω w => paintSample (gaugeMap g (S ω).1) (S ω) w) hf h

theorem gaugeMap_marks (s : S09.SphereSample) : gaugeMap .marks s = S16.prescribedNormalization s.2 := by simp [gaugeMap]

theorem surfaceLaw_painted {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) [IsSFiniteKernel fieldCompanionKernel]
    (x : RawSurfaceData Ω) [SFinite x.primary.law] (hs : Measurable x.sphere) :
    surfaceLaw g x = x.primary.law ⊗ₘ (paintedKernel g).comap x.sphere hs := painted_law g x.primary.law hs

theorem ordinaryFieldLaw_painted {Ω : Type} [MeasurableSpace Ω] [IsSFiniteKernel fieldCompanionKernel]
    (x : OrdinaryData Ω) [SFinite x.law] (hl : Measurable x.limit) :
    ordinaryFieldLaw x = x.law ⊗ₘ (paintedKernel .marks).comap x.limit hl := by
  rw [← painted_law .marks x.law hl]
  unfold ordinaryFieldLaw plainOrdinaryFieldLaw
  simp only [gaugeMap_marks]
  rfl

end CriticalFK.P705
