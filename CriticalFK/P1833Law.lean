import CriticalFK.P1833Defs
import CriticalFK.P1704Free
import CriticalFK.P743Resampling

/-! P1833: laws of a variable whose three marks are drawn again from the area. The class of the marked sphere is kept, and what was drawn
from the tree without looking at the maps stays so. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704

abbrev Triple := Fin 3 → ST1.Sphere

/-- Three area points of a state. -/
def stateMarks : Kernel ST2.State Triple :=
  P704.marksKernel.comap (fun s => (((s,Classical.arbitrary _),0),0)) (by fun_prop)

instance : IsMarkovKernel stateMarks := by unfold stateMarks; infer_instance

theorem stateMarks_apply (s : ST2.State) : stateMarks s = ST2.threeAreaMarks (s.2 : Measure ST1.Sphere) := rfl

variable {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

/-- j(v,m) with fresh area marks m of the state st(v). -/
def draw (st : A → ST2.State) (hst : Measurable st) (j : A × Triple → B) : Kernel A B :=
  ((Kernel.id : Kernel A A) ×ₖ stateMarks.comap st hst).map j

instance draw_markov {st : A → ST2.State} {hst : Measurable st} {j : A × Triple → B} [hj : Fact (Measurable j)] :
    IsMarkovKernel (draw st hst j) := by unfold draw; exact Kernel.IsMarkovKernel.map _ hj.out

theorem draw_apply {st : A → ST2.State} (hst : Measurable st) {j : A × Triple → B} (hj : Measurable j) (v : A) {D : Set B}
    (hD : MeasurableSet D) : draw st hst j v D = ST2.threeAreaMarks ((st v).2 : Measure ST1.Sphere) {m | j (v,m) ∈ D} := by
  rw [draw, Kernel.map_apply' _ hj _ hD, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (hj hD)]
  rfl

theorem draw_eq {st : A → ST2.State} (hst : Measurable st) {j : A × Triple → B} (hj : Measurable j) (v : A) :
    draw st hst j v = (ST2.threeAreaMarks ((st v).2 : Measure ST1.Sphere)).map fun m => j (v,m) := by
  have hm : Measurable fun m : Triple => j (v,m) := hj.comp measurable_prodMk_left
  ext D hD
  rw [draw_apply hst hj v hD, Measure.map_apply hm hD]; rfl

section redraw
variable {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
  (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
    (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
  (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
include hT

theorem triple_measurable {s : A → ST2.State} (hs : Measurable s) :
    Measurable fun q : A × (Fin 3 → ℝ) => fun i => T ((s q.1).2 : Measure ST1.Sphere) (q.2 i) :=
  measurable_pi_iff.2 fun i => points_measurable hT (P49.state_area_measurable.comp hs) (fun ω => (s ω).2.2) i

include hl

/-- **The law with new marks.** -/
theorem redrawn (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → A} (hg : AEMeasurable g μ) {st : A → ST2.State} (hst : Measurable st)
    {j : A × Triple → B} (hj : Measurable j) :
    (μ.prod cube).map (fun s => j (g s.1,fun i => T ((st (g s.1)).2 : Measure ST1.Sphere) (s.2 i))) = (μ.map g).bind (draw st hst j) := by
  have main : ∀ g : Ω → A, Measurable g → (μ.prod cube).map (fun s => j (g s.1,fun i => T ((st (g s.1)).2 : Measure ST1.Sphere) (s.2 i))) =
      (μ.map g).bind (draw st hst j) := fun g hg => by
    have hm : Measurable fun s : Ω × (Fin 3 → ℝ) => j (g s.1,fun i => T ((st (g s.1)).2 : Measure ST1.Sphere) (s.2 i)) :=
      hj.comp ((hg.comp measurable_fst).prodMk (triple_measurable hT (hst.comp hg)))
    ext D hD
    rw [Measure.map_apply hm hD, Measure.prod_apply (hm hD), Measure.bind_apply hD (draw st hst j).measurable.aemeasurable,
      lintegral_map (Kernel.measurable_coe _ hD) hg]
    refine lintegral_congr fun ω => ?_
    have hT1 : Measurable (T ((st (g ω)).2 : Measure ST1.Sphere)) :=
      (hT Unit (fun _ => ((st (g ω)).2 : Measure ST1.Sphere)) measurable_const fun _ => (st (g ω)).2.2).comp (measurable_prodMk_left (x := ()))
    have hu : Measurable fun (u : Fin 3 → ℝ) (i : Fin 3) => T ((st (g ω)).2 : Measure ST1.Sphere) (u i) :=
      measurable_pi_iff.2 fun i => hT1.comp (measurable_pi_apply i)
    have hDm : MeasurableSet {m | j (g ω,m) ∈ D} := (hj.comp measurable_prodMk_left) hD
    rw [draw_apply hst hj _ hD, ← cube_map hT1 (hl _ (st (g ω)).2.2), Measure.map_apply hu hDm]
    rfl
  rw [Measure.map_congr hg.ae_eq_mk, ← main _ hg.measurable_mk]
  refine Measure.map_congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := cube)).ae hg.ae_eq_mk] with s hs
  rw [hs]

end redraw

theorem bind_ac {μ ν : Measure A} (h : μ ≪ ν) (K : Kernel A B) : μ.bind K ≪ ν.bind K := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [Measure.bind_apply hS K.measurable.aemeasurable] at h0 ⊢
  rw [lintegral_eq_zero_iff (Kernel.measurable_coe _ hS)] at h0 ⊢
  exact h.ae_le h0

/-! The class of the marked sphere is kept. -/

def onSphere (q : S09.SphereMarked × Triple) : S09.SphereMarked := ((q.1.1.1,q.2),q.1.2)

theorem onSphere_measurable : Measurable onSphere := by unfold onSphere; fun_prop

def sphereDraw : Kernel S09.SphereMarked S09.SphereMarked := draw (fun z => z.1.1.1) (by fun_prop) onSphere

theorem sphereDraw_apply (z : S09.SphereMarked) {S : Set S09.SphereMarked} (hS : MeasurableSet S) :
    sphereDraw z S = ST2.threeAreaMarks (z.1.1.1.2 : Measure ST1.Sphere) {m | onSphere (z,m) ∈ S} :=
  draw_apply _ onSphere_measurable z hS

theorem marked_redraw : S09.sphereMarkedLaw.bind sphereDraw = S09.sphereMarkedLaw := by
  ext S hS
  have : SFinite S08.fairSide := by unfold S08.fairSide; infer_instance
  let N : ST2.State × ST3.LoopCollection → Measure (ST3.Loop × Bool) := fun x => (S08.loopCounting x.2).prod S08.fairSide
  have hsf : ∀ x, SFinite (N x) := fun x => by
    have : SFinite (S08.loopCounting x.2) := inferInstanceAs (SFinite (P170.countingKernel x.2))
    infer_instance
  -- the mass of S by the base point
  have key : ∀ f : S09.SphereMarked → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂S09.sphereMarkedLaw =
      ∫⁻ x, ∫⁻ m, ∫⁻ p, f ((x,m),p) ∂N x ∂ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)
        ∂((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)) := fun f hf => by
    have h1 : Measurable fun y : S09.SphereSample => ∫⁻ p, f p ∂((S08.loopCounting y.1.2).prod S08.fairSide).map (fun p => (y,p)) :=
      (Measure.measurable_lintegral hf).comp P189.marking_measurable
    rw [S09.sphereMarkedLaw, Measure.lintegral_bind P189.marking_measurable.aemeasurable hf.aemeasurable, S09.sphereSamplingLaw,
      Measure.lintegral_bind P189.sampling_measurable.aemeasurable h1.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [lintegral_map h1 measurable_prodMk_left]
    exact lintegral_congr fun m => lintegral_map hf measurable_prodMk_left
  rw [Measure.bind_apply hS sphereDraw.measurable.aemeasurable, key _ (Kernel.measurable_coe _ hS),
    ← lintegral_indicator_one hS, key _ (measurable_one.indicator hS)]
  refine lintegral_congr fun x => ?_
  have hp : IsProbabilityMeasure (ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)) := P49.threeAreaMarks_probability _
  have hS' : MeasurableSet {q : Triple × (ST3.Loop × Bool) | ((x,q.1),q.2) ∈ S} :=
    (by fun_prop : Measurable fun q : Triple × (ST3.Loop × Bool) => (((x,q.1),q.2) : S09.SphereMarked)) hS
  have e1 : ∀ m : Triple, ∫⁻ p, sphereDraw ((x,m),p) S ∂N x =
      ((ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)).prod (N x)) {q | ((x,q.1),q.2) ∈ S} := fun m => by
    rw [Measure.prod_apply_symm hS']
    exact lintegral_congr fun p => draw_apply _ onSphere_measurable _ hS
  simp only [e1]
  rw [lintegral_const, measure_univ, mul_one, Measure.prod_apply hS']
  refine lintegral_congr fun m => ?_
  rw [← lintegral_indicator_one (measurable_prodMk_left hS')]
  rfl

abbrev blueClass : Measure S09.SphereMarked := S09.sphereMarkedLaw.restrict {z | z.2.2 = false}

theorem blue_redraw : blueClass.bind sphereDraw = blueClass := by
  have hF : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} :=
    (measurable_snd.snd : Measurable fun z : S09.SphereMarked => z.2.2) (measurableSet_singleton false)
  ext S hS
  rw [Measure.bind_apply hS sphereDraw.measurable.aemeasurable, Measure.restrict_apply hS, ← lintegral_indicator hF]
  conv_rhs => rw [← marked_redraw]
  rw [Measure.bind_apply (hS.inter hF) sphereDraw.measurable.aemeasurable]
  refine lintegral_congr fun z => ?_
  unfold sphereDraw
  by_cases hz : z ∈ {z : S09.SphereMarked | z.2.2 = false}
  · rw [indicator_of_mem hz, draw_apply _ onSphere_measurable _ hS, draw_apply _ onSphere_measurable _ (hS.inter hF)]
    exact congrArg _ (Set.ext fun m => ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩)
  · rw [indicator_of_notMem hz, draw_apply _ onSphere_measurable _ (hS.inter hF)]
    exact (measure_mono_null (t := ∅) (fun m h => hz h.2) measure_empty).symm

def pairDraw : Kernel (S09.SphereMarked × ℝ) (S09.SphereMarked × ℝ) :=
  draw (fun z => z.1.1.1.1) (by fun_prop) fun q => (onSphere (q.1.1,q.2),q.1.2)

theorem onPair_measurable : Measurable fun q : (S09.SphereMarked × ℝ) × Triple => (onSphere (q.1.1,q.2),q.1.2) := by
  unfold onSphere; fun_prop

theorem pair_redrawn : pairContinuumClass.bind pairDraw = pairContinuumClass := by
  have : SFinite blueClass := by
    have : SFinite S09.sphereMarkedLaw := P192.marked_sfinite
    infer_instance
  ext S hS
  rw [Measure.bind_apply hS pairDraw.measurable.aemeasurable]
  change ∫⁻ a, pairDraw a S ∂(blueClass.prod (gaussianReal 0 1)) = (blueClass.prod (gaussianReal 0 1)) S
  rw [lintegral_prod_symm _ (Kernel.measurable_coe _ hS).aemeasurable, Measure.prod_apply_symm hS]
  refine lintegral_congr fun t => ?_
  have hSt : MeasurableSet ((fun z : S09.SphereMarked => (z,t)) ⁻¹' S) := measurable_prodMk_right hS
  conv_rhs => rw [← blue_redraw, Measure.bind_apply hSt sphereDraw.measurable.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact (draw_apply _ onPair_measurable _ hS).trans (sphereDraw_apply z hSt).symm

/-! Neutrality. -/

/-- New marks of E keep the property that E is drawn from f(n) without looking at n. -/
theorem neutral_draw {N F E : Type} [MeasurableSpace N] [MeasurableSpace F] [MeasurableSpace E] (ν : Measure N) [SFinite ν] {f : N → F}
    (hf : Measurable f) (q : Kernel F E) [IsMarkovKernel q] {st : E → ST2.State} (hst : Measurable st) {j : E × Triple → E} (hj : Measurable j) :
    (ν ⊗ₘ q.comap f hf).bind (draw (fun v : N × E => st v.2) (hst.comp measurable_snd) fun w => (w.1.1,j (w.1.2,w.2))) =
      ν ⊗ₘ (draw st hst j ∘ₖ q).comap f hf := by
  have hJ : Measurable fun w : (N × E) × Triple => (w.1.1,j (w.1.2,w.2)) :=
    measurable_fst.fst.prodMk (hj.comp (measurable_fst.snd.prodMk measurable_snd))
  have : IsMarkovKernel (draw st hst j) := draw_markov (hj := ⟨hj⟩)
  ext S hS
  rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable, Measure.lintegral_compProd (Kernel.measurable_coe _ hS),
    Measure.compProd_apply hS]
  refine lintegral_congr fun n => ?_
  have hSn : MeasurableSet (Prod.mk n ⁻¹' S) := measurable_prodMk_left hS
  rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comp_apply' _ _ _ hSn]
  exact lintegral_congr fun e => (draw_apply _ hJ _ hS).trans (draw_apply _ hj _ hSn).symm

end CriticalFK.P1833
#print axioms CriticalFK.P1833.pair_redrawn
#print axioms CriticalFK.P1833.neutral_draw
#print axioms CriticalFK.P1833.redrawn
