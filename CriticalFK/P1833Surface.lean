import CriticalFK.P1833Primary
import CriticalFK.P1833Law
import CriticalFK.P705Blue
import CriticalFK.P703Surface
import CriticalFK.P589Surface

/-! P1833: the surface with fresh marks is a surface of the same kind; its input law is the old one, if the old marks were free. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704 P1637

variable {Ω : Type} [MeasurableSpace Ω]

theorem flag_ae {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, (x.sphere ω).2.2 = false := by
  have hs : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
  cases κ with
  | free =>
    have h1 : ∀ᵐ v ∂pairContinuumClass, v.1.2.2 = false :=
      Measure.quasiMeasurePreserving_fst.ae (p := fun z : S09.SphereMarked => z.2.2 = false) (ae_restrict_mem hs)
    exact ae_of_ae_map (hx.1.2.1.prodMk hx.1.2.2.1).aemeasurable (hx.1.2.2.2.1.ae_le h1)
  | unit n => exact ae_of_ae_map hx.2.2.1.aemeasurable (hx.2.2.2.2.2.1.ae_le (ae_restrict_mem hs))

/-- The comparison without the marks; the side areas come from the central loop. -/
theorem bare_spatial {x : RawSurfaceData Ω} {ω : Ω} (h : x.SpatialComparison ω) (hf : (x.sphere ω).2.2 = false)
    (hg : P705.GoodMarked (x.sphere ω)) : BareSpatial x ω := by
  obtain ⟨a1,a2,a3,a4,-,⟨η,b1,b2⟩,⟨-,-,-,-,-,-,-,-,-,-,c1,c2⟩,a8⟩ := h
  obtain ⟨g1,⟨i,hi⟩,g3⟩ := hg
  have k1 := g1.2 i
  have k2 := (g3 i).1
  rw [hi] at k1 k2
  have hprob : ∀ j, IsProbabilityMeasure (S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j)) := fun j =>
    P192.placedArea_prob _ _
  refine ⟨Eventually.of_forall a1,a2,a3,a4,⟨η,b1,b2,fun side => ?_⟩,fun side => ?_,c2,a8⟩
  · exact P191.side_areas a3 (fun n => ⟨η n,rfl,(b1 n).1⟩) k1.1 k1.2.1 k2 (tendsto_iff_dist_tendsto_zero.2 b2) side
  · have h1 := c1 side
    rw [hf] at h1
    cases side
    · exact h1
    · exact h1

section main
variable {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
  (hx : IsSurface κ x)
  (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
    (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
  (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
include hx

theorem pair_aemeasurable : AEMeasurable (fun ω => (neutralPast x ω,embeddedPart x ω)) x.primary.law := by
  obtain ⟨hp, hm, _, q, hq, he⟩ := P589.surface_core κ x hx
  exact P589.measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x) hm (P589.neutralPast_not_dirac κ x hx)
    (q.comap Prod.fst measurable_fst) he

include hT

theorem fresh_sphere : Measurable (fresh x T).sphere := by
  have hs := (P589.surface_core κ x hx).2.2.1
  have hj : Measurable fun s : Ω × (Fin 3 → ℝ) => (x.sphere s.1,fun i => T ((x.sphere s.1).1.1.1.2 : Measure ST1.Sphere) (s.2 i)) :=
    (hs.comp measurable_fst).prodMk (triple_measurable hT (by fun_prop : Measurable fun ω => (x.sphere ω).1.1.1))
  exact onSphere_measurable.comp hj

include hl

theorem fresh_pair_law : (x.primary.law.prod cube).map (fun s => ((fresh x T).sphere s,(fresh x T).height s)) =
    (x.primary.law.map fun ω => (x.sphere ω,x.height ω)).bind pairDraw := by
  have hp := (P589.surface_core κ x hx).1
  exact redrawn hT hl x.primary.law (((P589.surface_core κ x hx).2.2.1.prodMk (P704.height_measurable hx)).aemeasurable)
    (st := fun z : S09.SphereMarked × ℝ => z.1.1.1.1) (by fun_prop) onPair_measurable

theorem fresh_sphere_law : (x.primary.law.prod cube).map (fresh x T).sphere = (x.primary.law.map x.sphere).bind sphereDraw := by
  have hp := (P589.surface_core κ x hx).1
  exact redrawn hT hl x.primary.law (P589.surface_core κ x hx).2.2.1.aemeasurable
    (st := fun z : S09.SphereMarked => z.1.1.1) (by fun_prop) onSphere_measurable

theorem fresh_neutral : IsNeutralEmbedding (fresh x T) := by
  obtain ⟨hp, hm, _, q, hq, he⟩ := P589.surface_core κ x hx
  have hst : Measurable fun E : EmbeddedPart => E.1.1.1.1.1 := by fun_prop
  have hK : IsMarkovKernel (draw (fun E : EmbeddedPart => E.1.1.1.1.1) hst join) := draw_markov (hj := ⟨join_measurable⟩)
  refine ⟨draw (fun E : EmbeddedPart => E.1.1.1.1.1) hst join ∘ₖ q,inferInstance,?_⟩
  have h1 := redrawn hT hl x.primary.law (pair_aemeasurable hx)
    (st := fun v : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart => v.2.1.1.1.1.1) (hst.comp measurable_snd)
    (j := fun w => (w.1.1,join (w.1.2,w.2)))
    (measurable_fst.fst.prodMk (join_measurable.comp (measurable_fst.snd.prodMk measurable_snd)))
  rw [he] at h1
  have hprob : IsProbabilityMeasure (x.primary.law.map (neutralPast x)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  have h2 := h1.trans (neutral_draw _ measurable_fst q hst join_measurable)
  have h3 : (x.primary.law.prod cube).map (neutralPast (fresh x T)) = x.primary.law.map (neutralPast x) :=
    P599.map_pull measurePreserving_fst hm.aemeasurable
  exact h2.trans (congrArg (fun μ : Measure _ => μ ⊗ₘ _) h3.symm)

/-- The input law with new marks. -/
theorem fresh_input (h : FreeMarks (inputLaw x)) : inputLaw (fresh x T) = inputLaw x := by
  obtain ⟨hp, hi⟩ := P589.SurfaceInputMeasurable_of κ Ω x hx
  have hst : Measurable fun v : SurfaceInput => v.2.1.1.1.1.1 := by fun_prop
  have hj : Measurable fun w : SurfaceInput × Triple => withMarks w.1 w.2 := by unfold withMarks; fun_prop
  refine (redrawn hT hl x.primary.law hi hst hj).trans (Eq.trans ?_ h)
  change (inputLaw x).bind _ = _
  exact congrArg (Measure.bind (inputLaw x)) (funext fun v => draw_eq hst hj v)

end main
end CriticalFK.P1833
#print axioms CriticalFK.P1833.bare_spatial
#print axioms CriticalFK.P1833.fresh_neutral
#print axioms CriticalFK.P1833.fresh_input
#print axioms CriticalFK.P1833.fresh_pair_law
