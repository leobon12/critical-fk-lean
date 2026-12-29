import CriticalFK.P1704Marks
import CriticalFK.P1704Law
import CriticalFK.P1704Mean
import CriticalFK.P1704Free

/-! P1704: the surface with new marks, one stage at a time. The marks of the sphere and of all finite maps are drawn again, from the same
three uniform variables; then the finite marks converge to those of the sphere almost surely. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01 P1637

variable {Ω : Type} [MeasurableSpace Ω]

theorem coordinate_eq (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (t : ST1.Sphere) :
    primaryCoordinate p ω j t = chartOf (p.finite j ω) ((p.placement ω j).symm t) :=
  (P703.primary_spec p ω j t).trans (chart_eq _ _ _).symm

/-- The placed area of the stage j. -/
def placed (p : PrimaryData Ω) (j : ℕ) (ω : Ω) : Measure ST1.Sphere :=
  (ST1.area (mapOf (p.finite j ω)).val).map (p.placement ω j)

theorem placed_prob (p : PrimaryData Ω) (j : ℕ) (ω : Ω) : IsProbabilityMeasure (placed p j ω) :=
  (Measure.isProbabilityMeasure_map_iff (p.placement ω j).continuous.measurable.aemeasurable).2 inferInstance

theorem placed_measurable {p : PrimaryData Ω} (hf : ∀ j, Measurable (p.finite j)) (hc : HasMeasurableCharts p) (j : ℕ) :
    Measurable (placed p j) := by
  have e : placed p j = fun ω => movedArea (p.finite j ω,
      ⟨(primaryCoordinate p ω j).symm,(primaryCoordinate p ω j).symm.continuous⟩) := by
    funext ω
    refine congrArg (fun f => Measure.map f (ST1.area (mapOf (p.finite j ω)).val)) (funext fun q => ?_)
    change p.placement ω j q = (primaryCoordinate p ω j).symm (chartOf (p.finite j ω) q)
    rw [Homeomorph.eq_symm_apply, coordinate_eq, Homeomorph.symm_apply_apply]
  rw [e]
  exact movedArea_measurable.comp ((hf j).prodMk (hc j).2)

/-- The new marks of the stage j, in the old chart. -/
def points (p : PrimaryData Ω) (T : Measure ST1.Sphere → ℝ → ST1.Sphere) (j : ℕ) (s : Ω × (Fin 3 → ℝ)) (i : Fin 3) : ST1.Sphere :=
  primaryCoordinate p s.1 j (T (placed p j s.1) (s.2 i))

/-- **The surface with new marks.** -/
def fresh (x : RawSurfaceData Ω) (T : Measure ST1.Sphere → ℝ → ST1.Sphere) : RawSurfaceData (Ω × (Fin 3 → ℝ)) where
  primary := remarked (P599.pullData x.primary (x.primary.law.prod cube) Prod.fst)
    fun j s => newMarks (x.primary.finite j s.1) (points x.primary T j s)
  sphere s := (newPart T (embeddedPart x s.1) s.2).1.1
  height s := x.height s.1

theorem fresh_finite (x : RawSurfaceData Ω) (T : Measure ST1.Sphere → ℝ → ST1.Sphere) (j : ℕ) (s : Ω × (Fin 3 → ℝ)) :
    (fresh x T).primary.finite j s = redraw (x.primary.finite j s.1) (points x.primary T j s) := rfl

theorem fresh_part (x : RawSurfaceData Ω) (T : Measure ST1.Sphere → ℝ → ST1.Sphere) (s : Ω × (Fin 3 → ℝ)) :
    embeddedPart (fresh x T) s = newPart T (embeddedPart x s.1) s.2 := rfl

/-- The side which is marked on the sphere is the blue one. -/
theorem flag_false {x : RawSurfaceData Ω} (hx : Bare x) : ∀ᵐ ω ∂x.primary.law, (x.sphere ω).2.2 = false := by
  have hs : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
  have h1 : ∀ᵐ v ∂pairContinuumClass, v.1.2.2 = false :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun z : S09.SphereMarked => z.2.2 = false) (ae_restrict_mem hs)
  exact ae_of_ae_map (hx.sphere.prodMk hx.height).aemeasurable (hx.small.ae_le h1)

/-- A placement, before and after: the comparison of the marked maps, once the marks converge. -/
theorem spatial_of {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere} {s : Ω × (Fin 3 → ℝ)} (b : BareSpatial x s.1)
    (hflag : (x.sphere s.1).2.2 = false) (hp : ∀ j, S09.PositivePlacement (x.finiteMarked j s.1).1 (x.primary.placement s.1 j))
    (hm : ∀ i : Fin 3, Tendsto (fun j => (fresh x T).primary.placement s j (((fresh x T).primary.finite j s).2.1.1.2.val i)) atTop
      (𝓝 (((fresh x T).sphere s).1.2 i))) : (fresh x T).SpatialComparison s := by
  obtain ⟨-, b2, b3, b4, ⟨η, c1, c2, c3⟩, b6, b7, b8⟩ := b
  refine ⟨hp, b2, b3, b4, hm, ⟨η, c1, c2⟩, ⟨x.primary.placement s.1, η, hp, b2, b3, b4, c1, c2, c3, hm, fun flip => ?_, b7⟩, b8⟩
  have e : ((fresh x T).sphere s).2.2 = false := hflag
  rw [e]
  cases flip
  · exact b6 false
  · exact b6 true

section laws
variable {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere}
  (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
    (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
  (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
  (hf : ∀ j, Measurable (x.primary.finite j)) (hc : HasMeasurableCharts x.primary)
include hT hf hc

omit hT hf in
theorem coordinate_measurable (j : ℕ) {A : Type} [MeasurableSpace A] {o : A → Ω} {v : A → ST1.Sphere} (ho : Measurable o)
    (hv : Measurable v) : Measurable fun a => primaryCoordinate x.primary (o a) j (v a) := by
  have hev : Measurable fun q : C(ST1.Sphere,ST1.Sphere) × ST1.Sphere => q.1 q.2 :=
    (continuous_eval : Continuous fun q : C(ST1.Sphere,ST1.Sphere) × ST1.Sphere => q.1 q.2).measurable
  exact hev.comp (((hc j).1.comp ho).prodMk hv)

theorem points_meas (j : ℕ) : Measurable (points x.primary T j) :=
  measurable_pi_iff.2 fun i => coordinate_measurable hc j measurable_fst
    (points_measurable hT (placed_measurable hf hc j) (placed_prob _ j) i)

theorem finite_measurable (j : ℕ) : Measurable ((fresh x T).primary.finite j) :=
  redraw_measurable.comp (((hf j).comp measurable_fst).prodMk (points_meas hT hf hc j))

theorem charts_measurable : HasMeasurableCharts (fresh x T).primary := by
  have h1 : ∀ j, Measurable fun s : Ω × (Fin 3 → ℝ) => (⟨primaryCoordinate (fresh x T).primary s j,
      (primaryCoordinate (fresh x T).primary s j).continuous⟩ : C(ST1.Sphere,ST1.Sphere)) := fun j => by
    refine ContinuousMap.measurable_iff_eval.2 fun v => ?_
    have e : (fun s : Ω × (Fin 3 → ℝ) => primaryCoordinate (fresh x T).primary s j v) = fun s =>
        change (x.primary.finite j s.1,(points x.primary T j s,primaryCoordinate x.primary s.1 j v)) := by
      funext s
      rw [coordinate_eq, coordinate_eq x.primary]
      unfold change
      dsimp only
      rw [Homeomorph.symm_apply_apply]
      rfl
    change Measurable fun s : Ω × (Fin 3 → ℝ) => primaryCoordinate (fresh x T).primary s j v
    rw [e]
    exact change_measurable.comp (((hf j).comp measurable_fst).prodMk ((points_meas hT hf hc j).prodMk
      (coordinate_measurable hc j measurable_fst measurable_const)))
  exact fun j => ⟨h1 j,P589.measurable_inverse _ (h1 j)⟩

include hl

omit hf hc in
theorem stage_law (j : ℕ) (ω : Ω) : cube.map (fun u => newMarks (x.primary.finite j ω) (points x.primary T j (ω,u))) =
      ST1.markMeasure (mapOf (x.primary.finite j ω)).val ∧
    ∀ᵐ u ∂cube, Function.Injective (points x.primary T j (ω,u)) := by
  have hp := placed_prob x.primary j ω
  have h1 : Measurable (T (placed x.primary j ω)) := (hT Unit (fun _ => placed x.primary j ω) measurable_const fun _ => hp).comp
    (measurable_prodMk_left (x := ()))
  have h2 := newMarks_law (x.primary.finite j ω) (x.primary.placement ω j) h1 (hl _ hp)
  have e : ∀ u : Fin 3 → ℝ, points x.primary T j (ω,u) = fun i => chartOf (x.primary.finite j ω)
      ((x.primary.placement ω j).symm (T (placed x.primary j ω) (u i))) := fun u => funext fun i => coordinate_eq _ _ _ _
  simp only [e]
  exact h2

theorem finite_law [SFinite x.primary.law] {P : ℝ} (j : ℕ) (h : x.primary.law.map (x.primary.finite j) = pairLaw P) :
    (x.primary.law.prod cube).map ((fresh x T).primary.finite j) = pairLaw P := by
  have hm := finite_measurable hT hf hc j
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hgm : Measurable fun s => g ((fresh x T).primary.finite j s) := hg.comp hm
  rw [lintegral_map hg hm, lintegral_prod _ hgm.aemeasurable, ← pair_redraw P hg, ← h,
    lintegral_map (meanMarks_measurable hg) (hf j)]
  refine lintegral_congr fun ω => ?_
  unfold meanMarks
  rw [← (stage_law hT hl j ω).1]
  have h1 : Measurable fun m : Marks (x.primary.finite j ω) => g (remark (x.primary.finite j ω) m) :=
    hg.comp ((embed_measurable _ _ _).comp (measurable_id.prodMk measurable_const))
  have h2 : Measurable fun u : Fin 3 → ℝ => newMarks (x.primary.finite j ω) (points x.primary T j (ω,u)) :=
    (newAt_measurable _).comp (measurable_const.prodMk ((points_meas hT hf hc j).comp measurable_prodMk_left))
  exact (lintegral_map h1 h2).symm

end laws

end CriticalFK.P1704
