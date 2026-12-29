import CriticalFK.P1349TraceMove
import CriticalFK.P1166Interior

/-! P1349: **the angular trace exists**. In a system which is Gibbs with one root, the marked lift of
an experiment has the height of its cell as trace, whenever the cell avoids the root. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1349
open S10 P206 P1018 P1183 P1206 P1065 P1207 IGBlueprint.Lib

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
local instance : Nonempty WallSample := ⟨(reduceField commonPeriod 0, fun _ => none)⟩

variable {ρ : Measure WallSample} {s : Side}

/-- The part of the event of an experiment where the cell avoids `b`. -/
def away (H : Half ρ s) (b : ST3.Sphere) : Set WallSample :=
  H.B ∩ {x | b ∉ (H.wall x).side s}

theorem measurableSet_avoid (b : ST3.Sphere) (s : Side) :
    MeasurableSet {W : S10.Wall | b ∉ W.side s} := by
  induction b using OnePoint.rec with
  | coe z => exact (P209.measurableSet_side z s).compl
  | infty => exact (P1166.measurableSet_pole_side s).compl

theorem away_meas (H : Half ρ s) (b : ST3.Sphere) : MeasurableSet[H.𝓑] (away H b) :=
  @MeasurableSet.inter _ H.𝓑 _ _ H.mB (H.mwall (measurableSet_avoid b s))

theorem leB (H : Half ρ s) : H.𝓑 ≤ Prod.instMeasurableSpace := H.le.trans H.leC

theorem wall_meas (H : Half ρ s) : Measurable H.wall := H.mwall.mono (leB H) le_rfl

theorem half_inner [IsFiniteMeasure ρ] (H : Half ρ s) (b : ST3.Sphere) :
    InnerChar (ρ.restrict (away H b)) H.wall H.K s := by
  intro E hE φ hφ
  have h1 : MeasurableSet[H.𝓑] (H.wall ⁻¹' E ∩ away H b) :=
    @MeasurableSet.inter _ H.𝓑 _ _ (H.mwall hE) (away_meas H b)
  rw [Measure.restrict_restrict (wall_meas H hE), H.condB _ h1 (fun x hx => hx.2.1) φ]
  refine setIntegral_congr_ae (leB H _ h1) ?_
  filter_upwards [H.mean] with x hx hxE
  rw [(hx hxE.2.1 φ (hφ _ hxE.1)).1]

/-- **The trace exists.** -/
theorem half_trace {b : ST3.Sphere} [IsProbabilityMeasure ρ] (h : RootLaw b ρ) (H : Half ρ s) :
    ∀ᵐ x ∂ρ, x ∈ away H b →
      AngularTrace (H.K x) (sideChart (H.wall x) s) ((H.wall x).datum s) := by
  have hA : MeasurableSet (away H b) := leB H _ (away_meas H b)
  have hs : StandardBorelSpace WallSample := inferInstance
  have hW := wall_meas H
  have hv : ∀ᵐ x ∂ρ.restrict (away H b), (H.wall x).Valid ∧ b ∉ (H.wall x).side s ∧
      b ∉ (H.wall x).loop.trace := by
    filter_upwards [ae_restrict_of_ae h.valid, ae_restrict_of_ae h.avoids, ae_restrict_mem hA]
      with x h1 h2 h3
    have h4 := H.occurs x h3.1
    exact ⟨P202.valid_of h1 h4, h3.2, h2 _ h4⟩
  rw [← ae_restrict_iff' hA]
  have hI := half_inner H b
  induction b using OnePoint.rec with
  | infty =>
    have h1 := ae_trace_core (s := s) hW H.mK (hv.mono fun x hx =>
      ⟨hx.1, side_disk hx.1 hx.2.1 hx.2.2⟩) hI
    filter_upwards [h1, hv] with x h1 h2
    refine h1 _ ?_
    rw [sphere_side h2.2.1]
    exact (P205.sideChart_spec h2.1 s).1
  | coe z =>
    let g : Generator := .affine 1 (-z) one_ne_zero
    let i : Generator := .inversion
    have gz : g.homeo (pt z) = pt 0 := by
      show pt (1 * z + -z) = pt 0
      rw [one_mul, add_neg_cancel]
    have i0 : i.homeo (pt 0) = pole := Lib.SphereTopology.invert_pt_zero
    -- the readings exist
    let J₁ : AuxiliaryField → AuxiliaryField := fun J => full (chartTransport g J)
    have hJ : ∀ᵐ J ∂auxiliaryLaw, (P1065.Regular (J₁ J) ∧ chartPart (J₁ J) = chartTransport g J) ∧
        P1065.Regular (full (chartTransport i (J₁ J))) ∧
        chartPart (full (chartTransport i (J₁ J))) = chartTransport i (J₁ J) := by
      refine ((ae_reg g).and (ae_part g)).and ?_
      have h1 := (ae_reg i).and (ae_part i)
      rw [← map_mv g] at h1
      exact ae_of_ae_map (measurable_mv g).aemeasurable h1
    let k₁ : WallSample → PlaneField := fun x => mvF g (H.K x)
    let k₂ : WallSample → PlaneField := fun x => mvF i (k₁ x)
    have hext : ∀ᵐ x ∂ρ.restrict (away H (OnePoint.some z)), Ext g (H.K x) (k₁ x) ∧ Ext i (k₁ x) (k₂ x) := by
      refine ae_restrict_of_ae ?_
      have h1 := hJ
      rw [← h.field] at h1
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with x hx
      obtain ⟨m, hm, hl⟩ := lift_read (H.lift x) hx.1.1 hx.1.2
      obtain ⟨m', hm', -⟩ := lift_read hl hx.2.1 hx.2.2
      have e1 : k₁ x = m := hm.eq
      have e2 : k₂ x = m' := by show mvF i (k₁ x) = m'; rw [e1]; exact hm'.eq
      rw [e2, e1]
      exact ⟨hm, hm'⟩
    have mk₂ : Measurable k₂ := (measurable_mvF i).comp ((measurable_mvF g).comp H.mK)
    let W₁ : WallSample → S10.Wall := fun x => mapWall g.homeo (H.wall x)
    let W₂ : WallSample → S10.Wall := fun x => mapWall i.homeo (W₁ x)
    have mW₁ : Measurable W₁ := (P1063.measurable_mapWall g.homeo).comp hW
    have mW₂ : Measurable W₂ := (P1063.measurable_mapWall i.homeo).comp mW₁
    have hv₁ : ∀ᵐ x ∂ρ.restrict (away H (OnePoint.some z)), (W₁ x).Valid ∧ pt 0 ∉ (W₁ x).side s ∧
        pt 0 ∉ (W₁ x).loop.trace ∧ (W₁ x).side s = g.homeo '' (H.wall x).side s := by
      filter_upwards [hv] with x hx
      have e := side_mapWall' g hx.1 s
      refine ⟨P204.wallImage_valid g.homeo hx.1, ?_, ?_, e⟩
      · rw [e, ← gz, g.homeo.injective.mem_set_image]; exact hx.2.1
      · rw [trace_map, ← gz, g.homeo.injective.mem_set_image]; exact hx.2.2
    have hv₂ : ∀ᵐ x ∂ρ.restrict (away H (OnePoint.some z)), (W₂ x).Valid ∧
        S43.BoundedDisk (sideWindow (W₂ x) s) ∧ pole ∉ (W₂ x).side s ∧
        (W₂ x).side s = i.homeo '' (W₁ x).side s := by
      filter_upwards [hv₁] with x hx
      have e := side_mapWall' i hx.1 s
      have hv := P204.wallImage_valid i.homeo hx.1
      have hp : pole ∉ (W₂ x).side s := by
        rw [e, ← i0, i.homeo.injective.mem_set_image]; exact hx.2.1
      refine ⟨hv, side_disk hv hp ?_, hp, e⟩
      show pole ∉ (mapWall i.homeo (W₁ x)).loop.trace
      rw [trace_map, ← i0, i.homeo.injective.mem_set_image]; exact hx.2.2.1
    have c1 : InnerChar _ W₁ k₁ s := inner_avoid (hv₁.mono fun x hx => hx.2.1)
      (inner_step g hW (hv.mono fun x hx => hx.1) (hext.mono fun x hx => hx.1) hI)
    have c2 : InnerChar _ W₂ k₂ s := inner_fill mW₂ mk₂ (hv₂.mono fun x hx => hx.2.1.2)
      (hext.mono fun x hx => hx.2.2)
      (inner_step i mW₁ (hv₁.mono fun x hx => hx.1) (hext.mono fun x hx => hx.2) c1)
    have h1 := ae_trace_core (s := s) mW₂ mk₂ (hv₂.mono fun x hx => ⟨hx.1, hx.2.1⟩) c2
    filter_upwards [h1, hv, hv₁, hv₂, hext] with x h1 h2 h3 h4 h5
    have hF := (P205.sideChart_spec h2.1 s).1
    have hF₁ := P1198.ext_push g hF
    have hF₂ := P1198.ext_push i hF₁
    refine trace_pull' g h5.1 hF (trace_pull' i h5.2 hF₁ (h1 _ ?_))
    rw [sphere_side h4.2.2.1, h4.2.2.2, h3.2.2.2]
    exact hF₂

end CriticalFK.P1349
