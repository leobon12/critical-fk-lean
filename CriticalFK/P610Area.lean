import CriticalFK.S49Statements2
import CriticalFK.P468Nodes
import CriticalFK.P468Area
import CriticalFK.P291Bulk

/-! P610: transport of the area mark into a cell of the cutting tree. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P610

theorem area_off {U : Window} (h : Fld U) : S41.area 2 h (points U)ᶜ = 0 := by
  rw [P291.area_two]
  exact (P47.criticalChaos_local h).1

theorem measurable_area : Measurable (S41.area 2 : HField → Measure ℂ) := by
  have he : (S41.area 2 : HField → Measure ℂ) = S01.criticalChaos :=
    funext P291.area_two
  rw [he]
  exact P47.measurable_criticalChaos hWin

/-- A chart sends the area in its source to the restriction of the original area. -/
theorem area_chart {U V : Window} {h : Fld U} {f : ℂ → ℂ}
    (hh : P47.CriticalGood h) (hf : Conf f V U) :
    (S41.area 2 (chg 2 V f h)).map f = (S41.area 2 h).restrict (f '' points V) := by
  let W : Window := ⟨f '' points V, S03A4.conf_opn hf _ Subset.rfl V.isOpen⟩
  have honto : ConfOnto f V W :=
    ⟨hf.diff, ⟨fun z hz => mem_image_of_mem f hz, hf.inj, surjOn_image _ _⟩⟩
  refine P53.map_eq_of_conf_values honto (area_off _) ?_ ?_
  · rw [Measure.restrict_apply' (show MeasurableSet (f '' points V) from W.isOpen.measurableSet)]
    change (S41.area 2 h) ((f '' points V)ᶜ ∩ f '' points V) = 0
    simp
  · intro B hBV hB
    rw [P291.area_two, P291.area_two, P468.critical_area_values hh hf hB hBV]
    rw [Measure.restrict_apply' (show MeasurableSet (f '' points V) from W.isOpen.measurableSet)]
    exact congrArg (S01.criticalChaos h) (inter_eq_left.2 (image_mono hBV)).symm

theorem charted_region_open {x : S44.Duo} {v : S44.Node} (hv : P468.Charted x v) :
    IsOpen v.region := S03A4.conf_opn hv.conf _ Subset.rfl hWin.isOpen

theorem charted_area {x : S44.Duo} {v : S44.Node}
    (hh : P47.CriticalGood x.1) (hv : P468.Charted x v) :
    (S41.area 2 v.duo.1).map (localCoord v.chart) =
      (S41.area 2 x.1).restrict v.region := by
  rw [hv.field]
  exact area_chart hh hv.conf

/-- Both the inverse chart and its forward chart are measurable for their area measures. -/
theorem charted_inverse_measurable {x : S44.Duo} {v : S44.Node}
    (hv : P468.Charted x v) :
    AEMeasurable (Function.invFunOn (localCoord v.chart) H)
      ((S41.area 2 x.1).restrict v.region) := by
  let W : Window := ⟨v.region, charted_region_open hv⟩
  have honto : ConfOnto (localCoord v.chart) hWin W :=
    ⟨hv.conf.diff, ⟨fun z hz => mem_image_of_mem _ hz, hv.conf.inj, surjOn_image _ _⟩⟩
  exact (P53.conf_inverse_cont honto).aemeasurable W.isOpen.measurableSet

theorem charted_mark_integral {x : S44.Duo} {v : S44.Node}
    (hh : P47.CriticalGood x.1) (hv : P468.Charted x v)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in v.region, g (Function.invFunOn (localCoord v.chart) H u) ∂S41.area 2 x.1 =
      ∫⁻ z, g z ∂S41.area 2 v.duo.1 := by
  have mf : AEMeasurable (localCoord v.chart) (S41.area 2 v.duo.1) :=
    P53.aemeasurable_on_support (area_off _) hv.conf.diff.continuousOn
  have mg := hg.comp_aemeasurable (charted_inverse_measurable hv)
  rw [← charted_area hh hv] at mg ⊢
  refine (lintegral_map' mg mf).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [show ∀ᵐ z ∂S41.area 2 v.duo.1, z ∈ H from ae_iff.2 (area_off _)] with z hz
  change g (Function.invFunOn (localCoord v.chart) (points hWin) (localCoord v.chart z)) = g z
  rw [hv.conf.inj.leftInvOn_invFunOn hz]

theorem at_fiber {s : Side} {σ : List ℕ} {x : S44.Duo} {v : S44.Node}
    (hv : S44.cell s x σ = some v) : {u : ℂ | (x, u) ∈ S49.At s σ} = v.region := by
  ext u
  simp [S49.At, hv]

theorem content_fiber {s : Side} {σ : List ℕ} {x : S44.Duo} {v : S44.Node}
    (hv : S44.cell s x σ = some v) (u : ℂ) :
    S49.content s σ (x, u) =
      (S49.Reader.level s σ.length v.duo, Function.invFunOn (localCoord v.chart) H u) := by
  simp only [S49.content, hv, Option.elim_some]

/-- For a fixed original surface, the mark contributes exactly the area of its cell. -/
theorem cell_mark_integral {s : Side} {σ : List ℕ} {x : S44.Duo} {v : S44.Node}
    (hh : P47.CriticalGood x.1) (hv : S44.cell s x σ = some v)
    {g : S49.MDuo → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in {u : ℂ | (x, u) ∈ S49.At s σ}, g (S49.content s σ (x, u)) ∂S41.area 2 x.1 =
      ∫⁻ z, g (S49.Reader.level s σ.length v.duo, z) ∂S41.area 2 v.duo.1 := by
  simp only [at_fiber hv, content_fiber hv]
  exact charted_mark_integral hh (P468.cell_charted (s := s) (x := x) (σ := σ) hv)
    (hg.comp (measurable_const.prodMk measurable_id))

end CriticalFK.P610

#print axioms CriticalFK.P610.cell_mark_integral
