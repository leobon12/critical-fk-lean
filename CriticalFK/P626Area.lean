import CriticalFK.P291Bulk
import CriticalFK.P53Chart
import CriticalFK.P626Charts

/-! P626: area covariance for every ring chart on one good field.
The maps are allowed to have nonmeasurable junk values outside their domains;
measurability for pushforward is obtained from support of the area measure. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal

namespace CriticalFK.P626
open S49

/-- The setwise version of simultaneous critical covariance gives the exact
pushforward measure used by `LoopHole`, including restriction to the image. -/
theorem critical_area_map {U V : Window} {f : ℂ → ℂ}
    (hf : Conf f V U) {h : Fld U} (hh : P47.CriticalGood h) :
    (S41.area 2 (chg 2 V f h)).map f =
      (S41.area 2 h).restrict (f '' points V) := by
  rw [P291.area_two, P291.area_two]
  have hi := P87.source_inj hf
  have hp : points (win (f '' points V)) = f '' points V := hi.openI.interior_eq
  have hc : ConfOnto f V (win (f '' points V)) := by
    refine ⟨hf.diff, ?_⟩
    rw [hp]
    exact ⟨mapsTo_image _ _, hf.inj, surjOn_image _ _⟩
  apply P53.map_eq_of_conf_values hc (P47.criticalChaos_local _).1
  · rw [hp, Measure.restrict_apply hi.openI.measurableSet.compl,
      compl_inter_self, measure_empty]
  · intro B hBV hB
    rw [Measure.restrict_apply (hi.measurableSet hB hBV),
      inter_eq_left.mpr (image_mono hBV)]
    exact (P291.ag_chart hf hh).2 B hBV hB

/-- The pushed-forward area has the same total mass. -/
theorem critical_area_total {U V : Window} {f : ℂ → ℂ}
    (hf : Conf f V U) {h : Fld U} (hh : P47.CriticalGood h) :
    S41.area 2 (chg 2 V f h) univ = S41.area 2 h (f '' points V) := by
  have hm : AEMeasurable f (S41.area 2 (chg 2 V f h)) := by
    rw [P291.area_two]
    exact P53.aemeasurable_on_support (P47.criticalChaos_local _).1 hf.diff.continuousOn
  have he := congrArg (fun μ : Measure ℂ => μ univ) (critical_area_map hf hh)
  simpa only [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] using he

/-- An inner chart supplies precisely the area clause of `LoopHole.inner`. -/
theorem inner_area_map {W : Window} {L : ST3.Loop} {p : ℂ} {b : ℂ → ℂ}
    (hb : RingChart 0 (inside L) (flat L.trace) p b)
    (hsub : inside L ⊆ points W) {h : Fld W} (hh : P47.CriticalGood h) :
    (S41.area 2 (chg 2 pWin b h)).map b =
      (S41.area 2 h).restrict (inside L) := by
  have he := critical_area_map (ringChart_conf hb hsub) hh
  simpa only [P615.points_ringWin, hb.image] using he

/-- All collars of the outside satisfy the required area identity at once. -/
theorem rim_area_map {W : Window} {L : ST3.Loop} {p q : ℂ} {a : ℂ → ℂ}
    (ha : RingChart ‖q‖ (outside W L) (flat L.trace) p a)
    {h : Fld W} (hh : P47.CriticalGood h) :
    ∀ n, ‖q‖ ≤ radius n →
      (S41.area 2 (rimFields a q h n)).map a =
        (S41.area 2 h).restrict (a '' ring (radius n)) := by
  intro n hn
  rw [rimFields, if_pos hn]
  have he := critical_area_map (ringChart_conf_collar ha inter_subset_left hn) hh
  simpa only [P615.points_ringWin] using he

end CriticalFK.P626

#print axioms CriticalFK.P626.critical_area_map
#print axioms CriticalFK.P626.inner_area_map
#print axioms CriticalFK.P626.rim_area_map
