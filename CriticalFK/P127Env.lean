import CriticalFK.P127Radial
import CriticalFK.P127Sum

/-! P127: the path infimum of the field `Yo` is positive. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 CriticalFK.S04 MoT.Anc MoT.S03F1 MoT.S03S2

theorem pos_Yo (hD : D4_6_proxy_repaired) (hW : U4_6_versions_repaired) (hC : U4_6_costs) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂stripNoiseLaw, 0 < low dWin ε (Yo ω) := by
  obtain ⟨R, mR, hR, hl⟩ := lat_rad
  set μ := gaussField hWin (pinKer kerH semi) with hμ
  let Φ : HField → HField := fun k => k + regular hWin fun z => -(R k (Real.log ‖z‖))
  have cR : ∀ k, ContinuousOn (fun z : ℂ => -(R k (Real.log ‖z‖))) (points hWin) := fun k =>
    ((log_cont (R k)).mono fun z hz => half_nz hz).neg
  have mΦ : Measurable Φ := by
    refine meas_add measurable_id (meas_reg ?_ fun k => loc_cont (cR k))
    have h : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
    exact (h.comp ((mR.comp measurable_fst).prodMk (Real.measurable_log.comp measurable_snd.norm))).neg
  have mm : Measurable (Prod.map id Φ : TwoSided × HField → TwoSided × HField) := measurable_id.prodMap mΦ
  have hlaw : stripNoiseLaw = (twoSided.prod μ).map (Prod.map id Φ) := by
    rw [← Measure.map_prod_map _ _ measurable_id mΦ, Measure.map_id]
    unfold stripNoiseLaw fieldSample
    rw [hR]
  let g : TwoSided × HField → Fld dWin := fun p => Yo (Prod.map id Φ p)
  have mg : Measurable g := measurable_Yo.comp mm
  have he : stripNoiseLaw.map Yo = (twoSided.prod μ).map g := by rw [hlaw, Measure.map_map measurable_Yo mm]; rfl
  have lh : LocGFF dWin ((twoSided.prod μ).map fun p => S03F1.comp dWin uncayley p.2) := by
    refine loc_comp conf_unc measurable_snd ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact loc_pinned .half semi_pin.1
  have hge : ∀ᵐ p ∂twoSided.prod μ, ∃ M : ℝ, ∀ z ∈ points dWin, -M ≤ -(R p.2 (tau z)) + vb p.1 (tau z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae QLE.Vd.ae_gd, Measure.quasiMeasurePreserving_snd.ae hl] with p hb ⟨N, hN⟩
    obtain ⟨C, hC⟩ := vb_ge hb
    refine ⟨N + C, fun z _ => ?_⟩
    have := (le_abs_self _).trans (hN (tau z))
    linarith [hC (tau z)]
  have hpos : ∀ᵐ p ∂twoSided.prod μ, 0 < low dWin ε (g p) := by
    refine weyl_pos hW (h := fun p : TwoSided × HField => S03F1.comp dWin uncayley p.2) (f := fun p z => -(R p.2 (tau z)) + vb p.1 (tau z))
      (M := fun p => if h : ∃ M : ℝ, ∀ z ∈ points dWin, -M ≤ -(R p.2 (tau z)) + vb p.1 (tau z) then h.choose else 0)
      ((measurable_comp conf_unc).comp measurable_snd) mg lh (he ▸ loc_Yo) (Eventually.of_forall fun p => ?_) ?_
      (Measure.quasiMeasurePreserving_snd.ae (pos_half hD hW hC hε))
    · have c1 : ContinuousOn (fun z => -(R p.2 (tau z))) (points dWin) := ((R p.2).continuous.comp_continuousOn cont_tau).neg
      have c2 : ContinuousOn (fun z => vb p.1 (tau z)) (points dWin) := (cont_vb _).comp_continuousOn cont_tau
      refine ⟨c1.add c2, ?_⟩
      rw [reg_add (loc_cont c1) (loc_cont c2), ← add_assoc]
      show S03F1.comp dWin uncayley (Φ p.2) + _ = _
      rw [comp_add conf_unc _ (cR p.2)]
      rfl
    · filter_upwards [hge] with p hp
      rw [dite_eq_left hp]; exact hp.choose_spec
  exact pos_law hD conn_disk hε mg measurable_Yo (he ▸ loc_Yo) he hpos

end CriticalFK.P127
