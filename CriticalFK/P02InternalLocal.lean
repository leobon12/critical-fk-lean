import CriticalFK.P02LocalLengths

/-! Internalization changes no sufficiently local distances. This argument
uses the local geodesic clause and remains valid on disconnected windows. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

theorem distance_le_curveLength_from_start (d : Distance U) (hd : IsLocalLengthMetric d)
    (p : C(unitInterval, U)) (t : unitInterval) : d (p 0, p t) ≤ curveLength d p := by
  rw [curveLength_eq_library d hd]
  have h1 := @LQGMetric.MetricGeometry.edist_le_curveLength U
    (metricSpace d hd).toPseudoEMetricSpace (extendCurve p) 0 t t.2.1
  have h2 := @LQGMetric.MetricGeometry.curveLength_mono U
    (metricSpace d hd).toPseudoEMetricSpace (extendCurve p) 0 t 0 1 le_rfl t.2.2
  change d (extendCurve p 0, extendCurve p (t : ℝ)) ≤ _ at h1
  simpa [extendCurve] using h1.trans h2

theorem distance_le_internalDistance (d : Distance U) (hd : IsLocalLengthMetric d)
    (A : Set U) (x y : U) : d (x, y) ≤ internalDistance d A x y := by
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  simpa only [h0, h1] using distance_le_curveLength_from_start d hd p 1

theorem internalDistance_locally_eq (d : Distance U) (hd : IsLocalLengthMetric d)
    (A : Set U) (hA : IsOpen A) (x : U) (hx : x ∈ A) :
    ∃ N ∈ 𝓝 x, N ⊆ A ∧ ∀ y ∈ N, ∀ z ∈ N, internalDistance d A y z = d (y, z) := by
  obtain ⟨G, hG, hxG, hgeo⟩ := hd.local_geodesic x
  obtain ⟨ε, hε, hball⟩ := (hd.topology (A ∩ G)).mp (hA.inter hG) x ⟨hx, hxG⟩
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  let δ : ℝ≥0∞ := (r : ℝ≥0∞) / 4
  have hδ : 0 < δ := ENNReal.div_pos hr.ne' (by norm_num)
  have h4δ : δ + δ + δ < ε := by
    dsimp [δ]
    calc
      (r : ℝ≥0∞) / 4 + r / 4 + r / 4 < r := by
        have hr' : (0 : NNReal) < r := by exact_mod_cast hr
        have ht : r / 4 + r / 4 + r / 4 < r := by
          apply NNReal.coe_lt_coe.mp
          simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
          have : (0 : ℝ) < r := by exact_mod_cast hr'
          linarith
        exact_mod_cast ht
      _ < ε := hrε
  have hδε : δ < ε := (le_add_right (le_add_right le_rfl)).trans_lt h4δ
  let N : Set U := {y | d (x, y) < δ}
  have hn : N ∈ 𝓝 x := by
    have ho : IsOpen N := isOpen_lt (d.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const
    exact ho.mem_nhds (by simpa [N, hd.metric.1] using hδ)
  have hNA : N ⊆ A ∩ G := fun y hy => hball (hy.trans hδε)
  refine ⟨N, hn, fun y hy => (hNA hy).1, fun y hy z hz => ?_⟩
  obtain ⟨p, h0, h1, hp, _⟩ := hgeo y (hNA hy).2 z (hNA hz).2
  have hdist : d (y, z) < δ + δ :=
    (hd.metric.2.2.2 y x z).trans_lt
      (ENNReal.add_lt_add (by simpa only [hd.metric.2.2.1 y x] using (show d (x, y) < δ from hy)) hz)
  have hpath : ∀ t, p t ∈ A := by
    intro t
    have hyt : d (y, p t) ≤ d (y, z) := by
      simpa only [h0, hp] using distance_le_curveLength_from_start d hd p t
    apply (hball ?_).1
    exact (hd.metric.2.2.2 x y (p t)).trans_lt
      ((ENNReal.add_lt_add hy (hyt.trans_lt hdist)).trans (by simpa [add_assoc] using h4δ))
  apply le_antisymm _ (distance_le_internalDistance d hd A y z)
  exact iInf_le_of_le p <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
    iInf_le_of_le hpath hp.le

end CriticalFK.P02
