import CriticalFK.P02Length

/-! Local preservation of distances preserves all curve lengths and hence the
length metrics, without any connectedness or Greenian hypothesis. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U V : Window}

theorem curveLength_comp_eq_of_local (d : Distance U) (e : Distance V)
    (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
    (f : C(U, V))
    (hloc : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      e (f y, f z) = d (y, z)) (p : C(unitInterval, U)) :
    curveLength e (f.comp p) = curveLength d p := by
  rw [curveLength_eq_library e he, curveLength_eq_library d hd]
  apply @LQGMetric.MetricGeometry.curveLength_comp_eq_of_locally
    U (metricSpace d hd).toPseudoEMetricSpace
    V (metricSpace e he).toPseudoEMetricSpace f (extendCurve p) 0 1
  intro t _
  obtain ⟨N, hN, heq⟩ := hloc (extendCurve p t)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_extendCurve p).continuousAt.preimage_mem_nhds hN)
  exact ⟨ε, hε, fun s _ s' _ hs hs' => heq _ (hball hs) _ (hball hs')⟩

theorem distance_eq_of_local (d : Distance U) (e : Distance V)
    (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
    (f : U ≃ₜ V)
    (hloc : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      e (f y, f z) = d (y, z)) (x y : U) :
    e (f x, f y) = d (x, y) := by
  have hle : ∀ (d : Distance U) (e : Distance V)
      (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
      (f : U ≃ₜ V),
      (∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, e (f y, f z) = d (y, z)) →
      ∀ x y, e (f x, f y) ≤ d (x, y) := by
    intro d e hd he f hf x y
    rw [← hd.length]
    refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
    let q := (⟨f, f.continuous⟩ : C(U, V)).comp p
    rw [← curveLength_comp_eq_of_local d e hd he (⟨f, f.continuous⟩ : C(U, V)) hf p, ← he.length]
    exact iInf_le_of_le q <| iInf_le_of_le (congrArg f h0) <|
      iInf_le_of_le (congrArg f h1) <| iInf_le_of_le (fun _ => mem_univ _) le_rfl
  apply le_antisymm (hle d e hd he f hloc x y)
  have hback : ∀ z : V, ∃ N ∈ 𝓝 z, ∀ u ∈ N, ∀ v ∈ N,
      d (f.symm u, f.symm v) = e (u, v) := by
    intro z
    obtain ⟨N, hN, heq⟩ := hloc (f.symm z)
    refine ⟨f.symm ⁻¹' N, f.symm.continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
    intro u hu v hv
    simpa only [f.apply_symm_apply] using (heq _ hu _ hv).symm
  rw [← he.length]
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  let q := (⟨f.symm, f.symm.continuous⟩ : C(V, U)).comp p
  have hx : q 0 = x := by simp [q, h0]
  have hy : q 1 = y := by simp [q, h1]
  rw [← curveLength_comp_eq_of_local e d he hd (⟨f.symm, f.symm.continuous⟩ : C(V, U)) hback p,
    ← hd.length]
  exact iInf_le_of_le q <| iInf_le_of_le hx <| iInf_le_of_le hy <|
    iInf_le_of_le (fun _ => mem_univ _) le_rfl

end CriticalFK.P02
