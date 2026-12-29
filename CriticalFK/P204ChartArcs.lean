import CriticalFK.P204ChartChange

noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

def chartPath (f : SphereMap) (s t u : ℝ) : Sph := f (cpt (s + u * t))
def chartArc (f : SphereMap) (s t : ℝ) : Curve := Curve.ofFun (chartPath f s t)

theorem chartPath_continuous {f : SphereMap} {U : Region}
    (hf : Extended f disc U) (s t : ℝ) : Continuous (chartPath f s t) :=
  hf.2.comp_continuous (Lib.N77_4Narrow.continuous_cpt.comp
    (continuous_const.add (continuous_id.mul continuous_const)))
    (fun _ => cpt_mem_closedDisc _)

theorem chartPath_injOn {f : SphereMap} (hf : InjOn f (closure disc))
    (s : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    InjOn (chartPath f s t) unitInterval := by
  intro u hu v hv he
  have he' := hf (cpt_mem_closedDisc (s + u * t)) (cpt_mem_closedDisc (s + v * t)) he
  have he'' : s + u * t = s + v * t := cpt_injective_short (by
    rw [abs_lt]
    constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]) he'
  nlinarith

theorem chartArc_trace {f : SphereMap} {U : Region} (hf : Extended f disc U)
    (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (chartArc f s t).trace = (f ∘ cpt) '' Icc s (s + t) := by
  rw [chartArc, Lib.N5_2.trace_ofFun (chartPath_continuous hf s t).continuousOn]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨s + u * t, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(v - s) / t, ⟨div_nonneg (by linarith [hv.1]) ht.le,
      (div_le_one ht).2 (by linarith [hv.2])⟩, ?_⟩
    unfold chartPath
    rw [div_mul_cancel₀ _ ht.ne']
    congr 2
    ring

theorem chartArc_openTrace {f : SphereMap} {U : Region} (hf : Extended f disc U)
    (hi : InjOn f (closure disc)) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (ht' : t < 2 * Real.pi) :
    (chartArc f s t).openTrace = (f ∘ cpt) '' Ioo s (s + t) := by
  rw [chartArc, Lib.N14_1FinTrcFwd.open_ofFun (chartPath_continuous hf s t).continuousOn
    (chartPath_injOn hi s ht ht')]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨s + u * t, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(v - s) / t, ⟨div_pos (by linarith [hv.1]) ht,
      (div_lt_one ht).2 (by linarith [hv.2])⟩, ?_⟩
    unfold chartPath
    rw [div_mul_cancel₀ _ ht.ne']
    congr 2
    ring

theorem chartArc_reparam {f g : SphereMap} {U : Region}
    (hf : Extended f disc U) {H : ℝ → ℝ} (hH : Continuous H) (hm : StrictMono H)
    (he : ∀ θ, g (cpt θ) = f (cpt (H θ))) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    chartArc g s t = chartArc f (H s) (H (s + t) - H s) := by
  let d := H (s + t) - H s
  have hd : 0 < d := sub_pos.2 (hm (by linarith))
  let φ := fun u => (H (s + u * t) - H s) / d
  have hφm : ∀ u ∈ unitInterval, φ u ∈ unitInterval := by
    intro u hu
    refine ⟨div_nonneg (sub_nonneg.2 (hm.monotone (by nlinarith [hu.1]))) hd.le,
      (div_le_one hd).2 ?_⟩
    exact sub_le_sub_right (hm.monotone (by nlinarith [hu.2])) _
  have hφc : ContinuousOn φ unitInterval :=
    ((hH.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
      continuous_const).div_const d |>.continuousOn
  have hφo : MonotoneOn φ unitInterval := by
    intro u _ v _ huv
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (hm.monotone (by nlinarith)) _) hd.le
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ, d, hd.ne']
  have h := Lib.N5_2.ofFun_comp (chartPath_continuous hf (H s) d).continuousOn
    hφm hφc hφo hφ0 hφ1
  change Curve.ofFun (chartPath g s t) = Curve.ofFun (chartPath f (H s) d)
  rw [← h]
  apply Lib.N5_2.ofFun_congr
  intro u _
  dsimp [chartPath, φ]
  rw [he, div_mul_cancel₀ _ hd.ne']
  congr 2
  ring

theorem chartArc_change {f g : SphereMap} {U : Region}
    (hf : Extended f disc U) (hg : Extended g disc U) {q : Sph} (hq : q ∉ U)
    (s : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    ∃ v w : ℝ, 0 < w ∧ w < 2 * Real.pi ∧ chartArc g s t = chartArc f v w := by
  obtain ⟨H, hH, hm, hp, he⟩ := chart_circle_change hf hg hq
  refine ⟨H s, H (s + t) - H s, sub_pos.2 (hm (by linarith)), ?_,
    chartArc_reparam hf hH hm he s ht⟩
  have h := hm (show s + t < s + 2 * Real.pi by linarith)
  rw [hp] at h
  linarith

theorem wall_left_omits_point {W : Wall} (hW : W.Valid) :
    sideChart W .left (cpt 0) ∉ W.left := by
  have hmem : sideChart W .left (cpt 0) ∈ W.loop.trace := by
    rw [← sideChart_circle_image hW]
    exact mem_image_of_mem _ (cpt_mem_circle 0)
  exact fun h => (connectedComponentIn_subset W.loop.traceᶜ W.leftPoint h) hmem

theorem directedOn_chartArc {W : Wall} (hW : W.Valid) {f : SphereMap}
    (hf : Extended f disc W.left) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (ht' : t < 2 * Real.pi) : DirectedOn W (chartArc f s t) := by
  obtain ⟨v, w, hw, hw', he⟩ := chartArc_change (P205.sideChart_spec hW .left).1
    hf (wall_left_omits_point hW) s ht ht'
  exact ⟨v, w, hw, hw', he⟩

end CriticalFK.P204
