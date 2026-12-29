import CriticalFK.P11CircleBumpDisk
import CriticalFK.P11CircleGeometry

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11
open LQGMetric.CircleAvg
open IGBlueprint.Lib IGBlueprint.Lib.N76_1Fin
open N76_1CircleIndex N76_1ZeroWidth

/-- A pushed nonnegative test is nonnegative, including outside the chart image. -/
theorem pushed_test_nonneg {U V : Window} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (φ : Test V) (ψ : Test U) (hφ : ∀ z, 0 ≤ φ z)
    (hs : tsupport (ψ : ℂ → ℝ) ⊆ F '' tsupport (φ : ℂ → ℝ))
    (hj : ∀ z ∈ points V, ψ (F z) * ‖deriv F z‖ ^ 2 = φ z) :
    ∀ z, 0 ≤ ψ z := by
  intro w
  by_cases hw : w ∈ tsupport (ψ : ℂ → ℝ)
  · obtain ⟨z, hz, rfl⟩ := hs hw
    have hzV := φ.tsupport_subset hz
    have hd : 0 < ‖deriv F z‖ ^ 2 := pow_pos
      (norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF hi hzV)) _
    exact nonneg_of_mul_nonneg_left ((hj z hzV).symm ▸ hφ z) hd
  · rw [image_eq_zero_of_notMem_tsupport hw]

theorem pushed_circle_pairing {U V : Window} {h : Fld U} (hh : ChartGood h)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {z : ℂ} {r ρ δ : ℝ} {n : ℕ}
    (hr : 0 < r) (hδ : 0 < δ) (hδr : δ + r < ρ)
    (hρ : closedBall z ρ ⊆ points V) (hn : bumpRadius n ≤ δ)
    (φ : Test V) (hφ : ∀ w, φ w = circBump n z r w) (ψ : Test U)
    (hψ0 : ∀ w, 0 ≤ ψ w)
    (hψs : tsupport (ψ : ℂ → ℝ) ⊆ F '' tsupport (φ : ℂ → ℝ))
    (hp : ∀ a : ℂ → ℝ, ∫ w, a w * ψ w = ∫ w, a (F w) * φ w) :
    h ψ = ∫ a : closedBall (0 : ℂ) δ,
      rawRead h (curve F (z + a.val) r) ∂bumpOnDisk n δ := by
  have : Nonempty (closedBall (0 : ℂ) δ) := ⟨⟨0, mem_closedBall_self hδ.le⟩⟩
  have := bumpOnDisk_probability hn
  obtain ⟨i, B, k, l, hc, hg, hbuf⟩ := circle_family_room hF hi hm hr hδ.le hδr hρ
  let c : closedBall (0 : ℂ) δ → CurveIndex := fun a => curve F (z + a.val) r
  let M : closedBall (0 : ℂ) δ × ℂ → ℂ := fun p => circleEval (c p.1, 0) p.2
  have hM : Measurable M := measurable_circle_eval hc
  have hMc : ∀ a s, (circleUnif 0 1).map (fun v => M (a, v)) =
      (circleUnif 0 1).map (circleEval (c a, s)) := fun _ _ => rfl
  have hφs : tsupport (φ : ℂ → ℝ) ⊆ closedBall z ρ := by
    rw [show (φ : ℂ → ℝ) = circBump n z r from funext hφ]
    exact (circle_bump_support n z hr.le).trans
      (closedBall_subset_closedBall (by linarith))
  have hψK : tsupport (ψ : ℂ → ℝ) ⊆ (carrier U ((B : ℝ) + 1) (aa k) : Set ℂ) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hψs hw
    exact buffer_sub_carrier (aa_pos k) (hbuf v (hφs hv))
  let Fm : ℂ → ℂ := (points V).piecewise F fun _ => 0
  have hFm : Measurable Fm := ContinuousOn.measurable_piecewise hF.continuousOn
    continuousOn_const V.isOpen.measurableSet
  have hFe : ∀ w ∈ points V, Fm w = F w := fun _ hw => piecewise_eq_of_mem _ _ _ hw
  have hd : (weight volume φ).map Fm = weight volume ψ := by
    apply density_map_of_pairing φ ψ
      (fun w => (hφ w) ▸ circle_bump_nonneg n z r w) hψ0
      (by simpa only [hφ] using integral_circBump n z r) hFm
    intro a
    rw [hp a]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    change a (F w) * φ w = a (Fm w) * φ w
    by_cases hw : w ∈ points V
    · rw [hFe w hw]
    · rw [image_eq_zero_of_notMem_tsupport (fun hs => hw (φ.tsupport_subset hs)),
        mul_zero, mul_zero]
  have hlaw : ((bumpOnDisk n δ).prod (circleUnif 0 1)).map M =
      volume.withDensity (fun w => ENNReal.ofReal (ψ w)) := by
    have he : ((bumpOnDisk n δ).prod (circleUnif 0 1)).map M =
        (((bumpOnDisk n δ).prod (circleUnif 0 1)).map
          (fun p : closedBall (0 : ℂ) δ × ℂ => z + p.1.val + r • p.2)).map Fm := by
      rw [Measure.map_map hFm (by fun_prop)]
      apply Measure.map_congr
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_unit_circle] with p hp
      have hb : closedBall z (δ + r) ⊆ points V :=
        (closedBall_subset_closedBall hδr.le).trans hρ
      change circleEval (curve F (z + p.1.val) r, 0) p.2 = Fm (z + p.1.val + r • p.2)
      rw [circle_eval_image hF hr.le hb p.1 hp, hFe]
      apply hb
      rw [mem_closedBall, dist_eq_norm, show z + p.1.val + r • p.2 - z = p.1.val + r • p.2 by abel]
      calc ‖p.1.val + r • p.2‖ ≤ ‖p.1.val‖ + ‖r • p.2‖ := norm_add_le _ _
        _ ≤ δ + r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, hp, mul_one]
          linarith [mem_closedBall_zero_iff.1 p.1.property]
    rw [he, circle_bump_disk_law hn]
    rw [show (circBump n z r : ℂ → ℝ) = φ from (funext hφ).symm]
    exact hd
  exact circle_probe_average hh (bumpOnDisk n δ) hc i B k l hg M hM hMc ψ hψ0 hψK hlaw

end CriticalFK.P11
