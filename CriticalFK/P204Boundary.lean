import CriticalFK.P205Side
import IGBlueprint.Lib.N29_5Uniformize
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N14_1FinTrcFwdChr

/-! The directed boundary arcs used by the component enumerator. -/
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P204
open S10

theorem cpt_mem_circle (u : ℝ) : cpt u ∈ unitCircle :=
  ⟨cis u, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I u), rfl⟩

theorem cpt_mem_closedDisc (u : ℝ) : cpt u ∈ closure disc :=
  Lib.ArcNonconstancy.unitCircle_subset (cpt_mem_circle u)

theorem cpt_injective_short {s t : ℝ} (h : |s - t| < 2 * Real.pi)
    (he : cpt s = cpt t) : s = t :=
  Lib.N29_5.cis_inj_of_lt h (OnePoint.coe_injective he)

theorem cpt_period (s : ℝ) : cpt (s + 2 * Real.pi) = cpt s := by
  unfold cpt cis
  congr 1
  rw [show (((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
    (s : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem circle_one_turn (s : ℝ) :
    unitCircle = cpt '' Icc s (s + 2 * Real.pi) := by
  refine Subset.antisymm ?_ (fun _ h => ?_)
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨toIcoMod Real.two_pi_pos s z.arg, ?_, ?_⟩
    · exact ⟨toIcoMod_mem_Ico Real.two_pi_pos s z.arg |>.1,
        (toIcoMod_mem_Ico Real.two_pi_pos s z.arg |>.2).le⟩
    · exact congrArg pt (Lib.N29_5.cis_toIcoMod s (mem_sphere_zero_iff_norm.1 hz))
  · rcases h with ⟨u, _, rfl⟩
    exact cpt_mem_circle u

def boundaryPath (W : Wall) (s t : ℝ) (u : ℝ) : Sph :=
  sideChart W .left (cpt (s + u * t))

theorem boundaryPath_continuous {W : Wall} (hW : W.Valid) (s t : ℝ) :
    Continuous (boundaryPath W s t) := by
  exact (P205.sideChart_spec hW .left).1.2.comp_continuous
    (Lib.N77_4Narrow.continuous_cpt.comp (continuous_const.add
      (continuous_id.mul continuous_const))) (fun u => cpt_mem_closedDisc _)

theorem boundaryPath_injOn {W : Wall} (hW : W.Valid) (s : ℝ) {t : ℝ}
    (ht : 0 < t) (ht' : t < 2 * Real.pi) : InjOn (boundaryPath W s t) unitInterval := by
  intro u hu v hv he
  have h1 := (P205.sideChart_spec hW .left).2
    (cpt_mem_closedDisc (s + u * t)) (cpt_mem_closedDisc (s + v * t)) he
  have h2 : s + u * t = s + v * t := cpt_injective_short (by
    rw [abs_lt]
    constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]) h1
  nlinarith

theorem directedOn_simple {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) : a.Simple := by
  obtain ⟨s, t, ht, ht', rfl⟩ := ha
  exact Lib.N11_3Fin.simple_ofFun (boundaryPath_continuous hW s t).continuousOn
    (boundaryPath_injOn hW s ht ht')

theorem directedOn_distinct_ends {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) : a.start ≠ a.finish := by
  intro he
  have : (0 : ℝ) = 1 := directedOn_simple hW ha
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he
  norm_num at this

theorem boundaryPath_trace {W : Wall} (hW : W.Valid) (s : ℝ) {t : ℝ}
    (ht : 0 < t) :
    (Curve.ofFun (boundaryPath W s t)).trace =
      (sideChart W .left ∘ cpt) '' Icc s (s + t) := by
  rw [Lib.N5_2.trace_ofFun (boundaryPath_continuous hW s t).continuousOn]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨s + u * t, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(v - s) / t, ⟨div_nonneg (by linarith [hv.1]) ht.le,
      (div_le_one ht).2 (by linarith [hv.2])⟩, ?_⟩
    unfold boundaryPath
    rw [div_mul_cancel₀ _ ht.ne']
    congr 2
    ring

theorem boundaryPath_openTrace {W : Wall} (hW : W.Valid) (s : ℝ) {t : ℝ}
    (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    (Curve.ofFun (boundaryPath W s t)).openTrace =
      (sideChart W .left ∘ cpt) '' Ioo s (s + t) := by
  rw [Lib.N14_1FinTrcFwd.open_ofFun (boundaryPath_continuous hW s t).continuousOn
    (boundaryPath_injOn hW s ht ht')]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨s + u * t, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(v - s) / t, ⟨div_pos (by linarith [hv.1]) ht,
      (div_lt_one ht).2 (by linarith [hv.2])⟩, ?_⟩
    unfold boundaryPath
    rw [div_mul_cancel₀ _ ht.ne']
    congr 2
    ring

theorem sideChart_circle_image {W : Wall} (hW : W.Valid) :
    sideChart W .left '' unitCircle = W.loop.trace := by
  obtain ⟨B, h⟩ := P205.side_twoSides hW .left
  rw [← Lib.N77_4Narrow.frontier_eq_image (P205.sideChart_spec hW .left).1,
    h.frontierA]

theorem directedOn_trace_subset {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) : a.trace ⊆ W.loop.trace := by
  obtain ⟨s, t, ht, _, rfl⟩ := ha
  change (Curve.ofFun (boundaryPath W s t)).trace ⊆ _
  rw [boundaryPath_trace hW s ht, ← sideChart_circle_image hW]
  rintro _ ⟨u, _, rfl⟩
  exact ⟨cpt u, cpt_mem_circle u, rfl⟩

theorem exists_complementaryArm {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) :
    ∃ b : Curve, DirectedOn W b ∧ b.start = a.finish ∧ b.finish = a.start ∧
      b.trace ∪ a.trace = W.loop.trace ∧ Disjoint a.openTrace b.openTrace := by
  obtain ⟨s, t, ht, ht', rfl⟩ := ha
  let a := Curve.ofFun (boundaryPath W s t)
  let b := Curve.ofFun (boundaryPath W (s + t) (2 * Real.pi - t))
  have hu : 0 < 2 * Real.pi - t := sub_pos.2 ht'
  have hu' : 2 * Real.pi - t < 2 * Real.pi := by linarith
  have ea := Lib.N11_3Fin.ends_ofFun (boundaryPath_continuous hW s t).continuousOn
  have eb := Lib.N11_3Fin.ends_ofFun
    (boundaryPath_continuous hW (s + t) (2 * Real.pi - t)).continuousOn
  refine ⟨b, ⟨s + t, 2 * Real.pi - t, hu, hu', rfl⟩, ?_, ?_, ?_, ?_⟩
  · change b.start = a.finish
    rw [eb.1, ea.2]
    simp [boundaryPath]
  · change b.finish = a.start
    rw [eb.2, ea.1]
    simp only [boundaryPath, one_mul, zero_mul, add_zero]
    rw [show s + t + (2 * Real.pi - t) = s + 2 * Real.pi by ring, cpt_period]
  · change b.trace ∪ a.trace = _
    rw [boundaryPath_trace hW (s + t) hu, boundaryPath_trace hW s ht,
      ← sideChart_circle_image hW, circle_one_turn s, image_image]
    have he : s + t + (2 * Real.pi - t) = s + 2 * Real.pi := by ring
    rw [he]
    ext z
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨u, ⟨by linarith [hu.1], hu.2⟩, rfl⟩
      · exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases h : u ≤ s + t
      · exact Or.inr ⟨u, ⟨hu.1, h⟩, rfl⟩
      · exact Or.inl ⟨u, ⟨(lt_of_not_ge h).le, hu.2⟩, rfl⟩
  · change Disjoint a.openTrace b.openTrace
    rw [boundaryPath_openTrace hW s ht ht', boundaryPath_openTrace hW (s + t) hu hu']
    refine disjoint_left.2 ?_
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have h1 := (P205.sideChart_spec hW .left).2
      (cpt_mem_closedDisc v) (cpt_mem_closedDisc u) he
    have h2 : v = u := cpt_injective_short (by
      rw [abs_lt]
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]) h1
    linarith [hu.2, hv.1]

/-- The epsilon-selected arm satisfies every clause of its specification. -/
theorem complementaryArm_spec {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) :
    DirectedOn W (complementaryArm W a) ∧
      (complementaryArm W a).start = a.finish ∧
      (complementaryArm W a).finish = a.start ∧
      (complementaryArm W a).trace ∪ a.trace = W.loop.trace ∧
      Disjoint a.openTrace (complementaryArm W a).openTrace :=
  Classical.epsilon_spec (exists_complementaryArm hW ha)

theorem complementaryArm_simple {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) : (complementaryArm W a).Simple :=
  directedOn_simple hW (complementaryArm_spec hW ha).1

theorem complementaryArm_in_slit {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) : (complementaryArm W a).openTrace ⊆ a.traceᶜ := by
  have hb := complementaryArm_spec hW ha
  have hs := complementaryArm_simple hW ha
  intro z hz hza
  have hends : z ≠ (complementaryArm W a).start ∧ z ≠ (complementaryArm W a).finish := by
    rw [Lib.N9_3Fin.openTrace_simple hs] at hz
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hz.2
  rcases Lib.N9_3Fin.trace_split a hza with hz' | rfl | rfl
  · exact hb.2.2.2.2.le_bot ⟨hz', hz⟩
  · exact hends.2 hb.2.2.1.symm
  · exact hends.1 hb.2.1.symm

end CriticalFK.P204
