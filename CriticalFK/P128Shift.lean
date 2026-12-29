import CriticalFK.P95Pin
import CriticalFK.S04DefsEstimates
import IGBlueprint.Lib.N27_3_FlatPieces
import IGBlueprint.Lib.N76_1FinDirCov
import MoT.S06O2S

/-! P128. Translation of the pinned Neumann field: seen from any `x` in `[-1,1]`, the field in the
disk of radius three has one and the same law. All readings are transported by deterministic rules. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04

/-- The observation disk. -/
abbrev obs : Window := ballW 0 3

/-- The field seen from `x`. -/
def seen (x : ℝ) (h : PlaneField) : Fld obs := pullAdd obs (fun z => z + (x : ℂ)) (fun _ => 0) h

lemma conf_shift (x : ℝ) (U V : Window) (h : MapsTo (fun z : ℂ => z + (x : ℂ)) (points V) (points U)) :
    Conf (fun z : ℂ => z + (x : ℂ)) V U :=
  ⟨(differentiable_id.add_const _).differentiableOn, fun _ _ _ _ e => add_right_cancel e, h⟩

lemma conf_seen (x : ℝ) : Conf (fun z : ℂ => z + (x : ℂ)) obs ⊤ :=
  conf_shift x _ _ fun _ _ => mem_univ _

lemma measurable_seen (x : ℝ) : Measurable (seen x) :=
  Lib.N25_6.measurable_pullAdd_window (conf_seen x).diff (conf_seen x).inj (conf_seen x).maps
    continuousOn_const

lemma kernel_shift {x : ℝ} (hx : x ∈ enlargedInterval) {z w : ℂ} (hz : z ∈ points obs)
    (hw : w ∈ points obs) : pinnedKernel (z + x) (w + x) = pinnedKernel z w := by
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
  have a : ∀ u : ℂ, u ∈ points obs → max 4 ‖u + x‖ = 4 ∧ max 4 ‖u‖ = 4 := fun u hu => by
    have h1 : ‖u‖ < 3 := by simpa [obs, ballW, points] using hu
    exact ⟨max_eq_left (by linarith [norm_add_le u (x : ℂ)]), max_eq_left (by linarith)⟩
  unfold pinnedKernel S03F1.kerH
  rw [(a z hz).1, (a z hz).2, (a w hw).1, (a w hw).2]
  have e1 : z + (x : ℂ) - (w + x) = z - w := by ring
  have e2 : z + (x : ℂ) - star (w + (x : ℂ)) = z - star w := by
    rw [star_add]
    have : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    rw [this]; ring
  rw [e1, e2]

lemma pinned_gauss : S03F1.IsGauss ⊤ pinnedKernel pinnedLaw id := by
  have hh : S03F1.IsFree ⊤ S03F1.kerC S01.wholePlaneLaw id :=
    (S03F1.free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1
  obtain ⟨-, X, -, hg⟩ := S03F1.free_pin .plane P95.circ4_isPin hh
  have he := hg.even P95.star_top le_rfl P95.ker_pin4 P95.pin4_star
  rw [← P95.pinnedKernel_eq] at he
  exact S03F1.isGauss_id.2 (S03F1.isGaussField_of_exists he)

/-- The field seen from `x` is Gaussian with the same kernel. -/
lemma seen_gauss {x : ℝ} (hx : x ∈ enlargedInterval) :
    S03F1.IsGauss obs pinnedKernel pinnedLaw (seen x) := by
  obtain ⟨T, h1, h2⟩ := S06O2.push_rule (conf_seen x)
  refine ⟨pinned_gauss.prob, (measurable_seen x).aemeasurable, fun φ => ?_⟩
  have e1 : ∀ h : PlaneField, seen x h φ = h (T φ) := fun h => by
    unfold seen
    rw [h1 (fun _ => 0) continuousOn_const]; simp
  simp only [e1]
  refine (pinned_gauss.char (T φ)).trans ?_
  congr 1
  unfold S03F1.pair
  have e2 : ∀ u, ∫ w, pinnedKernel u w * T φ u * T φ w =
      (∫ w, pinnedKernel u (w + x) * φ w) * T φ u := fun u => by
    rw [← h2 (pinnedKernel u) φ, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun w => by
      show pinnedKernel u w * T φ u * T φ w = pinnedKernel u w * T φ w * T φ u; ring)
  simp_rw [e2]
  rw [h2 (fun u => ∫ w, pinnedKernel u (w + x) * φ w) φ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (∫ w, pinnedKernel (z + x) (w + x) * φ w) * φ z = ∫ w, pinnedKernel z w * φ z * φ w
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show pinnedKernel (z + x) (w + x) * φ w * φ z = pinnedKernel z w * φ z * φ w
  by_cases hz : z ∈ points obs
  · by_cases hw : w ∈ points obs
    · rw [kernel_shift hx hz hw]; ring
    · rw [S03F1.test_off φ hw]; ring
  · rw [S03F1.test_off φ hz]; ring

/-- **One law from every centre.** -/
theorem seen_law {x : ℝ} (hx : x ∈ enlargedInterval) :
    pinnedLaw.map (seen x) = pinnedLaw.map (seen 0) := by
  rw [(seen_gauss hx).map_eq, (seen_gauss (x := 0) (by constructor <;> norm_num)).map_eq]

lemma scalarLimit_congr {a b : ℕ → ℝ} (h : a =ᶠ[atTop] b) : scalarLimit a = scalarLimit b := by
  by_cases ha : ∃ v, Tendsto a atTop (𝓝 v)
  · obtain ⟨v, hv⟩ := ha
    rw [Lib.N76_1CirclePatch.scalarLimit_eq hv, Lib.N76_1CirclePatch.scalarLimit_eq (hv.congr' h)]
  · have hb : ¬ ∃ v, Tendsto b atTop (𝓝 v) := fun ⟨v, hv⟩ => ha ⟨v, hv.congr' h.symm⟩
    simp only [scalarLimit, dite_eq_right ha, dite_eq_right hb]

lemma kernel_circle_shift (e r : ℝ) (x : ℝ) (w : ℂ) :
    Lib.N76_1CircleRead.circleKernel e ((x : ℂ), r) (w + x) =
      Lib.N76_1CircleRead.circleKernel e (0, r) w := by
  have : (fun t : ℝ => Lib.N76_1CircleRead.scaledBump e (w + x - circleMap (x : ℂ) r t)) =
      fun t : ℝ => Lib.N76_1CircleRead.scaledBump e (w - circleMap 0 r t) := by
    funext t
    congr 1
    simp only [circleMap]; ring
  exact congrArg (fun f : ℝ → ℝ => (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, f t) this

/-- The circle averages of the field seen from `x`. -/
lemma circle_seen (x : ℝ) (h : PlaneField) {r : ℝ} (hr : 0 < r) (hr3 : r < 3) :
    quantumCircle (seen x h) 0 r = quantumCircle h (x : ℂ) r := by
  obtain ⟨T, hs, h1, -, h3⟩ := Lib.N4_6FieldCompose.pullAdd_rule (b := fun _ => 0)
    (conf_seen x).diff (conf_seen x).inj (conf_seen x).maps continuousOn_const
  have hd : ∀ z : ℂ, deriv (fun z : ℂ => z + (x : ℂ)) z = 1 := fun z => by simp
  refine scalarLimit_congr ?_
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.2 hr3))] with n hn
  have hsub : Metric.closedBall (0 : ℂ) (r + ((n : ℝ) + 1)⁻¹) ⊆ points obs := fun z hz => by
    have : ‖z‖ ≤ r + ((n : ℝ) + 1)⁻¹ := by simpa using hz
    show z ∈ Metric.ball (0 : ℂ) 3
    rw [mem_ball_zero_iff]; linarith
  have hsub' : Metric.closedBall (x : ℂ) (r + ((n : ℝ) + 1)⁻¹) ⊆ points (⊤ : Window) :=
    fun _ _ => mem_univ _
  unfold circleTerm
  rw [ite_eq_left ⟨hr, hsub⟩, ite_eq_left ⟨hr, hsub'⟩]
  have e1 : T (circleTest (U := obs) 0 r n) = circleTest (U := ⊤) (x : ℂ) r n := by
    ext u
    have e2 : circleTest (U := ⊤) (x : ℂ) r n u = circleTest (U := obs) 0 r n (u - x) := by
      rw [Lib.N76_1Fin.circleTest_apply hr hsub', Lib.N76_1Fin.circleTest_apply hr hsub,
        ← kernel_circle_shift _ _ x, sub_add_cancel]
    rw [e2]
    by_cases hu : u - x ∈ points obs
    · have := h3 (circleTest (U := obs) 0 r n) (u - x) hu
      simpa [hd] using this
    · rw [S03F1.test_off _ hu]
      refine image_eq_zero_of_notMem_tsupport fun h' => hu ?_
      obtain ⟨z, hz, e⟩ := hs _ h'
      rw [← e]; simpa using hz
  unfold seen
  rw [h1, e1]; simp

end CriticalFK.P128
