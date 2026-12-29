import CriticalFK.P1083Windows
import CriticalFK.P1024Plan

/-! Two independent inputs: a point-branch moment bound and a deterministic
geometric comparison on the almost-sure valid disk tree. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1083
open S10 P203

/-- Use P38.exists_uniform_radius_contraction (P38RadiusContraction.lean)
and P38.decreasing_scale_occupation_ae_bound (P38RenewalBound.lean) for a
first-moment bound. P38RadiusStep.lean and P38RadiusOccupation.lean show the
route, but currently have an uncompiled P38PointRadius dependency; use the
local branchRadius instead. Expand the square into ordered visit pairs,
restarting with P38.pointFunction_expectation_le (P38PointExpectation.lean).
The guard makes points outside U harmless. -/
def Gap1 : Prop := S43.U6_1a →
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (U : Window), S43.BoundedDisk U → ∀ (c : ℝ) (z : ℂ) (a b : ℝ),
      0 < a → q * b ≤ a →
      (∫⁻ k, (occupation U c z a b k) ^ 2 ∂gffLaw U (fun _ => c)) ≤ C

/-- Use P203.wallCounting_signedDiskSystem (P203SignedCounting.lean)
to sum over active nonempty addresses. On the valid tree, a counted loop's
bounded Jordan interior equals its node domain; P39.component_eq_inside
and P203.open_set_eq_component_frontier identify the component.
P38.point_node_unique and P38.pointAddress_length inject counted addresses
into the branch through the fixed point. Match conformal radii by rmap
uniqueness, then compare the sums. -/
def Gap2 : Prop := S43.U6_1a →
  ∀ (U : Window), S43.BoundedDisk U → ∀ (c q : ℝ) (i : WindowIndex),
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      wallCounting (signedDiskSystem U c k) (shapeWindow q i) ≤
        occupation U c (rationalPoint i.1) (i.2.1 : ℝ) (i.2.2.1 : ℝ) k

theorem disk_second_moment (h1 : Gap1) (h2 : Gap2) (hF : S43.U6_1a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (U : Window), S43.BoundedDisk U → ∀ (c : ℝ) (i : WindowIndex),
        (∫⁻ k, (wallCounting (signedDiskSystem U c k) (shapeWindow q i)) ^ 2
          ∂gffLaw U (fun _ => c)) ≤ C := by
  obtain ⟨q, hq0, hq1, C, hC, hb⟩ := h1 hF
  refine ⟨q, hq0, hq1, C, hC, ?_⟩
  intro U hU c i
  by_cases ha : 0 < (i.2.1 : ℝ)
  · by_cases hqa : q * (i.2.2.1 : ℝ) ≤ (i.2.1 : ℝ)
    · refine (lintegral_mono_ae ?_).trans
        (hb U hU c (rationalPoint i.1) _ _ ha hqa)
      filter_upwards [h2 hF U hU c q i] with k hk
      exact pow_le_pow_left' hk 2
    · have he : shapeWindow q i = ∅ := by
        ext W
        simp [shapeWindow, hqa]
      simp [he]
  · have he : shapeWindow q i = ∅ := by
      ext W
      simp [shapeWindow, ha]
    simp [he]

theorem mixed_second_moment (hF : S43.U6_1a) (q : ℝ) (C : ℝ≥0∞)
    (hb : ∀ (U : Window), S43.BoundedDisk U → ∀ (c : ℝ) (i : WindowIndex),
      (∫⁻ k, (wallCounting (signedDiskSystem U c k) (shapeWindow q i)) ^ 2
        ∂gffLaw U (fun _ => c)) ≤ C)
    (p : Bool) (R : ℕ) (i : WindowIndex) :
    (∫⁻ x, (wallCounting x.2 (shapeWindow q i)) ^ 2 ∂mixedDiskSamples p R) ≤
      (1 / 2 : ℝ≥0∞) * C + (1 / 2 : ℝ≥0∞) * C := by
  have hm : Measurable (fun x : Fld (fieldBall R) × WallSystem =>
      (wallCounting x.2 (shapeWindow q i)) ^ 2) :=
    (((Measure.measurable_coe (measurableSet_shapeWindow q i)).comp
      measurable_wallCounting).comp measurable_snd).pow_const 2
  rw [mixedDiskSamples, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure,
    lintegral_map hm (measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 _),
    lintegral_map hm (measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 _)]
  exact add_le_add (mul_le_mul le_rfl (hb _ (fieldBall_boundedDisk R) _ i) bot_le bot_le)
    (mul_le_mul le_rfl (hb _ (fieldBall_boundedDisk R) _ i) bot_le bot_le)

theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P1024.Gap1 := by
  intro hF p
  obtain ⟨q, hq0, hq1, C, hC, hb⟩ := disk_second_moment h1 h2 hF
  obtain ⟨e, he⟩ := exists_surjective_nat WindowIndex
  refine ⟨fun m => shapeWindow q (e m), ?_, ?_⟩
  · intro m
    refine ⟨measurableSet_shapeWindow q (e m),
      ⟨(e m).2.2.2, shapeWindow_spatial q (e m)⟩,
      (1 / 2 : ℝ≥0∞) * C + (1 / 2 : ℝ≥0∞) * C, ?_, ?_⟩
    · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hC,
        ENNReal.mul_lt_top (by norm_num) hC⟩
    · intro R
      exact mixed_second_moment hF q C hb p R (e m)
  · intro W hW hp
    obtain ⟨i, hi⟩ := shapeWindow_cover hq0 hq1 W hW hp
    obtain ⟨m, rfl⟩ := he i
    exact ⟨m, hi⟩

end CriticalFK.P1083
