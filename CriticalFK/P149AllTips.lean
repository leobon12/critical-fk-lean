import CriticalFK.P149Tips
import CriticalFK.P149ParentMass
import CriticalFK.P149Contacts

/-! All tip and target generators, on one event of the geometric coupling.
Only the direct horizontal links remain in the contact reduction. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S07

theorem zero_tip_parameter {v : CornerPath} (h : CornerRegular v)
    (u : Occurrence v) (hu : IsTipCopy v 0 u) : u.val.2 = 1 := by
  rcases hu.2 with hu | hu
  · simpa only [P142.contourBefore_eq, P142.B_zero] using hu
  · rw [P142.contourAfter_eq,
      P142.A_zero fun n => (P142.W_time h.2.1 n).imp_right And.left] at hu
    exact hu

theorem parent_tip_points_equal (d : S05.MarkedD) (L R : ℝ)
    (hm : ((d.1.1.2.2 : Measure ℂ) univ).toReal = L + R)
    (hp : 0 < L + R) :
    (parentComponent d).point false L = (parentComponent d).point true R := by
  change S04.boundaryLabel _ _ (-L / ((d.1.1.2.2 : Measure ℂ) univ).toReal) =
    S04.boundaryLabel _ _ (R / ((d.1.1.2.2 : Measure ℂ) univ).toReal)
  rw [hm]
  have he : R / (L + R) = -L / (L + R) + 1 := by
    field_simp [hp.ne']
    ring
  rw [he, P91.label_add_one]

theorem zero_tip_images_equal (γ : ℝ) (p : CutSample)
    (h : CornerRegular (branchPath (cutReadout γ p)))
    (hm : ((p.1.1.1.2.2 : Measure ℂ) univ).toReal =
      ((cutReadout γ p).exploration.lengths.val 0).1 +
      ((cutReadout γ p).exploration.lengths.val 0).2)
    (u w : Occurrence (branchPath (cutReadout γ p)))
    (hu : IsTipCopy (branchPath (cutReadout γ p)) 0 u)
    (hw : IsTipCopy (branchPath (cutReadout γ p)) 0 w) :
    occurrenceImage (cutReadout γ p) u = occurrenceImage (cutReadout γ p) w := by
  have h0 := h.2.2.2.1 0 (by simpa using h.1)
  have he := parent_tip_points_equal p.1 _ _ hm (add_pos h0.1 h0.2)
  have hu1 := zero_tip_parameter h u hu
  have hw1 := zero_tip_parameter h w hw
  simp only [occurrenceImage, hu1, hw1, le_refl, ↓reduceIte, contourHeight, one_mul]
  cases ha : u.val.1 <;> cases hb : w.val.1
  · rfl
  · exact he
  · exact he.symm
  · rfl

theorem geometric_limit_tip_images {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q) :
    ∀ᵐ w ∂Q, ∀ t u v, IsTipCopy (branchPath (limitBranch w)) t u →
      IsTipCopy (branchPath (limitBranch w)) t v →
      occurrenceImage (limitBranch w) u = occurrenceImage (limitBranch w) v := by
  filter_upwards [geometric_limit_cornerRegular h, geometric_limit_parent_mass h] with w hr hm
  intro t u v hu hv
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with ht | ht
  · subst t
    exact zero_tip_images_equal 2 w.2 hr hm u v hu hv
  · exact positive_tip_images_equal _ hr ht u v hu hv

theorem geometric_limit_target_images {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q) :
    ∀ᵐ w ∂Q, ∀ u v, IsTargetCopy (branchPath (limitBranch w)) u →
      IsTargetCopy (branchPath (limitBranch w)) v →
      occurrenceImage (limitBranch w) u = occurrenceImage (limitBranch w) v := by
  filter_upwards [geometric_limit_cornerRegular h] with w hr
  intro u v hu hv
  exact (cutReadout_target_image 2 w.2 hr u hu).trans
    (cutReadout_target_image 2 w.2 hr v hv).symm

theorem geometric_limit_contacts_of_direct {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q)
    (hd : ∀ᵐ w ∂Q, ∀ u v, DirectLink (branchPath (limitBranch w)) u v →
      occurrenceImage (limitBranch w) u = occurrenceImage (limitBranch w) v) :
    ∀ᵐ w ∂Q, ∀ u v, Contact (branchPath (limitBranch w)) u v →
      occurrenceImage (limitBranch w) u = occurrenceImage (limitBranch w) v := by
  filter_upwards [hd, geometric_limit_tip_images h, geometric_limit_target_images h]
    with w hd ht he
  exact contact_images_of_generators _ hd ht he

end CriticalFK.P149
