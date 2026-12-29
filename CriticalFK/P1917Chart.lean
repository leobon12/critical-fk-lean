import CriticalFK.P1874Plan
import CriticalFK.P1602Fields
import CriticalFK.P356Zoom
import CriticalFK.P65InvariantVersion

/-! P1917: places in the chart of new marks. The place y becomes `back m y`; fields zoomed twice are fields zoomed once, so
the local fields and `Good` at the place are the same in both charts. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1917
open I01 P567 P1874

theorem conf_affine (z : ℂ) {a : ℂ} (ha : a ≠ 0) : MoT.Conf (fun w : ℂ => z + a * w) (⊤ : Window) (⊤ : Window) :=
  ⟨by fun_prop, fun u _ v _ h => mul_left_cancel₀ ha (add_left_cancel h), fun _ _ => trivial⟩

theorem local_top (J : S10.AuxiliaryField) : (S10.localField ⊤ J : S10.AuxiliaryField) = J := by
  change reduceField _ (restrictField ⊤ J.rep) = _
  rw [P701.restrict_top]; exact Lib.N21_2Fin.reduce_rep S10.commonPeriod_pos _

theorem zoom_zoom (z z' : ℂ) {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) (F : FieldPair) :
    zoomFields z' a' 0 (zoomFields z a 0 F) = zoomFields (z + a * z') (a * a') 0 F := by
  have e : (fun w : ℂ => z + a * w) ∘ (fun w => z' + a' * w) = fun w => z + a * z' + a * a' * w := by
    funext w; simp only [Function.comp]; ring
  have hn : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp ⊤ _ (shift (MoT.S03F1.comp ⊤ _ F.1) _)) _ = shift (MoT.S03F1.comp ⊤ _ F.1) _
    rw [P53.comp_shift (conf_affine z' ha'), P348.comp_comp (conf_affine z ha) (conf_affine z' ha'), e, P356.shift_shift]
    congr 1
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 ha')]
    ring
  · change S10.scalarPullback ⊤ ⊤ _ (S10.localField ⊤ (S10.scalarPullback ⊤ ⊤ _ (S10.localField ⊤ F.2))) =
      S10.scalarPullback ⊤ ⊤ _ (S10.localField ⊤ F.2)
    rw [local_top (S10.scalarPullback ⊤ ⊤ _ (S10.localField ⊤ F.2)), P1602.pull_comp hn hn (conf_affine z ha) (conf_affine z' ha'), e]

/-- The place y in the chart in which m.1, m.2 are 0 and 1. -/
def back (m : ℂ × ℂ) (y : Place) : Place := ((y.1 - m.1) / (m.2 - m.1), y.2 / (m.2 - m.1))

theorem back_measurable : Measurable fun p : Place × (ℂ × ℂ) => back p.2 p.1 := by
  unfold back; fun_prop

variable {m : ℂ × ℂ} {y : Place}

theorem back_ne (hm : m.1 ≠ m.2) (hy : y.2 ≠ 0) : (back m y).2 ≠ 0 := div_ne_zero hy (sub_ne_zero.2 hm.symm)

theorem back_fst (hm : m.1 ≠ m.2) : m.1 + (m.2 - m.1) * (back m y).1 = y.1 := by
  have := sub_ne_zero.2 hm.symm
  simp only [back]; field_simp; ring

theorem back_snd (hm : m.1 ≠ m.2) : (m.2 - m.1) * (back m y).2 = y.2 := by
  have := sub_ne_zero.2 hm.symm
  simp only [back]; field_simp

theorem zoom_back (hm : m.1 ≠ m.2) (hy : y.2 ≠ 0) (F : FieldPair) :
    zoomFields (back m y).1 (back m y).2 0 (redrawn m F) = zoomFields y.1 y.2 0 F := by
  rw [redrawn, zoom_zoom _ _ (sub_ne_zero.2 hm.symm) (back_ne hm hy), back_fst hm, back_snd hm]

theorem wide_back {t : ℝ} (m : ℂ × ℂ) (y : Place) (hm : m.1 ≠ m.2) : wideChart t (back m y) = back m (wideChart t y) := by
  have := sub_ne_zero.2 hm.symm
  simp only [wideChart, back]
  refine Prod.ext ?_ ?_
  · simp only; ring
  · simp only; ring

theorem wide_ne {t : ℝ} (ht : 0 < t) (hy : y.2 ≠ 0) : (wideChart t y).2 ≠ 0 :=
  div_ne_zero hy (by exact_mod_cast ht.ne')

theorem good_back {t : ℝ} (ht : 0 < t) (hm : m.1 ≠ m.2) (hy : y.2 ≠ 0) (F : FieldPair) :
    Good t (back m y) (redrawn m F) ↔ Good t y F := by
  unfold Good
  rw [wide_back m y hm, zoom_back hm (wide_ne ht hy)]

/-- The pairs of place and new marks for which the marks are off the large disk of the place. -/
def offMarks (t : ℝ) : Set (Place × (ℂ × ℂ)) := {p | p.1.2 ≠ 0 ∧ p.2.1 ≠ p.2.2 ∧
  8 * (‖p.1.2‖ / t) < ‖p.2.1 - (p.1.1 + 10 * p.1.2)‖ ∧ 8 * (‖p.1.2‖ / t) < ‖p.2.2 - (p.1.1 + 10 * p.1.2)‖}

theorem offMarks_measurable (t : ℝ) : MeasurableSet (offMarks t) := by
  have h1 : MeasurableSet {p : Place × (ℂ × ℂ) | p.1.2 ≠ 0} := measurable_fst.snd (measurableSet_singleton (0:ℂ)).compl
  have h2 : MeasurableSet {p : Place × (ℂ × ℂ) | p.2.1 ≠ p.2.2} := (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl
  have h3 : MeasurableSet {p : Place × (ℂ × ℂ) | 8 * (‖p.1.2‖ / t) < ‖p.2.1 - (p.1.1 + 10 * p.1.2)‖} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h4 : MeasurableSet {p : Place × (ℂ × ℂ) | 8 * (‖p.1.2‖ / t) < ‖p.2.2 - (p.1.1 + 10 * p.1.2)‖} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

theorem free_back {t : ℝ} (ht : 0 < t) (h : (y, m) ∈ offMarks t) : back m y ∈ freePlaces t := by
  obtain ⟨hy, hm, h1, h2⟩ := h
  simp only at hy hm h1 h2
  have hd := sub_ne_zero.2 hm.symm
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have key : ∀ w ∈ Metric.closedBall (10:ℂ) 8, ‖y.2 / t * (w - 10)‖ ≤ 8 * (‖y.2‖ / t) := fun w hw => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_comm]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  refine ⟨back_ne hm hy, ⟨isCompact_closedBall _ _, fun h => ?_, fun h => ?_⟩, (isCompact_closedBall _ _).image (by fun_prop), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at h; norm_num at h
  · rw [Metric.mem_closedBall, dist_eq_norm] at h; norm_num at h
  · rintro ⟨w, hw, h⟩
    refine absurd (key w hw) (not_le.2 ?_)
    have e : y.2 / t * (w - 10) = m.1 - (y.1 + 10 * y.2) := by
      rw [wide_back m y hm] at h
      simp only [back, wideChart] at h
      field_simp at h ⊢
      linear_combination h
    rwa [e]
  · rintro ⟨w, hw, h⟩
    refine absurd (key w hw) (not_le.2 ?_)
    have e : y.2 / t * (w - 10) = m.2 - (y.1 + 10 * y.2) := by
      rw [wide_back m y hm] at h
      simp only [back, wideChart] at h
      field_simp at h ⊢
      linear_combination h
    rwa [e]

/-- Far marks are off the disk. -/
theorem off_of_far {t : ℝ} (hy : y.2 ≠ 0) : ∃ R : ℝ, ∀ m : ℂ × ℂ, m.1 ≠ m.2 → R < ‖m.1‖ → R < ‖m.2‖ → (y, m) ∈ offMarks t := by
  refine ⟨8 * (‖y.2‖ / t) + ‖y.1 + 10 * y.2‖, fun m hm h1 h2 => ⟨hy, hm, ?_, ?_⟩⟩
  · have := norm_sub_norm_le m.1 (y.1 + 10 * y.2); simp only; linarith
  · have := norm_sub_norm_le m.2 (y.1 + 10 * y.2); simp only; linarith

/-- The change of the chart keeps the null sets of places. -/
theorem back_null (hm : m.1 ≠ m.2) {N : Set Place} (hN : MeasurableSet N) (h : spots N = 0) : spots (back m ⁻¹' N) = 0 := by
  have hd := sub_ne_zero.2 hm.symm
  have hd' : (m.2 - m.1)⁻¹ ≠ 0 := inv_ne_zero hd
  have m1 : Measurable fun w : ℂ => (w - m.1) / (m.2 - m.1) := by fun_prop
  have m2 : Measurable fun w : ℂ => w / (m.2 - m.1) := by fun_prop
  have q2 : (volume : Measure ℂ).map (fun w : ℂ => w / (m.2 - m.1)) ≪ volume := by
    have := (P65.quasiMeasurePreserving_complex_mul hd').absolutelyContinuous
    simpa [div_eq_mul_inv, mul_comm] using this
  have q1 : (volume : Measure ℂ).map (fun w : ℂ => (w - m.1) / (m.2 - m.1)) ≪ volume := by
    have e : (volume : Measure ℂ).map (fun w : ℂ => (w - m.1) / (m.2 - m.1)) = volume.map fun w : ℂ => w / (m.2 - m.1) := by
      rw [← (measurePreserving_sub_right (volume : Measure ℂ) m.1).map_eq, Measure.map_map m2 (by fun_prop),
        (measurePreserving_sub_right (volume : Measure ℂ) m.1).map_eq]
      rfl
    rw [e]; exact q2
  have q : (volume : Measure Place).map (back m) ≪ volume := by
    change ((volume : Measure ℂ).prod (volume : Measure ℂ)).map (Prod.map (fun w : ℂ => (w - m.1) / (m.2 - m.1)) fun w : ℂ => w / (m.2 - m.1)) ≪ _
    rw [← Measure.map_prod_map _ _ m1 m2]
    exact q1.prod q2
  have h2 := q (spots_ac h)
  have mb : Measurable (back m) := m1.prodMap m2
  rw [Measure.map_apply mb hN] at h2
  exact spots_ac' h2

end CriticalFK.P1917
#print axioms CriticalFK.P1917.free_back
