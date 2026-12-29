import CriticalFK.P165Corner
import CriticalFK.P143Transfer

/-! One coordinate of the raw pair: survival up to `t` is locally constant in the start. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P751
open F04 P143

/-- Survival of one coordinate, read at rational times. -/
def Side (t : ℝ≥0) (x : ℝ) (a : ℝ≥0 → ℝ) : Prop :=
  0 < x + a t ∧ ∃ m : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → 1 / ((m : ℝ) + 1) ≤ x + a q

theorem side_iff {t : ℝ≥0} {x e : ℝ} {a : ℝ≥0 → ℝ} (he : 0 < e)
    (h : ∀ s ≤ t, e ≤ |x + a s|) :
    Side t x a ↔ 0 < x + a t ∧ ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → 0 < x + a q := by
  refine and_congr_right fun _ => ⟨?_, fun hq => ?_⟩
  · rintro ⟨m, hm⟩ q hq
    exact lt_of_lt_of_le (by positivity) (hm q hq)
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
    refine ⟨m, fun q hq' => hm.le.trans ?_⟩
    have := h q hq'
    rwa [abs_of_pos (hq q hq')] at this

theorem pos_iff_of_close {x y b e : ℝ} (h : e ≤ |x + b|) (hd : |y - x| ≤ e / 2)
    (he : 0 < e) : 0 < y + b ↔ 0 < x + b := by
  rw [abs_le] at hd
  constructor
  · intro hy
    by_contra hx
    rw [abs_of_nonpos (not_lt.1 hx)] at h
    linarith
  · intro hx
    rw [abs_of_pos hx] at h
    linarith

theorem abs_of_close {x y b e : ℝ} (h : e ≤ |x + b|) (hd : |y - x| ≤ e / 2) :
    e / 2 ≤ |y + b| := by
  have := abs_sub_abs_le_abs_sub (x + b) (y + b)
  rw [show x + b - (y + b) = -(y - x) by ring, abs_neg] at this
  linarith

theorem side_close {t : ℝ≥0} {x y e : ℝ} {a : ℝ≥0 → ℝ} (he : 0 < e)
    (h : ∀ s ≤ t, e ≤ |x + a s|) (hd : |y - x| ≤ e / 2) : Side t y a ↔ Side t x a := by
  rw [side_iff he h, side_iff (half_pos he) fun s hs => abs_of_close (h s hs) hd]
  exact and_congr (pos_iff_of_close (h t le_rfl) hd he)
    (forall₂_congr fun q hq => pos_iff_of_close (h q hq) hd he)

theorem survives_side (t : ℝ≥0) (z : ℝ × ℝ) (w : CadlagPath) :
    P165.Survives t (z, w) ↔ Side t z.1 (Jumps.leftPath w).val ∧
      Side t z.2 (Jumps.rightPath w).val := by
  constructor
  · rintro ⟨h0, m, hm⟩
    exact ⟨⟨h0.1, m, fun q hq => (hm q hq).1⟩, ⟨h0.2, m, fun q hq => (hm q hq).2⟩⟩
  · rintro ⟨⟨h1, m, hm⟩, ⟨h2, n, hn⟩⟩
    refine ⟨⟨h1, h2⟩, max m n, fun q hq => ⟨le_trans ?_ (hm q hq), le_trans ?_ (hn q hq)⟩⟩
    · exact one_div_le_one_div_of_le (by positivity)
        (by have : (m : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_left m n
            linarith)
    · exact one_div_le_one_div_of_le (by positivity)
        (by have : (n : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_right m n
            linarith)

theorem measurableSet_side (t : ℝ≥0) (x : ℝ) : MeasurableSet {a : SP | Side t x a.val} := by
  have he : {a : SP | Side t x a.val} = {a : SP | 0 < x + a.val t} ∩
      ⋃ m : ℕ, ⋂ q : ℚ≥0, ⋂ _ : (q : ℝ≥0) ≤ t,
        {a : SP | 1 / ((m : ℝ) + 1) ≤ x + a.val q} := by
    ext a; simp [Side]
  rw [he]
  exact (measurableSet_lt measurable_const (measurable_const.add (measurable_eval t))).inter
    (.iUnion fun m => .iInter fun q => .iInter fun _ =>
      measurableSet_le measurable_const (measurable_const.add (measurable_eval _)))

/-- Almost every scalar path keeps a distance from the level `-x` on compact times. -/
theorem ae_separated {μ : Measure SP} (hμ : IsC μ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ∀ᵐ a ∂μ, ∃ e : ℝ, 0 < e ∧ ∀ s ≤ t, e ≤ |x + a.val s| := by
  letI := hμ.prob
  filter_upwards [Boundary.scalar_avoids_all_times hμ.levy measurable_joint
    (fun a => a.property) hμ.law (a := -x) (neg_ne_zero.2 hx.ne')] with a ha
  obtain ⟨e, he, h⟩ := ha.2 t
  exact ⟨e, he, fun s hs => by simpa only [sub_neg_eq_add, add_comm] using h s hs⟩

/-- The density converges for almost every raw path. -/
theorem ae_density_tendsto {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) {zn : ℕ → ℝ × ℝ} (hlim : Tendsto zn atTop (𝓝 z)) (t : ℝ≥0) :
    ∀ᵐ w ∂P, Tendsto (fun n => P165.density t (zn n, w)) atTop (𝓝 (P165.density t (z, w))) := by
  filter_upwards [Boundary.raw_axes_avoided hP hz] with w hw
  obtain ⟨e, he, h⟩ := hw.2 t
  have h1 : Tendsto (fun n => (zn n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hlim
  have h2 : Tendsto (fun n => (zn n).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hlim
  have hev : ∀ᶠ n in atTop, |(zn n).1 - z.1| ≤ e / 2 ∧ |(zn n).2 - z.2| ≤ e / 2 := by
    filter_upwards [Metric.tendsto_nhds.1 h1 _ (half_pos he),
      Metric.tendsto_nhds.1 h2 _ (half_pos he)] with n a b
    rw [Real.dist_eq] at a b
    exact ⟨a.le, b.le⟩
  have hiff : ∀ᶠ n in atTop, (P165.Survives t (zn n, w) ↔ P165.Survives t (z, w)) := by
    filter_upwards [hev] with n hn
    rw [survives_side, survives_side]
    exact and_congr (side_close he (fun s hs => (h s hs).1) hn.1)
      (side_close he (fun s hs => (h s hs).2) hn.2)
  by_cases hs : P165.Survives t (z, w)
  · have hq : z + w.val t ∈ positiveQuadrant := hs.1
    have hv : Tendsto (fun n => ENNReal.ofReal (((zn n).1 + (zn n).2) ^ 2 *
        (1 / (((zn n).1 + (w.val t).1) + ((zn n).2 + (w.val t).2)) ^ 2))) atTop
        (𝓝 (ENNReal.ofReal ((z.1 + z.2) ^ 2 *
          (1 / ((z.1 + (w.val t).1) + (z.2 + (w.val t).2)) ^ 2)))) := by
      refine ENNReal.tendsto_ofReal (((h1.add h2).pow 2).mul (tendsto_const_nhds.div
        (((h1.add_const _).add (h2.add_const _)).pow 2) ?_))
      exact pow_ne_zero 2 (add_pos hq.1 hq.2).ne'
    have hd (y : ℝ × ℝ) (hy : P165.Survives t (y, w)) : P165.density t (y, w) =
        ENNReal.ofReal ((y.1 + y.2) ^ 2 *
          (1 / ((y.1 + (w.val t).1) + (y.2 + (w.val t).2)) ^ 2)) := by
      have hy' : translatedPath y w t ∈ positiveQuadrant := hy.1
      simp only [P165.density, if_pos hy, cornerH, if_pos hy']
      rfl
    rw [hd z hs]
    refine hv.congr' ?_
    filter_upwards [hiff] with n hn
    exact (hd _ (hn.2 hs)).symm
  · have h0 : P165.density t (z, w) = 0 := by simp only [P165.density, if_neg hs]
    rw [h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hiff] with n hn
    simp only [P165.density, if_neg (fun hh => hs (hn.1 hh))]

end CriticalFK.P751
