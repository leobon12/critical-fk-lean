import CriticalFK.P653PlanDefs
import CriticalFK.P156Sums

/-! P1270: a continuous test for a jump of side `a` from near one down to a height between
`l` and `2 l`, and the lower bound of its rate near the start. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1270
open F04 S07 P156

/-- The other side. -/
def ot : Side → Side | .left => .right | .right => .left

lemma sum_eq (a : Side) (y : ℝ × ℝ) : y.1 + y.2 = coordinate a y + coordinate (ot a) y := by
  cases a
  · rfl
  · exact add_comm _ _

lemma quad_iff (a : Side) (y : ℝ × ℝ) :
    y ∈ positiveQuadrant ↔ 0 < coordinate a y ∧ 0 < coordinate (ot a) y := by
  cases a
  · rfl
  · exact and_comm

/-- The test: down by one half at least, to a height at least `l`, in the open quadrant. -/
def F (a : Side) (l : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  cl (16 * (coordinate a x.1 - coordinate a x.2) - 8) *
    (cl (2 * (coordinate a x.2 / l) - 2) * cl (2 * (coordinate (ot a) x.2 / l)))

def G (a : Side) (l : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := F a l x / (max (x.2.1 + x.2.2) l) ^ 2

variable {a : Side} {l : ℝ}

lemma F_nonneg (x : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ F a l x :=
  mul_nonneg (cl_nonneg _) (mul_nonneg (cl_nonneg _) (cl_nonneg _))

lemma F_le (x : (ℝ × ℝ) × (ℝ × ℝ)) : F a l x ≤ 1 :=
  (mul_le_of_le_one_left (mul_nonneg (cl_nonneg _) (cl_nonneg _)) (cl_le _)).trans
    ((mul_le_of_le_one_left (cl_nonneg _) (cl_le _)).trans (cl_le _))

/-- What a nonzero value says. -/
lemma F_ne (hl : 0 < l) {x : (ℝ × ℝ) × (ℝ × ℝ)} (h : F a l x ≠ 0) :
    1 / 2 ≤ coordinate a x.1 - coordinate a x.2 ∧ l ≤ coordinate a x.2 ∧
      0 < coordinate (ot a) x.2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    exact h (mul_eq_zero_of_left (cl_zero (by linarith [not_le.1 hc])) _)
  · by_contra hc
    refine h (mul_eq_zero_of_right _ (mul_eq_zero_of_left (cl_zero ?_) _))
    have : coordinate a x.2 / l < 1 := (div_lt_one hl).2 (not_le.1 hc)
    linarith
  · by_contra hc
    refine h (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (cl_zero ?_)))
    have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hl.le
    linarith

lemma continuous_F : Continuous (F a l) := by
  have h1 := continuous_cl
  have h2 := continuous_coordinate a
  have h3 := continuous_coordinate (ot a)
  unfold F; fun_prop

lemma test (hl : 0 < l) (hl1 : l ≤ 1) (a : Side) : Test a (1 / 2) (1 / l ^ 2) (F a l) (G a l) := by
  have hl2 : 1 ≤ 1 / l ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hl.le hl1
  have hm : ∀ y : ℝ × ℝ, 0 < max (y.1 + y.2) l := fun y => lt_max_of_lt_right hl
  have G0 : ∀ x y, F a l (x, y) = 0 → G a l (x, y) = 0 := fun x y h => by rw [G, h, zero_div]
  refine ⟨by norm_num, continuous_F, continuous_F.div (by fun_prop) fun x => (pow_pos (hm _) 2).ne',
    fun x y => ⟨F_nonneg _, (F_le _).trans hl2⟩, fun x y => ⟨div_nonneg (F_nonneg _) (sq_nonneg _), ?_⟩,
    fun x y => ?_, fun x y h => G0 _ _ ?_, fun x y h => G0 _ _ ?_⟩
  · exact div_le_div₀ zero_le_one (F_le _) (by positivity) (pow_le_pow_left₀ hl.le (le_max_right _ _) 2)
  · by_cases h : F a l (x, y) = 0
    · rw [h, G0 _ _ h, zero_mul]
    · obtain ⟨-, h1, h2⟩ := F_ne hl h
      have h3 : l ≤ y.1 + y.2 := by rw [sum_eq a]; dsimp only at h1 h2; linarith
      have h4 : 0 < y.1 + y.2 := hl.trans_le h3
      change _ = F a l (x, y) / (max (y.1 + y.2) l) ^ 2 * _
      rw [max_eq_left h3]; field_simp
  · by_contra hc
    have h1 := (F_ne hl hc).1
    rw [coordinate_sub, abs_lt] at h
    dsimp only at h1
    linarith [h.1]
  · by_contra hc
    obtain ⟨-, h1, h2⟩ := F_ne hl hc
    exact h ((quad_iff a y).2 ⟨hl.trans_le h1, h2⟩)

lemma coordinate_ot_sw (a : Side) (ξ : ℝ × ℝ) : coordinate (ot a) (sw a ξ) = ξ.2 := by cases a <;> rfl

lemma coordinate_add (a : Side) (x y : ℝ × ℝ) :
    coordinate a (x + y) = coordinate a x + coordinate a y := by cases a <;> rfl

/-- The rate is at least `1 / (64 l)` when the sides are near `(1 - l, l)`. -/
lemma rate (hl : 0 < l) (hl1 : l ≤ 1 / 8) (a : Side) {x : ℝ × ℝ}
    (h1 : |coordinate a x - (1 - l)| ≤ l / 4) (h2 : |coordinate (ot a) x - l| ≤ l / 4) :
    ENNReal.ofReal (1 / (64 * l)) ≤ ENNReal.ofReal (KG a (G a l) x) := by
  rw [(test hl (by linarith) a).ofReal_KG]
  rw [abs_le] at h1 h2
  set c := coordinate a x with hc
  set d := coordinate (ot a) x with hd
  have hI : ∀ u ∈ Icc (3 * l / 2 - c) (2 * l - c), ENNReal.ofReal (1 / (32 * l ^ 2)) ≤
      ENNReal.ofReal (G a l (x, x + sw a (u, 0)) / (2 * u ^ 2)) := by
    intro u hu
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : coordinate a (x + sw a (u, 0)) = c + u := by rw [coordinate_add, coordinate_sw]
    have e2 : coordinate (ot a) (x + sw a (u, 0)) = d := by
      rw [coordinate_add, coordinate_ot_sw, add_zero]
    have hF : F a l (x, x + sw a (u, 0)) = 1 := by
      unfold F
      simp only [e1, e2]
      rw [cl_one (by linarith [hu.2, h1.1]), cl_one, cl_one]
      · norm_num
      · have : 1 / 2 ≤ d / l := by rw [le_div_iff₀ hl]; linarith [h2.1]
        linarith
      · have : 3 / 2 ≤ (c + u) / l := by rw [le_div_iff₀ hl]; linarith [hu.1]
        linarith
    have hs : max ((x + sw a (u, 0)).1 + (x + sw a (u, 0)).2) l ≤ 4 * l := by
      rw [sum_eq a, e1, e2]
      exact max_le (by linarith [hu.2, h2.2]) (by linarith)
    have hs0 : 0 < max ((x + sw a (u, 0)).1 + (x + sw a (u, 0)).2) l := lt_max_of_lt_right hl
    have hu0 : u < 0 := by linarith [hu.2, h1.1]
    have hu1 : u ^ 2 ≤ 1 := by
      have : -1 ≤ u := by linarith [hu.1, h1.2]
      nlinarith
    have hu2 : 0 < u ^ 2 := by have := hu0.ne; positivity
    unfold G
    simp only [hF]
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc _ ≤ (4 * l) ^ 2 * (2 * 1) := by gcongr
      _ = _ := by ring
  calc ENNReal.ofReal (1 / (64 * l))
      = ∫⁻ _ in Icc (3 * l / 2 - c) (2 * l - c), ENNReal.ofReal (1 / (32 * l ^ 2)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
    _ ≤ ∫⁻ u in Icc (3 * l / 2 - c) (2 * l - c),
          ENNReal.ofReal (G a l (x, x + sw a (u, 0)) / (2 * u ^ 2)) :=
        setLIntegral_mono' measurableSet_Icc hI
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- A coordinate is at most the norm. -/
lemma coordinate_le_norm (a : Side) (x : ℝ × ℝ) : |coordinate a x| ≤ ‖x‖ := by
  cases a
  · exact norm_fst_le x
  · exact norm_snd_le x

/-- On the calm event the path stays alive. -/
lemma calm_al {z : ℝ × ℝ} (hl : 0 < l) (h1 : l ≤ z.1) (h2 : l ≤ z.2) {t : ℝ≥0} {w : CadlagPath}
    (hw : w ∈ P653.calm (l / 4) t) : (w, t) ∈ Al z := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < l / 4 by positivity)
  refine ⟨j, fun r hr => ?_⟩
  have h := hw r hr
  have a1 := abs_le.1 ((coordinate_le_norm .left _).trans h)
  have a2 := abs_le.1 ((coordinate_le_norm .right _).trans h)
  constructor
  · change 2 * (1 / ((j : ℝ) + 1)) ≤ z.1 + (w.val r).1
    have := a1.1; change _ ≤ (w.val r).1 at this; linarith
  · change 2 * (1 / ((j : ℝ) + 1)) ≤ z.2 + (w.val r).2
    have := a2.1; change _ ≤ (w.val r).2 at this; linarith

/-- The occupation integral of the rate has a lower bound which does not depend on `l`. -/
lemma occ_bound {P : Measure CadlagPath} {t₀ : ℝ≥0} {l : ℝ≥0} (hl : 0 < l) (hl1 : (l : ℝ) ≤ 1 / 8)
    (hc : (1 / 2 : ℝ≥0∞) < P (P653.calm ((l : ℝ) / 4) (l * t₀))) (a : Side) {z : ℝ × ℝ}
    (h1 : coordinate a z = 1 - l) (h2 : coordinate (ot a) z = l) :
    ENNReal.ofReal (t₀ / 64) * (1 / 2) ≤ occ P z (l * t₀) (KG a (G a l)) := by
  have hl' : (0 : ℝ) < l := hl
  have hz : (l : ℝ) ≤ z.1 ∧ (l : ℝ) ≤ z.2 := by
    cases a
    · change z.1 = _ at h1; change z.2 = _ at h2; constructor <;> linarith
    · change z.2 = _ at h1; change z.1 = _ at h2; constructor <;> linarith
  have hin : ∀ w ∈ P653.calm ((l : ℝ) / 4) (l * t₀), ENNReal.ofReal (t₀ / 64) ≤
      ∫⁻ s in Ioc (0 : ℝ) (l * t₀ : ℝ≥0), (if (w, s.toNNReal) ∈ Al z then
        ENNReal.ofReal (KG a (G a l) (z + w.val s.toNNReal)) else 0) := by
    intro w hw
    calc ENNReal.ofReal (t₀ / 64)
        = ∫⁻ _ in Ioc (0 : ℝ) (l * t₀ : ℝ≥0), ENNReal.ofReal (1 / (64 * l)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; field_simp; ring
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hs' : s.toNNReal ≤ l * t₀ := Real.toNNReal_le_iff_le_coe.2 hs.2
          rw [ite_eq_left (calm_al hl' hz.1 hz.2 (P653.calm_time_mono hs' hw))]
          have hn := hw _ hs'
          refine rate hl' hl1 a ?_ ?_
          · rw [coordinate_add, h1, add_sub_cancel_left]; exact (coordinate_le_norm _ _).trans hn
          · rw [coordinate_add, h2, add_sub_cancel_left]; exact (coordinate_le_norm _ _).trans hn
  calc _ ≤ ENNReal.ofReal (t₀ / 64) * P (P653.calm ((l : ℝ) / 4) (l * t₀)) := by gcongr
    _ = ∫⁻ _ in P653.calm ((l : ℝ) / 4) (l * t₀), ENNReal.ofReal (t₀ / 64) ∂P :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in P653.calm ((l : ℝ) / 4) (l * t₀), ∫⁻ s in Ioc (0 : ℝ) (l * t₀ : ℝ≥0),
          (if (w, s.toNNReal) ∈ Al z then
            ENNReal.ofReal (KG a (G a l) (z + w.val s.toNNReal)) else 0) ∂volume ∂P :=
        setLIntegral_mono' (P653.measurableSet_calm _ _) hin
    _ ≤ _ := setLIntegral_le_lintegral _ _

end CriticalFK.P1270
