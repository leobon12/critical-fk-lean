import CriticalFK.P88Act
import CriticalFK.P88Mobius
import MoT.S13P2
import MoT.S33P1

/-! P88, part E: the disk automorphisms are the real Möbius maps of the half-plane,
with the values at the edge points, at the ends and for the charts of the marks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical ComplexConjugate

namespace CriticalFK.P88
open S04

variable {a b c d : ℝ}

def coA (a b c d : ℝ) : ℂ := ((c - b : ℝ) : ℂ) + ((a + d : ℝ) : ℂ) * Complex.I
def coB (a b c d : ℝ) : ℂ := ((c + b : ℝ) : ℂ) + ((a - d : ℝ) : ℂ) * Complex.I

theorem co_sq (hdet : a * d - b * c = 1) : Complex.normSq (coB a b c d) + 4 = Complex.normSq (coA a b c d) := by
  unfold coA coB
  rw [Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  linear_combination -4 * hdet

theorem coA_ne (hdet : a * d - b * c = 1) : coA a b c d ≠ 0 := fun h => by
  have h1 := co_sq hdet
  rw [h, map_zero] at h1
  have := Complex.normSq_nonneg (coB a b c d)
  linarith

/-- The automorphism of the disk given by a real matrix. -/
def ofMat (hdet : a * d - b * c = 1) : DiskAut :=
  ⟨(-(coB a b c d / coA a b c d), -(coA a b c d / conj (coA a b c d))), by
    constructor
    · show ‖-(coB a b c d / coA a b c d)‖ < 1
      rw [norm_neg, ← normSq_lt, Complex.normSq_div, div_lt_one (Complex.normSq_pos.2 (coA_ne hdet))]
      linarith [co_sq hdet]
    · show ‖-(coA a b c d / conj (coA a b c d))‖ = 1
      rw [norm_neg, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 (coA_ne hdet))]⟩

theorem frac_two {A B Ab Bb w : ℂ} (hA : A ≠ 0) (hAb : Ab ≠ 0) (h : 1 + Bb / Ab * w ≠ 0) :
    -(A / Ab) * (w + B / A) / (1 + Bb / Ab * w) * (Ab + Bb * w) = -(A * w + B) := by
  have e : Ab + Bb * w = Ab * (1 + Bb / Ab * w) := by field_simp
  rw [e, div_mul_eq_mul_div, div_eq_iff h]
  field_simp

theorem ofMat_eq (hdet : a * d - b * c = 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    autMap (ofMat hdet) w * (conj (coA a b c d) + conj (coB a b c d) * w) = -(coA a b c d * w + coB a b c d) := by
  have hA := coA_ne hdet
  have hAb : conj (coA a b c d) ≠ 0 := (map_ne_zero _).2 hA
  have h1 := one_sub_ne (ofMat hdet).2.1 hw
  have e1 : (ofMat hdet).1.1 = -(coB a b c d / coA a b c d) := rfl
  have e2 : (ofMat hdet).1.2 = -(coA a b c d / conj (coA a b c d)) := rfl
  have e3 : 1 - conj (ofMat hdet).1.1 * w = 1 + conj (coB a b c d) / conj (coA a b c d) * w := by
    rw [e1, map_neg, map_div₀]; ring
  rw [e3] at h1
  rw [autMap_def, e3, e1, e2, sub_neg_eq_add]
  exact frac_two hA hAb h1

theorem conj_coA : conj (coA a b c d) = ((c - b : ℝ) : ℂ) - ((a + d : ℝ) : ℂ) * Complex.I := by
  unfold coA; rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring

theorem conj_coB : conj (coB a b c d) = ((c + b : ℝ) : ℂ) - ((a - d : ℝ) : ℂ) * Complex.I := by
  unfold coB; rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring

theorem ofMat_cayley (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 ≤ z.im) (hn : ‖S04.cayley z‖ ≤ 1) :
    autMap (ofMat hdet) (S04.cayley z) * (((a:ℂ) * z + b) + Complex.I * ((c:ℂ) * z + d)) =
      ((a:ℂ) * z + b) - Complex.I * ((c:ℂ) * z + d) := by
  have h := ofMat_eq hdet hn
  have h0 : z + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz
  have e : S04.cayley z * (z + Complex.I) = z - Complex.I := div_mul_cancel₀ _ h0
  set X := autMap (ofMat hdet) (S04.cayley z)
  set C := S04.cayley z
  rw [conj_coA, conj_coB] at h
  unfold coA coB at h
  push_cast at h
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h2 : (2 * Complex.I) * (X * (((a:ℂ) * z + b) + Complex.I * ((c:ℂ) * z + d)) -
      (((a:ℂ) * z + b) - Complex.I * ((c:ℂ) * z + d))) = 0 := by
    linear_combination (-(z + Complex.I)) * h + (X * ((c:ℂ) + b - (a - d) * Complex.I) +
      ((c:ℂ) - b + (a + d) * Complex.I)) * e + (2 * X * (c * z) + 2 * (c * z)) * hI
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by simp))

theorem ofMat_one (hdet : a * d - b * c = 1) :
    autMap (ofMat hdet) 1 * ((a:ℂ) + Complex.I * c) = (a:ℂ) - Complex.I * c := by
  have h := ofMat_eq hdet (w := 1) (by simp)
  set X := autMap (ofMat hdet) 1
  rw [conj_coA, conj_coB] at h
  unfold coA coB at h
  push_cast at h
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h2 : (2 * Complex.I) * (X * ((a:ℂ) + Complex.I * c) - ((a:ℂ) - Complex.I * c)) = 0 := by
    linear_combination -h + (2 * X * c + 2 * c) * hI
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by simp))

theorem cayley_div {p q : ℂ} (hq : q ≠ 0) {X : ℂ} (h0 : p + Complex.I * q ≠ 0) (h : X * (p + Complex.I * q) = p - Complex.I * q) :
    X = S04.cayley (p / q) := by
  unfold S04.cayley
  have e1 : p / q - Complex.I = (p - Complex.I * q) / q := by field_simp
  have e2 : p / q + Complex.I = (p + Complex.I * q) / q := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ hq, ← h, mul_div_cancel_right₀ _ h0]

theorem cayley_le {z : ℂ} (hz : z ∈ points hWin) : ‖S04.cayley z‖ ≤ 1 := (cayley_lt hz).le

theorem act_ofMat (hdet : a * d - b * c = 1) : EqOn (act (ofMat hdet)) (mob a b c d) (points hWin) := fun z hz => by
  have hq := den_ne hdet (z := z) hz
  have h := ofMat_cayley hdet (le_of_lt hz) (cayley_le hz)
  have hm : 0 < (mob a b c d z).im := mob_im hdet hz
  have h0 : ((a:ℂ) * z + b) + Complex.I * ((c:ℂ) * z + d) ≠ 0 := fun h0 => by
    have h1 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hm.le
    refine h1 ?_
    unfold mob
    rw [div_add' _ _ _ hq, h0, zero_div]
  show uncayley _ = _
  rw [cayley_div hq h0 h]
  exact uncayley_cayley hm.le

theorem real_ne {p q : ℝ} (h : p ≠ 0 ∨ q ≠ 0) : (p:ℂ) + Complex.I * q ≠ 0 := fun h0 => by
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem not_both (hdet : a * d - b * c = 1) (x : ℝ) : a * x + b ≠ 0 ∨ c * x + d ≠ 0 := by
  by_contra h
  push Not at h
  have : a * (c * x + d) - c * (a * x + b) = 1 := by linear_combination hdet
  rw [h.1, h.2] at this; simp at this

theorem ofMat_real (hdet : a * d - b * c = 1) (x : ℝ) :
    autMap (ofMat hdet) (S04.cayley x) * (((a * x + b : ℝ) : ℂ) + Complex.I * ((c * x + d : ℝ) : ℂ)) =
      ((a * x + b : ℝ) : ℂ) - Complex.I * ((c * x + d : ℝ) : ℂ) := by
  have h := ofMat_cayley hdet (z := (x:ℂ)) (by simp) (cayley_real x).le
  push_cast; exact h

theorem ofMat_edge (hdet : a * d - b * c = 1) {x : ℝ} (hx : c * x + d ≠ 0) :
    autMap (ofMat hdet) (S04.cayley x) = S04.cayley (((a * x + b) / (c * x + d) : ℝ) : ℂ) := by
  have h := cayley_div (by exact_mod_cast hx) (real_ne (not_both hdet x)) (ofMat_real hdet x)
  rw [h]; push_cast; rfl

/-- A regular edge point has a finite, non-zero image. -/
theorem reg_den (hdet : a * d - b * c = 1) {x : ℝ} (hx : Reg (ofMat hdet) x) : c * x + d ≠ 0 ∧ a * x + b ≠ 0 := by
  have h := ofMat_real hdet x
  have h0 := real_ne (not_both hdet x)
  constructor
  · intro hq
    refine hx.1 (mul_right_cancel₀ h0 (h.trans ?_))
    rw [hq]; simp
  · intro hp
    refine hx.2 (mul_right_cancel₀ h0 (h.trans ?_))
    rw [hp]; simp

theorem confOnto_act (g : DiskAut) : ConfOnto (act g) hWin hWin := by
  refine ⟨(conf_act g).diff, (conf_act g).maps, (conf_act g).inj, fun z hz => ⟨act (autI g) z, (conf_act _).maps hz, ?_⟩⟩
  have h1 : act g (act (autI g) z) = act (autM g (autI g)) z := act_mul g (autI g) hz
  rw [h1]
  show uncayley _ = _
  rw [autM_map _ _ (cayley_le hz), autMap_autI _ (cayley_le hz), uncayley_cayley (le_of_lt hz)]

theorem autMap_cont (g : DiskAut) : ContinuousOn (autMap g) (Metric.closedBall 0 1) := fun z hz => by
  have h := one_sub_ne g.2.1 (mem_closedBall_zero_iff.1 hz)
  exact (hasDeriv_aut g h).continuousAt.continuousWithinAt

theorem aut_eq {g h : DiskAut} (H : EqOn (act g) (act h) (points hWin)) : g = h := by
  refine aut_ext ?_
  have h1 : EqOn (autMap g) (autMap h) (Metric.ball 0 1) := fun w hw => by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hz : uncayley w ∈ points hWin := conf_uncayley.maps (mem_disk.2 hw')
    have h2 := congrArg S04.cayley (H hz)
    rwa [cayley_act hz, cayley_act hz, cayley_uncayley (ne_one_of hw')] at h2
  exact h1.of_subset_closure (autMap_cont g) (autMap_cont h) Metric.ball_subset_closedBall
    (by rw [closure_ball (0:ℂ) one_ne_zero])

/-- Every automorphism is given by a real matrix. -/
theorem exists_mat (g : DiskAut) : ∃ (a b c d : ℝ) (hdet : a * d - b * c = 1), g = ofMat hdet := by
  obtain ⟨a, b, c, d, hdet, h⟩ := exists_mob (confOnto_act g)
  exact ⟨a, b, c, d, hdet, aut_eq fun z hz => (h hz).trans (act_ofMat hdet hz).symm⟩

/-! ### Dilations and the charts of the marks -/

theorem mark_det (a b : ℝ) : b * (b - a)⁻¹ - (b * (b - a)⁻¹ - 1) * 1 = 1 := by ring

/-- The automorphism of the chart which opens the marks `a`, `b`. -/
def markAut (a b : ℝ) : DiskAut := ofMat (mark_det a b)

theorem act_mark (a b : ℝ) : EqOn (act (markAut a b)) (S33P1.markChart a b) (points hWin) := fun z hz => by
  have h0 := S33P1.mark_den (a := a) (b := b) (show 0 < z.im from hz)
  rw [markAut, act_ofMat _ hz]
  unfold mob S33P1.markChart
  push_cast at h0 ⊢
  rw [one_mul, div_eq_iff h0, sub_mul, inv_mul_cancel₀ h0]
  ring

theorem mark_neg {a b : ℝ} (hab : a ≠ b) : autMap (markAut a b) (-1) = S04.cayley a := by
  have hs : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hab.symm)
  have h := ofMat_edge (mark_det a b) (x := 0) (by simpa using hs)
  rw [Complex.ofReal_zero, cayley_zero] at h
  rw [markAut, h]
  congr 2
  have : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  field_simp
  ring

theorem mark_one (a b : ℝ) : autMap (markAut a b) 1 = S04.cayley b := by
  have h := ofMat_one (mark_det a b)
  have h2 := cayley_div (p := (b:ℂ)) (q := ((1:ℝ):ℂ)) (by simp) (real_ne (Or.inr one_ne_zero)) h
  rw [markAut, h2]; simp

theorem dil_det {s : ℝ} (hs : 0 < s) : √s * (√s)⁻¹ - 0 * 0 = 1 := by
  rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne']; ring

def dilAut {s : ℝ} (hs : 0 < s) : DiskAut := ofMat (dil_det hs)

theorem act_dil {s : ℝ} (hs : 0 < s) : EqOn (act (dilAut hs)) (mulChart (s : ℂ)) (points hWin) := fun z hz => by
  have h0 := (Real.sqrt_pos.2 hs).ne'
  rw [dilAut, act_ofMat _ hz]
  have h1 : ((√s : ℝ) : ℂ) * ((√s : ℝ) : ℂ) = (s : ℂ) := by exact_mod_cast Real.mul_self_sqrt hs.le
  have h2 : ((√s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
  show (((√s : ℝ) : ℂ) * z + ((0:ℝ):ℂ)) / (((0:ℝ):ℂ) * z + (((√s)⁻¹ : ℝ) : ℂ)) = (s : ℂ) * z
  rw [Complex.ofReal_zero, add_zero, zero_mul, zero_add, Complex.ofReal_inv, div_inv_eq_mul, ← h1]
  ring

end CriticalFK.P88
