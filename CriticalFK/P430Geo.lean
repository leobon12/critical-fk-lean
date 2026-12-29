import CriticalFK.P430Len
import CriticalFK.P99Beads
import CriticalFK.S41DefsCut

/-! P430, part D: the moves of the two marks as changes of chart, and the length `nu` under them. `mv h a b`: marks `a`, `b`;
`sh h c`: opening `c`, closing ∞; the third mark `c` has the coordinate `third a b c`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open P99 (third)

abbrev mv (h : HField) (a b : ℝ) : HField := S24N9B.mv 2 h a b
def sh (h : HField) (c : ℝ) : HField := chg 2 hWin (fun z => z + (c : ℂ)) h
def dil (s : ℝ) (h : HField) : HField := chg 2 hWin (mulChart (s : ℂ)) h

theorem conf_sh (c : ℝ) : Conf (fun z : ℂ => z + (c : ℂ)) hWin hWin where
  diff := (differentiable_id.add_const _).differentiableOn
  inj _ _ _ _ e := add_right_cancel e
  maps z hz := by
    have hz : 0 < z.im := hz
    show 0 < (z + (c : ℂ)).im
    simpa using hz

theorem conf_dil {s : ℝ} (hs : 0 < s) : Conf (mulChart (s : ℂ)) hWin hWin where
  diff := (differentiable_id.const_mul _).differentiableOn
  inj _ _ _ _ e := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') e
  maps z hz := by
    have hz : 0 < z.im := hz
    show 0 < (mulChart (s : ℂ) z).im
    simpa [mulChart] using mul_pos hs hz

theorem bead_dil {s : ℝ} (hs : 0 < s) (h : HField) : Bead.of 2 (dil s h) = Bead.of 2 h := by
  have := S04L4.bead_chart 2 (Real.log s) h
  rwa [Real.exp_log hs] at this

/-- Two charts which differ by a dilation give the same bead. -/
theorem bead_of_dil {f g : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hg : Conf g hWin hWin) (h : HField)
    (e : ∀ z : ℂ, 0 < z.im → f z = g (s * z)) : Bead.of 2 (chg 2 hWin f h) = Bead.of 2 (chg 2 hWin g h) := by
  rw [← bead_dil hs (chg 2 hWin g h), dil, chg_comp 2 hg (conf_dil hs)]
  exact congrArg _ (S03S2.chg_congr' 2 (V := hWin) (fun z (hz : 0 < z.im) => e z hz) h)

/-- An invariant observation is a function on beads. -/
theorem exists_onBead {Φ : HField → ℝ≥0∞} (hm : Measurable Φ) (hi : ∀ s, 0 < s → ∀ h, Φ (dil s h) = Φ h) :
    ∃ φ : Bead 2 → ℝ≥0∞, Measurable φ ∧ ∀ h, φ (Bead.of 2 h) = Φ h := by
  refine ⟨Quot.lift (fun p : Dec hWin 0 => Φ p.1) ?_, ?_, fun h => rfl⟩
  · rintro p q ⟨a, ha, rfl⟩
    exact (hi a ha p.1).symm
  · intro A hA
    exact (hm.comp measurable_fst : Measurable fun p : Dec hWin 0 => Φ p.1) hA

/-! ## Algebra -/

theorem markChart_alg {b p q z : ℂ} (hp : p ≠ 0) (hx : p - q ≠ 0) (h1 : (p - q) * z + 1 ≠ 0) (h2 : p * (p - q) * z + q ≠ 0) :
    b - (p - q - (z + (p - q)⁻¹)⁻¹ + q)⁻¹ = b - p⁻¹ - (p ^ 2 * z + p * q / (p - q))⁻¹ := by
  have e1 : z + (p - q)⁻¹ = ((p - q) * z + 1) / (p - q) := by field_simp
  have e2 : p - q - (p - q) / ((p - q) * z + 1) + q = (p * (p - q) * z + q) / ((p - q) * z + 1) := by
    rw [eq_div_iff h1, add_mul, sub_mul, div_mul_cancel₀ _ h1]; ring
  have e3 : p ^ 2 * z + p * q / (p - q) = p * (p * (p - q) * z + q) / (p - q) := by
    rw [eq_div_iff hx, add_mul, div_mul_cancel₀ _ hx]; ring
  rw [e1, inv_div, e2, inv_div, e3, inv_div]
  have e4 : p⁻¹ = (p * (p - q) * z + q) / (p * (p * (p - q) * z + q)) := by
    rw [eq_div_iff (mul_ne_zero hp h2), ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  have e5 : ((p - q) * z + 1) / (p * (p - q) * z + q) = (p * ((p - q) * z + 1)) / (p * (p * (p - q) * z + q)) := by
    rw [mul_div_mul_left _ _ hp]
  rw [e4, e5, sub_sub, ← add_div]
  congr 2; ring

theorem im_ne {r t : ℝ} {z : ℂ} (hz : 0 < z.im) (hr : r ≠ 0) : (r : ℂ) * z + t ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  exact this.elim hr hz.ne'

theorem third_div {a b t : ℝ} (hab : a ≠ b) (ht : t ≠ b) : third a b t = (t - a) / ((b - t) * (b - a)) := by
  have h1 : b - t ≠ 0 := sub_ne_zero.2 ht.symm
  have h2 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  unfold third; field_simp; ring

theorem third_sub (a : ℝ) {b x y : ℝ} (hx : x ≠ b) (hy : y ≠ b) : third a b x - third a b y = (x - y) / ((b - x) * (b - y)) := by
  have h1 : b - x ≠ 0 := sub_ne_zero.2 hx.symm
  have h2 : b - y ≠ 0 := sub_ne_zero.2 hy.symm
  unfold third; field_simp; ring

theorem third_self (a b : ℝ) : third a b a = 0 := sub_self _

/-- `x`, `y`, `z` in this cyclic order: the arc from `x` to `z` which contains `y`. -/
def cyc (x y z : ℝ) : ℝ := (y - x) * (z - y) * (z - x)

theorem cyc_third (a : ℝ) {b x y z : ℝ} (hx : x ≠ b) (hy : y ≠ b) (hz : z ≠ b) :
    0 < cyc (third a b x) (third a b y) (third a b z) ↔ 0 < cyc x y z := by
  have h1 : b - x ≠ 0 := sub_ne_zero.2 hx.symm
  have h2 : b - y ≠ 0 := sub_ne_zero.2 hy.symm
  have h3 : b - z ≠ 0 := sub_ne_zero.2 hz.symm
  have e : cyc (third a b x) (third a b y) (third a b z) = cyc x y z * (((b - x) * (b - y) * (b - z)) ^ 2)⁻¹ := by
    unfold cyc
    rw [third_sub a hy hx, third_sub a hz hy, third_sub a hz hx]; field_simp
  rw [e]
  exact mul_pos_iff_of_pos_right (by positivity)

theorem cyc_zero {a b t : ℝ} (hab : a ≠ b) (ht : t ≠ b) : 0 < third a b t ↔ 0 < cyc a t b := by
  have h1 : b - t ≠ 0 := sub_ne_zero.2 ht.symm
  have h2 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have e : third a b t = cyc a t b * (((b - t) * (b - a)) ^ 2)⁻¹ := by rw [third_div hab ht]; unfold cyc; field_simp
  rw [e]
  exact mul_pos_iff_of_pos_right (by positivity)

theorem third_swap {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : 0 < third a c b ↔ third a b c < 0 := by
  have h1 : b - c ≠ 0 := sub_ne_zero.2 hbc
  have h2 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h3 : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have h4 : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  have e : third a c b = -third a b c * ((b - a) / (c - a)) ^ 2 := by
    rw [third_div hac hbc, third_div hab hbc.symm, ← neg_sub b c]; field_simp
  rw [e, mul_pos_iff_of_pos_right (by positivity)]
  exact neg_pos

theorem third_flip (a b c : ℝ) : 0 < third c b a ↔ third a b c < 0 := by
  have e : third c b a = -third a b c := by unfold third; ring
  rw [e]; exact neg_pos

/-! ## Beads after two moves -/

/-- Marks `a`, `b`, then the closing mark to `c`: marks `a`, `c`. -/
theorem mv_mv (h : HField) {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Bead.of 2 (mv (mv h a b) 0 (third a b c)) = Bead.of 2 (mv h a c) := by
  set p : ℝ := (b - c)⁻¹ with hp
  set q : ℝ := (b - a)⁻¹ with hq
  have h1 : b - c ≠ 0 := sub_ne_zero.2 hbc
  have h2 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h3 : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have p0 : p ≠ 0 := inv_ne_zero h1
  have ex : third a b c = p - q := rfl
  have x0 : p - q ≠ 0 := by rw [← ex]; exact P99.third_ne hac
  have ec : c = b - p⁻¹ := by rw [hp, inv_inv]; ring
  have er : (c - a)⁻¹ = p * q / (p - q) := by
    rw [hp, hq]
    have : (b - c)⁻¹ - (b - a)⁻¹ = (c - a) / ((b - c) * (b - a)) := by field_simp; ring
    rw [this]; field_simp
  rw [mv, S24N9B.mv, mv, S24N9B.mv, chg_comp 2 (S33P1.conf_mark a b) (S33P1.conf_mark 0 _)]
  refine bead_of_dil (s := p ^ 2) (by positivity) (S33P1.conf_mark a c) h fun z hz => ?_
  show S33P1.markChart a b (S33P1.markChart 0 (third a b c) z) = S33P1.markChart a c _
  unfold S33P1.markChart
  rw [er, ex, sub_zero, ← hq]
  have ec' : (c : ℂ) = b - (p : ℂ)⁻¹ := by rw [ec]; push_cast; rfl
  rw [ec']
  push_cast
  refine markChart_alg (Complex.ofReal_ne_zero.2 p0) (by exact_mod_cast x0) ?_ ?_
  · have := im_ne (r := p - q) (t := 1) hz x0
    push_cast at this; exact this
  · have := im_ne (r := p * (p - q)) (t := q) hz (mul_ne_zero p0 x0)
    push_cast at this; exact this

/-- Marks `a`, `b`, then the opening mark to `c`: marks `c`, `b`. -/
theorem sh_mv (h : HField) (a b c : ℝ) : sh (mv h a b) (third a b c) = mv h c b := by
  have e : S33P1.markReal a b (third a b c) = c := by unfold S33P1.markReal third; simp
  rw [sh, mv, S24N9B.mv, mv, S24N9B.mv, chg_comp 2 (S33P1.conf_mark a b) (conf_sh _)]
  refine S03S2.chg_congr' 2 (fun z _ => ?_) h
  show S33P1.markChart a b (z + (third a b c : ℝ)) = _
  rw [S33P1.markChart_shift, e]

theorem mv_dil {s : ℝ} (hs : 0 < s) (h : HField) (c : ℝ) : Bead.of 2 (mv (dil s h) 0 (c / s)) = Bead.of 2 (mv h 0 c) := by
  rw [mv, S24N9B.mv, mv, S24N9B.mv, dil, chg_comp 2 (conf_dil hs) (S33P1.conf_mark 0 _)]
  refine bead_of_dil (s := s⁻¹) (inv_pos.2 hs) (S33P1.conf_mark 0 c) h fun z hz => ?_
  have s0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  show (s : ℂ) * S33P1.markChart 0 (c / s) z = _
  unfold S33P1.markChart
  rw [sub_zero, sub_zero, inv_div]
  push_cast
  have e : (s : ℂ)⁻¹ * z + (c : ℂ)⁻¹ = (s : ℂ)⁻¹ * (z + s / c) := by
    rw [mul_add, ← mul_div_assoc, inv_mul_cancel₀ s0, one_div]
  rw [e, mul_inv, inv_inv, mul_sub, mul_div_cancel₀ _ s0]

theorem sh_dil {s : ℝ} (hs : 0 < s) (h : HField) (c : ℝ) : Bead.of 2 (sh (dil s h) (c / s)) = Bead.of 2 (sh h c) := by
  rw [sh, sh, dil, chg_comp 2 (conf_dil hs) (conf_sh _)]
  refine bead_of_dil hs (conf_sh c) h fun z _ => ?_
  have s0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  show (s : ℂ) * (z + ((c / s : ℝ) : ℂ)) = _
  push_cast
  rw [mul_add, mul_div_cancel₀ _ s0]

/-- The closing mark is moved by turning, moving the opening mark and turning again. -/
theorem turn_sh_turn (h : HField) {c : ℝ} (hc : c ≠ 0) :
    Bead.of 2 (S41.turnField 2 (sh (S41.turnField 2 h) (-c⁻¹))) = Bead.of 2 (mv h 0 c) := by
  have ct : Conf (fun z : ℂ => -z⁻¹) hWin hWin := by
    have : (fun z : ℂ => -z⁻¹) = fun z => -1 / z := by funext z; rw [neg_div, one_div]
    rw [this]; exact S03F3.conf_inv
  rw [S41.turnField, sh, S41.turnField, chg_comp 2 ct (conf_sh _), chg_comp 2 (ct.comp (conf_sh _)) ct, mv, S24N9B.mv]
  refine bead_of_dil (s := (c ^ 2)⁻¹) (by positivity) (S33P1.conf_mark 0 c) h fun z hz => ?_
  have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have z0 : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
  have h1 : z + c ≠ 0 := by have := im_ne (r := 1) (t := c) hz one_ne_zero; simpa using this
  show -(-z⁻¹ + ((-c⁻¹ : ℝ) : ℂ))⁻¹ = S33P1.markChart 0 c _
  unfold S33P1.markChart
  rw [sub_zero]
  push_cast
  have e1 : -z⁻¹ + -(c : ℂ)⁻¹ = -((z + c) / (z * c)) := by field_simp; ring
  have e2 : ((c : ℂ) ^ 2)⁻¹ * z + (c : ℂ)⁻¹ = (z + c) / c ^ 2 := by field_simp
  rw [e1, inv_neg, neg_neg, inv_div, e2, inv_div]
  field_simp
  ring

/-! ## The length after a move -/

theorem nu_mv (h : HField) {a b : ℝ} : nu (mv h a b) = (nu h).map (third a b) := by
  have e : mv h a b = P88.moved 2 (P88.ofMat (P88.mark_det a b)) h := P88.chg_mark 2 a b h
  rw [e, nu_move]
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nu_atom h b)] with y hy
  have h1 : b - y ≠ 0 := sub_ne_zero.2 fun h => hy h.symm
  have h2 : -1 * y + b ≠ 0 := by rwa [neg_one_mul, neg_add_eq_sub]
  show _ = (b - y)⁻¹ - (b - a)⁻¹
  generalize (b - a)⁻¹ = u
  rw [div_eq_iff h2, show -1 * y + b = b - y by ring, sub_mul, inv_mul_cancel₀ h1]; ring

theorem nu_dil {s : ℝ} (hs : 0 < s) (h : HField) : nu (dil s h) = (nu h).map (· / s) := by
  have e : dil s h = P88.moved 2 (P88.ofMat (P88.dil_det hs)) h := P88.dl_moved 2 hs h
  rw [e, nu_move]
  congr 1; funext y
  have h1 := Real.mul_self_sqrt hs.le
  have h2 := (Real.sqrt_pos.2 hs).ne'
  rw [neg_zero, zero_mul, zero_add, sub_zero]
  nth_rewrite 3 [← h1]
  field_simp

theorem nu_turn (h : HField) : nu (S41.turnField 2 h) = (nu h).map fun y => -y⁻¹ := by
  have hd : (0 : ℝ) * 0 - (-1) * 1 = 1 := by norm_num
  have e : S41.turnField 2 h = P88.moved 2 (P88.ofMat hd) h := by
    refine S03S2.chg_congr' 2 (fun z hz => ?_) h
    rw [P88.act_ofMat hd hz]
    unfold P88.mob; simp [neg_div]
  rw [e, nu_move]
  congr 1; funext y
  rw [zero_mul, zero_sub, neg_neg, add_zero, neg_one_mul, one_div, inv_neg]

end CriticalFK.P430
