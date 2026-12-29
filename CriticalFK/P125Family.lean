import CriticalFK.P125Node

/-! P125. The node cost is bounded by finitely many fixed crossing costs in the chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric LQGMetric.MetricGeometry IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P125
open S06 (scale boxCenter terminal connectorBox nodeCost mesh setCost windingCost)

lemma scale_pos (n : ℕ) : 0 < scale n := Real.exp_pos _

/-- A crossing problem. -/
abbrev Prob3 := Set ℂ × Set ℂ × Set ℂ

/-- The numbers of the centres. -/
@[irreducible] def rng : Finset ℤ := Finset.Icc (-400 : ℤ) 400

lemma mem_rng {m : ℤ} : m ∈ rng ↔ -400 ≤ m ∧ m ≤ 400 := by unfold rng; exact Finset.mem_Icc
lemma zero_rng : (0 : ℤ) ∈ rng := mem_rng.2 (by constructor <;> norm_num)

/-- The centre `(m/100 + 4 τ i)/128`. -/
def ctr (τ : ℝ) (m : ℤ) : ℂ := ⟨m / 100 / 128, 4 * τ / 128⟩

/-- The two ratios of the mesh sizes. -/
def tau (i : Fin 2) : ℝ := if i = 0 then 1 else Real.exp 1

lemma tau_bd (i : Fin 2) : 1 ≤ tau i ∧ tau i ≤ 3 := by
  unfold tau; split_ifs
  · norm_num
  · exact ⟨Real.one_le_exp (by norm_num), by linarith [Real.exp_one_lt_d9]⟩

def pW (i : Fin 2) (m : ℤ) (k : Fin 4) : Prob3 :=
  (aff (tau i / 128) (ctr (tau i) m) '' stU k, aff (tau i / 128) (ctr (tau i) m) '' stA k,
    aff (tau i / 128) (ctr (tau i) m) '' stB k)

def pC (i : Fin 2) (m : ℤ) : Prob3 :=
  (points Vw, Metric.closedBall (ctr 1 0) (1 / 1024), Metric.closedBall (ctr (tau i) m) (1 / 1024))

/-- The finite family of the crossing problems, all of them good. -/
def fam : Finset Prob3 :=
  ((Finset.univ ×ˢ (rng ×ˢ Finset.univ)).image (fun a : Fin 2 × ℤ × Fin 4 => pW a.1 a.2.1 a.2.2)) ∪
    ((Finset.univ ×ˢ rng).image (fun a : Fin 2 × ℤ => pC a.1 a.2)).filter
      fun q => Good q.1 q.2.1 q.2.2

lemma mem_Vw {u : ℂ} : u ∈ points Vw ↔ |u.re| < 1 / 2 ∧ 1 / 1024 < u.im ∧ u.im < 1 / 2 := Iff.rfl

lemma near_Vw {i : Fin 2} {c u : ℂ} (h1 : |c.re| ≤ 6 / 128) (h2 : c.im = 4 * tau i / 128) (h : dist u c < 2 * (tau i / 128)) :
    u ∈ points Vw := by
  obtain ⟨a, b⟩ := tau_bd i
  rw [dist_eq_norm] at h
  have h3 := (Complex.abs_re_le_norm _).trans_lt h
  have h4 := (Complex.abs_im_le_norm _).trans_lt h
  rw [Complex.sub_re, abs_lt] at h3
  rw [Complex.sub_im, abs_lt, h2] at h4
  rw [abs_le] at h1
  refine mem_Vw.2 ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h3.1, h3.2, h4.1, h4.2, h1.1, h1.2]

lemma ctr_re {m : ℤ} (hm : m ∈ rng) (τ : ℝ) : |(ctr τ m).re| ≤ 6 / 128 := by
  rw [mem_rng] at hm
  have h1 : (-400 : ℝ) ≤ m := by exact_mod_cast hm.1
  have h2 : (m : ℝ) ≤ 400 := by exact_mod_cast hm.2
  show |(m : ℝ) / 100 / 128| ≤ _
  rw [abs_le]; constructor <;> linarith

lemma st_norm {k : Fin 4} {u : ℂ} (hu : u ∈ stU k) : ‖u‖ < 2 := by
  have h := norm_co one_pos 0 u k
  rw [sub_zero, one_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have : ‖u‖ ^ 2 < 2 ^ 2 := by
    rw [h, Complex.sq_norm, Complex.normSq_apply]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this

lemma pW_sub {i : Fin 2} {m : ℤ} (hm : m ∈ rng) (k : Fin 4) : (pW i m k).1 ⊆ points Vw := by
  rintro _ ⟨u, hu, rfl⟩
  have ht : 0 < tau i / 128 := by have := (tau_bd i).1; positivity
  refine near_Vw (i := i) (ctr_re hm _) rfl ?_
  rw [dist_eq_norm, aff, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
  exact mul_lt_mul_of_pos_right (st_norm hu) ht

theorem fam_good {q : Prob3} (hq : q ∈ fam) : Good q.1 q.2.1 q.2.2 ∧ q.1 ⊆ points Vw := by
  rcases Finset.mem_union.1 hq with h | h
  · obtain ⟨⟨i, m, k⟩, h1, rfl⟩ := Finset.mem_image.1 h
    have hm := (Finset.mem_product.1 (Finset.mem_product.1 h1).2).1
    exact ⟨(st_good k).map (by have := (tau_bd i).1; positivity) _, pW_sub hm k⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨⟨i, m⟩, -, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨h2, Subset.rfl⟩

lemma ball_two (c : ℂ) {r : ℝ} (hr : 0 < r) : ¬ (Metric.closedBall c r).Subsingleton := fun h => by
  have h1 := h (Metric.mem_closedBall_self hr.le) (y := c + r) (by simp [abs_of_pos hr])
  have h2 : (r : ℂ) = 0 := by simpa using h1
  exact hr.ne' (Complex.ofReal_eq_zero.1 h2)

/-- The sum of the costs of the family. -/
def tot (D : ℂ → ℂ → ℝ≥0∞) : ℝ≥0∞ := ∑ q ∈ fam, setCost D q.1 q.2.1 q.2.2

lemma wind_tot (d : ContMetric) {i : Fin 2} {m : ℤ} (hm : m ∈ rng) {c : ℂ}
    (hc : ‖ctr (tau i) m - c‖ ≤ tau i / 128 / 50) : windingCost (ext d) c (tau i / 128) ≤ 12 * tot (ext d) := by
  have ht : 0 < tau i / 128 := by have := (tau_bd i).1; positivity
  refine (winding_strips d ht hc).trans ?_
  have h : ∀ k ∈ (Finset.univ : Finset (Fin 4)), setCost (ext d) (pW i m k).1 (pW i m k).2.1 (pW i m k).2.2 ≤ tot (ext d) :=
    fun k _ => Finset.single_le_sum (f := fun q : Prob3 => setCost (ext d) q.1 q.2.1 q.2.2) (fun _ _ => zero_le)
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, m, k), by simp only [Finset.mem_product, Finset.mem_univ, hm, and_self], rfl⟩))
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum h)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  norm_num

lemma con_tot (d : ContMetric) {i : Fin 2} {m : ℤ} (hm : m ∈ rng) :
    setCost (ext d) (pC i m).1 (pC i m).2.1 (pC i m).2.2 ≤ tot (ext d) := by
  have s1 : ∀ (j : Fin 2) (l : ℤ), l ∈ rng → Metric.closedBall (ctr (tau j) l) (1 / 1024) ⊆ points Vw :=
    fun j l hl u hu => near_Vw (i := j) (ctr_re hl _) rfl ((Metric.mem_closedBall.1 hu).trans_lt (by
      have := (tau_bd j).1; linarith))
  have s0 : Metric.closedBall (ctr 1 0) (1 / 1024) ⊆ points Vw := s1 0 0 zero_rng
  by_cases hd : Disjoint (Metric.closedBall (ctr 1 0) (1 / 1024)) (Metric.closedBall (ctr (tau i) m) (1 / 1024))
  · refine Finset.single_le_sum (f := fun q : Prob3 => setCost (ext d) q.1 q.2.1 q.2.2) (fun _ _ => zero_le)
      (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(i, m), by
        simp only [Finset.mem_product, Finset.mem_univ, hm, true_and], rfl⟩, ?_⟩))
    exact ⟨Vw.isOpen, Vw_conn, isCompact_closedBall _ _, isCompact_closedBall _ _,
      (convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.2 (by norm_num)),
      (convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.2 (by norm_num)), s0, s1 i m hm, hd,
      ball_two _ (by norm_num), ball_two _ (by norm_num)⟩
  · obtain ⟨u, h1, h2⟩ := Set.not_disjoint_iff.1 hd
    refine le_trans (iInf_le_of_le ⟨ContinuousMap.const ℝ u, fun _ _ => s0 h1⟩ (iInf_le_of_le h1 (iInf_le _ h2))) ?_
    refine le_trans (le_of_eq ?_) zero_le
    have : ∀ v : ℂ, ext d v v = 0 := fun v => by unfold ext; rw [d.2.self_eq_zero, ENNReal.ofReal_zero]
    unfold S06.length
    simp only [ContinuousMap.const_apply, this, Finset.sum_const_zero, ENNReal.iSup_zero]

/-- The mesh sizes of two consecutive levels. -/
lemma scale_prev (n : ℕ) : ∃ i : Fin 2, scale (n - 1) = tau i * scale n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact ⟨0, by subst h; simp [tau]⟩
  · refine ⟨1, ?_⟩
    simp only [tau, scale, one_ne_zero, ite_false]
    rw [← Real.exp_add, Nat.cast_sub h]
    congr 1; push_cast; ring

lemma aff_ctr {s : ℝ} (x y τ : ℝ) (hs : 0 < s) :
    aff (128 * s) (x : ℂ) ⟨(y - x) / s / 128, 4 * τ / 128⟩ = (y : ℂ) + (4 * (τ * s) : ℝ) * Complex.I := by
  apply Complex.ext
  · simp only [aff, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.I_re, Complex.I_im, mul_zero, add_zero]
    field_simp; ring
  · simp only [aff, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    field_simp

lemma dist_aff {ρ : ℝ} (hρ : 0 < ρ) (x u v : ℂ) : dist (aff ρ x u) (aff ρ x v) = ρ * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, show aff ρ x u - aff ρ x v = (ρ : ℂ) * (u - v) by simp only [aff]; ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hρ.le]

lemma box_eq (n : ℕ) (x : ℝ) : aff (128 * scale n) (x : ℂ) '' points Vw ⊆ connectorBox n x := by
  rintro _ ⟨u, hu, rfl⟩
  have hs := scale_pos n
  obtain ⟨h1, h2, h3⟩ := mem_Vw.1 hu
  have e1 : (aff (128 * scale n) (x : ℂ) u).re = 128 * scale n * u.re + x := by simp [aff]
  have e2 : (aff (128 * scale n) (x : ℂ) u).im = 128 * scale n * u.im := by simp [aff]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, add_sub_cancel_right, abs_mul, abs_of_pos (by positivity)]; nlinarith
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith

/-- **The node cost against the fixed family.** -/
theorem node_le {M : ℂ → ℂ → ℝ≥0∞} {d : ContMetric} {n : ℕ} {x : ℝ} {κ : ℝ≥0∞} (h : Dm M d (128 * scale n) x κ)
    (h0 : κ ≠ 0) (hκ : κ ≠ ⊤) : nodeCost M n x ≤ 51 * (κ * tot (ext d)) := by
  have hs := scale_pos n
  have hρ : 0 < 128 * scale n := by positivity
  obtain ⟨i, hi⟩ := scale_prev n
  obtain ⟨b1, b2⟩ := tau_bd i
  have c0 : boxCenter n x = aff (128 * scale n) (x : ℂ) (ctr (tau 0) 0) := by
    have := aff_ctr x x (tau 0) hs
    rw [sub_self, zero_div, zero_div] at this
    simp only [ctr, Int.cast_zero, zero_div]
    rw [this, boxCenter]; simp [tau]
  have w0 : windingCost M (boxCenter n x) (scale n) ≤ 12 * (κ * tot (ext d)) := by
    have e : scale n = 128 * scale n * (tau 0 / 128) := by simp only [tau, ite_true]; ring
    rw [c0]; nth_rewrite 2 [e]
    refine (wind_le h h0 hκ hρ fun u hu => near_Vw (i := 0) (ctr_re zero_rng _) rfl hu.2).trans ?_
    refine (mul_le_mul' le_rfl (wind_tot d (i := 0) (m := 0) zero_rng (by
      rw [sub_self, norm_zero]; simp only [tau, ite_true]; norm_num))).trans (le_of_eq (by ring))
  have wj : ∀ j : Fin 3, windingCost M (boxCenter (n - 1) (mesh (n - 1) (x + ((j : ℕ) - 1 : ℝ) * scale n))) (scale (n - 1)) +
      setCost M (connectorBox n x) (terminal n x) (terminal (n - 1) (mesh (n - 1) (x + ((j : ℕ) - 1 : ℝ) * scale n))) ≤
        13 * (κ * tot (ext d)) := fun j => by
    set y := mesh (n - 1) (x + ((j : ℕ) - 1 : ℝ) * scale n) with hy
    have hσ := scale_pos (n - 1)
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hj2 : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
    have f1 := Int.floor_le ((x + ((j : ℕ) - 1 : ℝ) * scale n) / scale (n - 1))
    have f2 := Int.lt_floor_add_one ((x + ((j : ℕ) - 1 : ℝ) * scale n) / scale (n - 1))
    rw [le_div_iff₀ hσ] at f1
    rw [div_lt_iff₀ hσ] at f2
    have y1 : y ≤ x + ((j : ℕ) - 1 : ℝ) * scale n := by rw [hy, mesh, mul_comm]; exact f1
    have y2 : x + ((j : ℕ) - 1 : ℝ) * scale n < y + scale (n - 1) := by
      refine f2.trans_le (le_of_eq ?_); rw [hy, mesh]; ring
    set o := (y - x) / scale n with ho
    have eo : o * scale n = y - x := div_mul_cancel₀ _ hs.ne'
    have o1 : o ≤ 1 := by
      rw [ho, div_le_iff₀ hs]; nlinarith
    have o2 : -4 < o := by
      rw [ho, lt_div_iff₀ hs]; rw [hi] at y2; nlinarith
    let m : ℤ := round (100 * o)
    have hmr : |100 * o - m| ≤ 1 / 2 := abs_sub_round _
    rw [abs_le] at hmr
    have hm : m ∈ rng := by
      rw [mem_rng]
      constructor
      · have : (-401 : ℝ) < m := by linarith [hmr.2]
        have : (-401 : ℤ) < m := by exact_mod_cast this
        omega
      · have : (m : ℝ) < 401 := by linarith [hmr.1]
        have : m < (401 : ℤ) := by exact_mod_cast this
        omega
    let c : ℂ := ⟨o / 128, 4 * tau i / 128⟩
    have ec : boxCenter (n - 1) y = aff (128 * scale n) (x : ℂ) c := by
      rw [boxCenter, hi]; exact (aff_ctr x y (tau i) hs).symm
    have hcm : ‖ctr (tau i) m - c‖ ≤ 1 / 25600 := by
      have : ctr (tau i) m - c = ((m / 100 / 128 - o / 128 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ctr, c]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hmr.1, hmr.2]
    have hc1 : |c.re| ≤ 6 / 128 := by
      show |o / 128| ≤ _
      rw [abs_le]; constructor <;> linarith
    have w1 : windingCost M (boxCenter (n - 1) y) (scale (n - 1)) ≤ κ * (12 * tot (ext d)) := by
      have e : scale (n - 1) = 128 * scale n * (tau i / 128) := by rw [hi]; ring
      rw [ec, e]
      refine (wind_le h h0 hκ hρ fun u hu => near_Vw (i := i) hc1 rfl hu.2).trans ?_
      exact mul_le_mul' le_rfl (wind_tot d hm (hcm.trans (by linarith)))
    have w2 : setCost M (connectorBox n x) (terminal n x) (terminal (n - 1) y) ≤ κ * tot (ext d) := by
      refine (set_le h h0 hκ (U := points Vw) (A := Metric.closedBall (ctr 1 0) (1 / 1024))
        (B := Metric.closedBall (ctr (tau i) m) (1 / 1024)) Subset.rfl (box_eq n x) ?_ ?_).trans
        (mul_le_mul' le_rfl (con_tot d hm))
      · rintro _ ⟨u, hu, rfl⟩
        rw [Metric.mem_closedBall] at hu
        rw [terminal, Metric.mem_closedBall, c0, show tau 0 = 1 from ite_eq_left rfl, dist_aff hρ]
        nlinarith
      · rintro _ ⟨u, hu, rfl⟩
        rw [Metric.mem_closedBall] at hu
        have h3 := dist_triangle u (ctr (tau i) m) c
        rw [← dist_eq_norm] at hcm
        rw [terminal, Metric.mem_closedBall, ec, dist_aff hρ, hi]
        nlinarith
    refine (add_le_add w1 w2).trans (le_of_eq ?_)
    ring
  unfold S06.nodeCost
  refine (add_le_add w0 (Finset.sum_le_sum fun j _ => wj j)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end CriticalFK.P125
