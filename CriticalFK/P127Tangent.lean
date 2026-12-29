import CriticalFK.P127Length
import CriticalFK.P127Cells
import Mathlib.MeasureTheory.Covering.Vitali

/-! P127, deterministic part 3: a path which moves along the circle inside a thin collar is long, when the
cells with a cheap annulus have a finite total width. Vitali selection on the abscissas. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical ComplexConjugate
namespace CriticalFK.P127
open CriticalFK.S06

def Bad (D : ℂ → ℂ → ℝ≥0∞) (χ : ℂ) (κ : ℝ) (c : ℕ × ℤ) : Prop :=
  |xc κ c| ≤ 1 - κ ∧ cross D (χ * ctr κ c) (rad κ c.1) < ENNReal.ofReal (rad κ c.1)

/-- The width of a cell with a cheap annulus. -/
def badw (D : ℂ → ℂ → ℝ≥0∞) (χ : ℂ) (κ : ℝ) (c : ℕ × ℤ) : ℝ≥0∞ :=
  if Bad D χ κ c then ENNReal.ofReal (msh κ c.1) else 0

theorem dist_turn {χ : ℂ} (hχ : ‖χ‖ = 1) (z w : ℂ) : dist z (χ * w) = dist (conj χ * z) w := by
  have h : conj χ * χ = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ]; norm_num
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖z - χ * w‖ = ‖conj χ * (z - χ * w)‖ := by rw [norm_mul, RCLike.norm_conj, hχ, one_mul]
    _ = _ := by congr 1; linear_combination (-w) * h

theorem tangent {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) {χ : ℂ} (hχ : ‖χ‖ = 1) {D : ℂ → ℂ → ℝ≥0∞}
    (hs : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, D x y = D y x)
    (hT : ∑' c, badw D χ κ c ≠ ⊤) :
    ∃ N : ℕ, ∀ p : ℝ → ℂ, Continuous p → ∀ t0 t1 : ℝ, 0 ≤ t0 → t0 ≤ t1 → t1 ≤ 1 →
      (∀ t ∈ Icc t0 t1, p t ∈ Metric.ball (0 : ℂ) 1) →
      (∀ t ∈ Icc t0 t1, |(conj χ * p t).re| ≤ 1 - 2 * κ ∧ 0 < (conj χ * p t).im ∧
        top (conj χ * p t).re - (conj χ * p t).im ≤ dep κ N) →
      κ ≤ |(conj χ * p t0).re - (conj χ * p t1).re| → ENNReal.ofReal (κ / 40) ≤ length D p 0 1 := by
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hT).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < κ / 8)))).exists
  refine ⟨F.sup Prod.fst + 1, fun p hp t0 t1 ht0 ht01 ht1 hU hq hmove => ?_⟩
  set N := F.sup Prod.fst + 1 with hN
  set q : ℝ → ℂ := fun t => conj χ * p t with hqd
  have cq : Continuous q := continuous_const.mul hp
  have nq : ∀ t, ‖q t‖ = ‖p t‖ := fun t => by simp only [hqd]; rw [norm_mul, RCLike.norm_conj, hχ, one_mul]
  let B : Set (ℕ × ℤ) := {c | N ≤ c.1 ∧ Bad D χ κ c}
  let C : Set (ℕ × ℤ) := {c | |xc κ c| ≤ 1 - κ ∧ ENNReal.ofReal (rad κ c.1) ≤ cross D (χ * ctr κ c) (rad κ c.1) ∧
    ∃ τ ∈ Icc t0 t1, dist (p τ) (χ * ctr κ c) ≤ rad κ c.1}
  let I : Set ℝ := uIcc (q t0).re (q t1).re
  -- the shadows cover
  have hcov : I ⊆ (⋃ c ∈ B, Metric.closedBall (xc κ c) (msh κ c.1)) ∪ ⋃ c ∈ C, Metric.closedBall (xc κ c) (2 * rad κ c.1) := by
    intro x hx
    obtain ⟨τ, hτ, hτx⟩ := intermediate_value_uIcc (f := fun t => (q t).re)
      (Complex.continuous_re.comp cq).continuousOn hx
    rw [uIcc_of_le ht01] at hτ
    obtain ⟨b1, b2, b3⟩ := hq τ hτ
    have hd : 0 < top (q τ).re - (q τ).im := by
      refine sub_pos.2 (Real.lt_sqrt_of_sq_lt ?_)
      have h2 : ‖q τ‖ ^ 2 < 1 := by
        rw [nq]; have := mem_ball_zero_iff.1 (hU τ hτ); have := norm_nonneg (p τ); nlinarith
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
      nlinarith
    obtain ⟨c, c1, c2, c3, c4⟩ := exists_cell h0 h1 b1 N hd b3
    have hxm : x ∈ Metric.closedBall (xc κ c) (msh κ c.1) := by
      rw [Metric.mem_closedBall, Real.dist_eq, ← hτx]; exact c3
    by_cases hb : Bad D χ κ c
    · exact Or.inl (mem_biUnion (show c ∈ B from ⟨c1, hb⟩) hxm)
    · refine Or.inr (mem_biUnion (show c ∈ C from ⟨c2, ?_, τ, hτ, ?_⟩) (Metric.closedBall_subset_closedBall ?_ hxm))
      · by_contra h; exact hb ⟨c2, not_le.1 h⟩
      · rw [dist_turn hχ]; exact c4
      · linarith [msh_le_rad h0 h1 c.1, rad_pos h0 h1 c.1]
  obtain ⟨u, huC, hdis, hen⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall C (xc κ)
    (fun c => 2 * rad κ c.1) 1 (fun c _ => by linarith [rad_le h0 h1 c.1]) 5 (by norm_num)
  have hcov' : I ⊆ (⋃ c ∈ B, Metric.closedBall (xc κ c) (msh κ c.1)) ∪ ⋃ c ∈ u, Metric.closedBall (xc κ c) (5 * (2 * rad κ c.1)) := by
    refine hcov.trans (union_subset_union_right _ (iUnion₂_subset fun c hc => ?_))
    obtain ⟨b, hb, hs⟩ := hen c hc
    exact hs.trans (subset_biUnion_of_mem (u := fun b => Metric.closedBall (xc κ b) (5 * (2 * rad κ b.1))) hb)
  -- the bad part
  have hBv : volume (⋃ c ∈ B, Metric.closedBall (xc κ c) (msh κ c.1)) ≤ 2 * ENNReal.ofReal (κ / 8) := by
    refine (measure_biUnion_le volume (to_countable B) _).trans ?_
    refine le_trans ?_ (mul_le_mul_right hF.le 2)
    rw [← ENNReal.tsum_mul_left]
    have hBF : ∀ c ∈ B, c ∉ F := fun c hc hcF => by
      have h2 : c.1 ≤ F.sup Prod.fst := Finset.le_sup (f := Prod.fst) hcF
      have := hc.1
      omega
    let j : B → {c // c ∉ F} := fun c => ⟨c.1, hBF c.1 c.2⟩
    have hj : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
    refine le_trans (ENNReal.tsum_le_tsum fun c => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hj _)
    rw [Real.volume_closedBall]
    simp only [j, badw, ite_eq_left c.2.2]
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp
  -- the good part
  have hU' : ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, D (p s) (p t) = D (p t) (p s) := fun s hs' t ht =>
    hs _ (hU s hs') _ (hU t ht)
  have hcr : ∀ c : ℕ × ℤ, ∃ s t, c ∈ C → t0 ≤ s ∧ s ≤ t ∧ t ≤ t1 ∧
      (∀ v ∈ Icc s t, dist (p v) (χ * ctr κ c) ≤ 2 * rad κ c.1) ∧
      ENNReal.ofReal (rad κ c.1) ≤ D (p s) (p t) := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨-, hc2, τ, hτ, hτd⟩ := hc
      have hr := rad_le h0 h1 c.1
      have hfar : 2 * rad κ c.1 ≤ dist (p t0) (χ * ctr κ c) ∨ 2 * rad κ c.1 ≤ dist (p t1) (χ * ctr κ c) := by
        by_contra h
        rw [not_or, not_le, not_le, dist_turn hχ, dist_turn hχ] at h
        have e : |(q t0).re - (q t1).re| ≤ dist (q t0) (q t1) := by
          rw [← Complex.sub_re, dist_eq_norm]; exact Complex.abs_re_le_norm _
        have e2 := dist_triangle_right (q t0) (q t1) (ctr κ c)
        have e3 : κ ≤ |(q t0).re - (q t1).re| := hmove
        have h3 : dist (q t0) (ctr κ c) < _ := h.1
        have h4 : dist (q t1) (ctr κ c) < _ := h.2
        linarith
      obtain ⟨s, t, d1, d2, d3, d4, d5⟩ := exists_crossing hp hU' hτ (rad_pos h0 h1 c.1).le hτd hfar
      exact ⟨s, t, fun _ => ⟨d1, d2, d3, d4, hc2.trans d5⟩⟩
    · exact ⟨0, 0, fun h => absurd h hc⟩
  choose s t hst using hcr
  have hsum : ∑' c : u, ENNReal.ofReal (rad κ c.1.1) ≤ length D p 0 1 := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun G => ?_
    refine le_trans (Finset.sum_le_sum fun c _ => (hst c.1 (huC c.2)).2.2.2.2)
      (sum_intervals D p (fun c : u => s c.1) (fun c : u => t c.1) G 1 (fun c _ => ?_) fun c _ c' _ hne => ?_)
    · obtain ⟨d1, d2, d3, -, -⟩ := hst c.1 (huC c.2)
      exact ⟨ht0.trans d1, d2, d3.trans ht1⟩
    · obtain ⟨-, d2, -, d4, -⟩ := hst c.1 (huC c.2)
      obtain ⟨-, e2, -, e4, -⟩ := hst c'.1 (huC c'.2)
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      have hd := hdis c.2 c'.2 fun h => hne (Subtype.ext h)
      have key : ∀ b : ℕ × ℤ, ∀ v : ℝ, dist (p v) (χ * ctr κ b) ≤ 2 * rad κ b.1 →
          (q v).re ∈ Metric.closedBall (xc κ b) (2 * rad κ b.1) := fun b v hv => by
        rw [Metric.mem_closedBall, Real.dist_eq]
        rw [dist_turn hχ, dist_eq_norm] at hv
        exact (Complex.abs_re_le_norm (q v - ctr κ b)).trans hv
      exact Set.disjoint_left.1 hd (key c.1 (max (s c.1) (s c'.1)) (d4 _ ⟨le_max_left _ _, max_le d2 h.1⟩))
        (key c'.1 (max (s c.1) (s c'.1)) (e4 _ ⟨le_max_right _ _, max_le h.2 e2⟩))
  have hGv : volume (⋃ c ∈ u, Metric.closedBall (xc κ c) (5 * (2 * rad κ c.1))) ≤ 20 * length D p 0 1 := by
    refine (measure_biUnion_le volume (to_countable u) _).trans ?_
    refine le_trans ?_ (mul_le_mul_right hsum 20)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun c => ?_
    rw [Real.volume_closedBall, show 2 * (5 * (2 * rad κ c.1.1)) = 20 * rad κ c.1.1 by ring,
      ENNReal.ofReal_mul (by norm_num)]
    simp
  have hI : ENNReal.ofReal κ ≤ volume I := by
    rw [Real.volume_interval, abs_sub_comm]; exact ENNReal.ofReal_le_ofReal hmove
  have hfin : ENNReal.ofReal κ ≤ 2 * ENNReal.ofReal (κ / 8) + 20 * length D p 0 1 :=
    hI.trans ((measure_mono hcov').trans ((measure_union_le _ _).trans (add_le_add hBv hGv)))
  by_cases hL : length D p 0 1 = ⊤
  · rw [hL]; exact le_top
  · rw [← ENNReal.ofReal_toReal hL] at hfin ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, show (20 : ℝ≥0∞) = ENNReal.ofReal 20 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
    linarith

end CriticalFK.P127
