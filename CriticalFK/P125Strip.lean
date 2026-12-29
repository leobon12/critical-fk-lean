import CriticalFK.P125Loop
import CriticalFK.P125Meas
import LQGMetric.Papers.DFGPS.T1_5Centre

/-! P125. The set cost of a continuous metric is the set distance of the library, and the winding
cost is bounded by four strip crossings, with some freedom in the centre. -/

noncomputable section
open Set Topology LQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace CriticalFK.P125

theorem setCost_ext (d : ContMetric) (U A B : Set ℂ) :
    S06.setCost (ext d) U A B = DFGPS.setDistIn d A B U := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => le_iInf fun γ => ?_
    let p : C(ℝ, ℂ) := ⟨fun t => d.unpt (γ.1.extend t), d.continuous_unpt.comp γ.1.continuous_extend⟩
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U := fun t ht => by
      obtain ⟨x, hx, he⟩ := γ.2 ⟨t, ht⟩
      have : p t = x := by
        show d.unpt (γ.1.extend t) = x
        rw [γ.1.extend_apply ht]; exact he.symm
      rw [this]; exact hx
    refine iInf_le_of_le ⟨p, hp⟩ (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · show d.unpt (γ.1.extend 0) ∈ A
      rw [γ.1.extend_zero]; exact hu
    · show d.unpt (γ.1.extend 1) ∈ B
      rw [γ.1.extend_one]; exact hv
    · rw [length_ext]; exact le_rfl
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => ?_
    refine iInf₂_le_of_le _ h0 (iInf₂_le_of_le _ h1 ?_)
    rw [length_ext]
    obtain ⟨γ, hl, hr⟩ := exists_path (P := fun t => d.pt (p.1 t)) zero_le_one (d.continuous_pt.comp p.1.continuous)
    refine (internalEDist_le_pathLength γ fun t => ?_).trans (le_of_eq hl)
    have : γ t ∈ (fun t => d.pt (p.1 t)) '' Icc 0 1 := hr ▸ mem_range_self t
    obtain ⟨s, hs, he⟩ := this
    exact ⟨p.1 s, p.2 s hs, he⟩

/-! ### The strips -/

/-- The strip on the side `k` of the ring, unit size. -/
def stU (k : Fin 4) : Set ℂ :=
  co 0 (fr 1 k) ⁻¹' {u | -(7 / 5) < u.re ∧ u.re < 7 / 5 ∧ 28 / 25 < u.im ∧ u.im < 32 / 25}
def stA (k : Fin 4) : Set ℂ := co 0 (fr 1 k) ⁻¹' {u | u.re = -(27 / 20) ∧ 23 / 20 ≤ u.im ∧ u.im ≤ 5 / 4}
def stB (k : Fin 4) : Set ℂ := co 0 (fr 1 k) ⁻¹' {u | u.re = 27 / 20 ∧ 23 / 20 ≤ u.im ∧ u.im ≤ 5 / 4}

/-- The affine chart of the disk with centre `z` and radius `r`. -/
def aff (r : ℝ) (z w : ℂ) : ℂ := (r : ℂ) * w + z

lemma norm_fr {r : ℝ} (hr : 0 < r) (k : Fin 4) : ‖fr r k‖ = r := by
  simp [fr, abs_of_pos hr]

lemma co_aff {r : ℝ} (hr : 0 < r) (z z₀ u : ℂ) (k : Fin 4) :
    co z (fr r k) (aff r z₀ u) = co 0 (fr 1 k) u + (z₀ - z) / fr r k := by
  have h1 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h2 : (-Complex.I) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)
  simp only [co, fr, aff, Complex.ofReal_one, mul_one, sub_zero]
  field_simp
  ring

lemma norm_co {r : ℝ} (hr : 0 < r) (z x : ℂ) (k : Fin 4) : ‖x - z‖ = r * ‖co z (fr r k) x‖ := by
  rw [co, norm_div, norm_fr hr]; field_simp

/-- **The winding cost is bounded by four strip crossings**, for all centres near `z₀`. -/
theorem winding_strips (d : ContMetric) {z z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z₀ - z‖ ≤ r / 50) :
    S06.windingCost (ext d) z r ≤
      3 * ∑ k, S06.setCost (ext d) (aff r z₀ '' stU k) (aff r z₀ '' stA k) (aff r z₀ '' stB k) := by
  have hs : ∀ k, |((z₀ - z) / fr r k).re| ≤ 1 / 50 ∧ |((z₀ - z) / fr r k).im| ≤ 1 / 50 := fun k => by
    have h : ‖(z₀ - z) / fr r k‖ ≤ 1 / 50 := by
      rw [norm_div, norm_fr hr, div_le_iff₀ hr]; linarith
    exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩
  have key : ∀ q : (k : Fin 4) → {p : S06.InteriorPath (aff r z₀ '' stU k) //
      p.1 0 ∈ aff r z₀ '' stA k ∧ p.1 1 ∈ aff r z₀ '' stB k},
      S06.windingCost (ext d) z r ≤ 3 * ∑ k, S06.length (ext d) (q k).1.1 0 1 := fun q => by
    refine (winding_le d hr (fun k => (q k).1.1) (fun k => ?_) fun k t ht => ?_).trans
      (le_of_eq (by simp only [length_ext]))
    · obtain ⟨h1, h2⟩ := hs k
      rw [abs_le] at h1 h2
      refine ⟨(q k).1.1.continuous, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
      · obtain ⟨u, hu, he⟩ := (q k).1.2 t ht
        rw [← he, co_aff hr, Complex.add_im]
        obtain ⟨_, _, h3, h4⟩ := hu
        linarith
      · obtain ⟨u, hu, he⟩ := (q k).1.2 t ht
        rw [← he, co_aff hr, Complex.add_im]
        obtain ⟨_, _, h3, h4⟩ := hu
        linarith
      · obtain ⟨u, hu, he⟩ := (q k).2.1
        rw [← he, co_aff hr, Complex.add_re, hu.1]
        linarith
      · obtain ⟨u, hu, he⟩ := (q k).2.2
        rw [← he, co_aff hr, Complex.add_re, hu.1]
        linarith
    · obtain ⟨h1, h2⟩ := hs k
      rw [abs_le] at h1 h2
      obtain ⟨u, ⟨h3, h4, h5, h6⟩, he⟩ := (q k).1.2 t ht
      have hn := norm_co hr z ((q k).1.1 t) k
      have hc : co z (fr r k) ((q k).1.1 t) = co 0 (fr 1 k) u + (z₀ - z) / fr r k := by rw [← he, co_aff hr]
      set c := co z (fr r k) ((q k).1.1 t)
      have a1 : -(71 / 50) ≤ c.re := by rw [hc, Complex.add_re]; linarith
      have a2 : c.re ≤ 71 / 50 := by rw [hc, Complex.add_re]; linarith
      have a3 : 11 / 10 ≤ c.im := by rw [hc, Complex.add_im]; linarith
      have a4 : c.im ≤ 13 / 10 := by rw [hc, Complex.add_im]; linarith
      have a5 : 1 < ‖c‖ := lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (Complex.abs_im_le_norm c))
      have a6 : ‖c‖ < 2 := by
        have : ‖c‖ ^ 2 < 2 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
      show r < dist _ _ ∧ dist _ _ < 2 * r
      rw [dist_eq_norm, hn]
      constructor <;> nlinarith
  by_cases ht : ∃ k, S06.setCost (ext d) (aff r z₀ '' stU k) (aff r z₀ '' stA k) (aff r z₀ '' stB k) = ⊤
  · rw [ENNReal.sum_eq_top.2 (by obtain ⟨k, hk⟩ := ht; exact ⟨k, Finset.mem_univ k, hk⟩),
      ENNReal.mul_top (by norm_num)]
    exact le_top
  push Not at ht
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : ((ε / 12 : NNReal) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (div_pos hε (by norm_num)).ne'
  have hq : ∀ k, ∃ p : {p : S06.InteriorPath (aff r z₀ '' stU k) //
      p.1 0 ∈ aff r z₀ '' stA k ∧ p.1 1 ∈ aff r z₀ '' stB k}, S06.length (ext d) p.1.1 0 1 ≤
      S06.setCost (ext d) (aff r z₀ '' stU k) (aff r z₀ '' stA k) (aff r z₀ '' stB k) + (ε / 12 : NNReal) := fun k => by
    have h := ENNReal.lt_add_right (ht k) hε'
    conv at h => lhs; unfold S06.setCost
    simp only [iInf_lt_iff] at h
    obtain ⟨p, h0, h1, h⟩ := h
    exact ⟨⟨p, h0, h1⟩, h.le⟩
  choose q hq using hq
  refine (key q).trans ((mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => hq k)).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast (NNReal.eq (by push_cast; ring) : (3 : NNReal) * (4 * (ε / 12)) = ε)

end CriticalFK.P125
