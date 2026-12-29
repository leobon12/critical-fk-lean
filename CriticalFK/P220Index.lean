import CriticalFK.S10DefsWalls
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.N1_1

/-! Winding of closed plane paths, by continuous logarithms, and what it says about
connected sets of the sphere which avoid the path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
open IGBlueprint.Lib.N29_5Fin
namespace CriticalFK.P220

/-- The closed path `g` turns `n` times about `z`. -/
def Turns (g : ℝ → ℂ) (z : ℂ) (n : ℤ) : Prop :=
  ∃ L, LiftOn g 0 1 z L ∧ L 1 - L 0 = n * (2 * Real.pi * Complex.I)

variable {g g' : ℝ → ℂ} {z z' : ℂ} {n m : ℤ}

theorem Turns.off (h : Turns g z n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ≠ z := by
  obtain ⟨L, hL, -⟩ := h
  intro he
  have := hL.2 t ht
  rw [he, sub_self] at this
  exact Complex.exp_ne_zero _ this

theorem Turns.unique (h : Turns g z n) (h' : Turns g z m) : n = m := by
  obtain ⟨L, hL, e⟩ := h
  obtain ⟨M, hM, e'⟩ := h'
  have hc := const_of_exp_one (S := Icc (0 : ℝ) 1) isPreconnected_Icc (hL.1.sub hM.1)
    (fun t ht => by
      show Complex.exp (L t - M t) = 1
      have h1 := hL.2 t ht
      rw [Complex.exp_sub, h1, hM.2 t ht, div_self]
      rw [← h1]; exact Complex.exp_ne_zero _)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hd : (n : ℂ) * (2 * Real.pi * Complex.I) = m * (2 * Real.pi * Complex.I) := by
    have hc' : L 0 - M 0 = L 1 - M 1 := hc
    rw [← e, ← e']
    linear_combination -hc'
  have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hd
  exact_mod_cast this

theorem exists_turns (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ z) : ∃ n, Turns g z n := by
  obtain ⟨L, hL⟩ := exists_liftOn zero_le_one hg hz
  have h1 : Complex.exp (L 1) = Complex.exp (L 0) := by
    rw [hL.2 1 (right_mem_Icc.2 zero_le_one), hL.2 0 (left_mem_Icc.2 zero_le_one), h01]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  exact ⟨n, L, hL, by rw [hn]; ring⟩

/-- Rouché's principle, with moved centre. -/
theorem Turns.close (h : Turns g z n) (hg : ContinuousOn g (Icc 0 1))
    (hg' : ContinuousOn g' (Icc 0 1)) (h01 : g 0 = g 1) (h01' : g' 0 = g' 1)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖(g' t - z') - (g t - z)‖ < ‖g t - z‖) : Turns g' z' n := by
  obtain ⟨L, hL, e⟩ := h
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, g t - z ≠ 0 := fun t ht h => by
    have := hc t ht
    rw [h, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (g' t - z') / (g t - z) ∈ Complex.slitPlane := by
    intro t ht
    have h1 : (g' t - z') / (g t - z) = 1 + ((g' t - z') - (g t - z)) / (g t - z) := by
      field_simp [h0 t ht]; ring
    rw [h1]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 t ht))]
    exact hc t ht
  refine ⟨fun t => L t + Complex.log ((g' t - z') / (g t - z)), ⟨?_, fun t ht => ?_⟩, ?_⟩
  · exact hL.1.add (ContinuousOn.clog ((hg'.sub continuousOn_const).div
      (hg.sub continuousOn_const) h0) hs)
  · rw [Complex.exp_add, hL.2 t ht, Complex.exp_log (Complex.slitPlane_ne_zero (hs t ht))]
    exact mul_div_cancel₀ _ (h0 t ht)
  · simp only [h01, h01', ← e]
    ring

/-- No turn about a point outside a ball which contains the path. -/
theorem turns_far {c : ℂ} (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - c‖ < ‖c - z‖) : Turns g z 0 := by
  have h : Turns (fun _ => c) z 0 := by
    have hne : c - z ≠ 0 := by
      intro h
      have := hc 0 (left_mem_Icc.2 zero_le_one)
      rw [h, norm_zero] at this
      exact absurd this (not_lt.2 (norm_nonneg _))
    exact ⟨fun _ => Complex.log (c - z), ⟨continuousOn_const, fun t _ => Complex.exp_log hne⟩,
      by simp⟩
  refine h.close continuousOn_const hg rfl h01 fun t ht => ?_
  rw [sub_sub_sub_cancel_right]
  exact hc t ht

theorem Turns.near (h : Turns g z n) (hg : ContinuousOn g (Icc 0 1)) (h01 : g 0 = g 1) :
    ∀ᶠ w in 𝓝 z, Turns g w n := by
  have hK : IsCompact (g '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hg
  have hz : z ∉ g '' Icc 0 1 := by rintro ⟨t, ht, e⟩; exact h.off ht e
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hz
  filter_upwards [ball_mem_nhds z hδ] with w hw
  refine h.close hg hg h01 h01 fun t ht => ?_
  have h1 : δ ≤ ‖g t - z‖ := by
    by_contra hcon
    exact hd (show g t ∈ ball z δ by rw [mem_ball, dist_eq_norm]; exact not_le.1 hcon)
      ⟨t, ht, rfl⟩
  rw [sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
  exact (mem_ball.1 hw).trans_le h1

/-- A connected set of the sphere off the path keeps a nonzero winding number. -/
theorem Turns.spread (h : Turns g z n) (hn : n ≠ 0) (hg : ContinuousOn g (Icc 0 1))
    (h01 : g 0 = g 1) {C : Set Sph} (hC : IsPreconnected C)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, pt (g t) ∉ C) (hz : pt z ∈ C) :
    ∀ x ∈ C, ∃ w, x = pt w ∧ Turns g w n := by
  have hK : IsCompact (g '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  let A : Set Sph := pt '' {w | Turns g w n}
  have hA : IsOpen A := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_iff_mem_nhds.2 fun w hw => hw.near hg h01)
  let B : Set Sph := pt '' {w | ∃ m ≠ n, Turns g w m} ∪ (pt '' closedBall 0 R)ᶜ
  have hB : IsOpen B := by
    refine (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_iff_mem_nhds.2 ?_)).union
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
    rintro w ⟨m, hm, hw⟩
    filter_upwards [hw.near hg h01] with q hq using ⟨m, hm, hq⟩
  have hfar : ∀ w : ℂ, R ≤ ‖w‖ → Turns g w 0 := fun w hw =>
    turns_far (c := 0) hg h01 fun t ht => by
      have := hR ⟨t, ht, rfl⟩
      rw [mem_ball_zero_iff] at this
      simpa using this.trans_le hw
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ (⟨w', ⟨m, hm, hw'⟩, he⟩ | h1)
    · have : w' = w := OnePoint.coe_injective he
      subst this
      exact hm (hw'.unique hw)
    · apply h1
      refine ⟨w, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_contra hcon
      exact hn (Turns.unique hw (hfar w (not_le.1 hcon).le))
  have hcov : C ⊆ A ∪ B := by
    intro x hx
    rcases x with _ | w
    · refine Or.inr (Or.inr ?_)
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    · obtain ⟨m, hm⟩ := exists_turns (z := w) hg h01 fun t ht he => hd t ht (by
        rw [he]; exact hx)
      by_cases hmn : m = n
      · exact Or.inl ⟨w, hmn ▸ hm, rfl⟩
      · exact Or.inr (Or.inl ⟨w, ⟨m, hmn, hm⟩, rfl⟩)
  rcases hC.subset_or_subset hA hB hAB hcov with h1 | h1
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := h1 hx
    exact ⟨w, rfl, hw⟩
  · exact absurd (h1 hz) (disjoint_left.1 hAB ⟨z, h, rfl⟩)

/-- A path with nonzero winding about `z` which stays in a ball separates `z`
from every point of the sphere outside the ball. -/
theorem Turns.separates (h : Turns g z n) (hn : n ≠ 0) (hg : ContinuousOn g (Icc 0 1))
    (h01 : g 0 = g 1) {c : ℂ} {r : ℝ} (hr : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - c‖ < r)
    {C : Set Sph} (hC : IsPreconnected C) (hd : ∀ t ∈ Icc (0 : ℝ) 1, pt (g t) ∉ C)
    (hz : pt z ∈ C) : C ⊆ pt '' ball c r := by
  intro x hx
  obtain ⟨w, rfl, hw⟩ := h.spread hn hg h01 hC hd hz x hx
  refine ⟨w, ?_, rfl⟩
  by_contra hcon
  rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hcon
  exact hn (hw.unique (turns_far hg h01 fun t ht => (hr t ht).trans_le hcon))

end CriticalFK.P220
