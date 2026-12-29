import CriticalFK.P125Cross
import CriticalFK.P350Main
import CriticalFK.P579PlanDefs

/-! P1485, first part: around every point of the sphere there is a small ring of four strips
such that curves through the strips separate a neighbourhood of the point from the outside. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P1485

/-- The unit of the `k`-th strip. -/
def unit (r : ℝ) (k : Fin 4) : ℂ := (-Complex.I) ^ (k : ℕ) * r

lemma norm_unit {r : ℝ} (hr : 0 < r) (k : Fin 4) : ‖unit r k‖ = r := by
  simp [unit, abs_of_pos hr]

/-- The part of the strip between the abscissas `a` and `b`. -/
def strip (r : ℝ) (k : Fin 4) (a b : ℝ) : Set ℂ :=
  {w | a < (P125.co 0 (unit r k) w).re ∧ (P125.co 0 (unit r k) w).re < b ∧
    11 / 10 < (P125.co 0 (unit r k) w).im ∧ (P125.co 0 (unit r k) w).im < 13 / 10}

lemma isOpen_strip (r k a b) : IsOpen (strip r k a b) := by
  have h := P125.continuous_co 0 (unit r k)
  have h1 := Complex.continuous_re.comp h
  have h2 := Complex.continuous_im.comp h
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))

lemma strip_eq {r : ℝ} (hr : 0 < r) (k a b) : strip r k a b =
    (fun w => w * unit r k) '' (Ioo a b ×ℂ Ioo (11 / 10 : ℝ) (13 / 10)) := by
  have h0 : unit r k ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unit hr]; exact hr.ne')
  ext w
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨P125.co 0 (unit r k) w, ⟨⟨h1, h2⟩, h3, h4⟩, by simp [P125.co, h0]⟩
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    have : P125.co 0 (unit r k) (v * unit r k) = v := by simp [P125.co, h0]
    simp only [strip, mem_ofPred_eq, this]
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

lemma strip_connected {r : ℝ} (hr : 0 < r) (k) {a b : ℝ} (hab : a < b) :
    IsConnected (strip r k a b) := by
  rw [strip_eq hr]
  refine IsConnected.image ⟨⟨⟨(a + b) / 2, 12 / 10⟩, ?_⟩, ?_⟩ _ (by fun_prop)
  · rw [Complex.mem_reProdIm]
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, by norm_num, by norm_num⟩
  · exact (((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo (11 / 10 : ℝ) (13 / 10)).linear_preimage Complex.imLm)).isPreconnected

lemma strip_norm {r : ℝ} (hr : 0 < r) {k w} (h : w ∈ strip r k (-(3 / 2)) (3 / 2)) :
    r < ‖w‖ ∧ ‖w‖ < 3 * r := by
  rw [strip_eq hr] at h
  obtain ⟨v, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := h
  have a1 := (le_abs_self v.im).trans (Complex.abs_im_le_norm v)
  have a2 := Complex.norm_le_abs_re_add_abs_im v
  have a3 : |v.re| < 3 / 2 := abs_lt.2 ⟨h1, h2⟩
  have a4 : |v.im| < 13 / 10 := abs_lt.2 ⟨by linarith, h4⟩
  simp only [norm_mul, norm_unit hr]
  constructor <;> nlinarith

/-- **The ring in the plane.** Curves through the four strips enclose the ball of radius `r`. -/
theorem enclosed {r : ℝ} (hr : 0 < r) {P : Fin 4 → ℝ → ℂ} (hc : ∀ k, Continuous (P k))
    (hs : ∀ k, ∀ t, P k t ∈ strip r k (-(3 / 2)) (3 / 2))
    (h0 : ∀ k, (P125.co 0 (unit r k) (P k 0)).re ≤ -(13 / 10))
    (h1 : ∀ k, 13 / 10 ≤ (P125.co 0 (unit r k) (P k 1)).re) :
    ∃ C : Set ℂ, IsOpen C ∧ ball 0 r ⊆ C ∧ C ⊆ closedBall 0 (3 * r) ∧
      ∀ w ∈ closure C, w ∈ C ∨ ∃ k, w ∈ P k '' Icc 0 1 := by
  set K : Set ℂ := ⋃ k, P k '' Icc 0 1 with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun k =>
    (isCompact_Icc.image (hc k)).isClosed
  have hB : ball (0 : ℂ) r ⊆ Kᶜ := by
    intro w hw hwK
    obtain ⟨k, t, -, rfl⟩ := mem_iUnion.1 hwK
    have := (strip_norm hr (hs k t)).1
    rw [mem_ball_zero_iff] at hw
    linarith
  have h00 : (0 : ℂ) ∈ Kᶜ := hB (mem_ball_self hr)
  have hop : IsOpen (connectedComponentIn Kᶜ 0) := hKc.isOpen_compl.connectedComponentIn
  refine ⟨connectedComponentIn Kᶜ 0, hop, ?_, ?_, ?_⟩
  · exact (convex_ball (0 : ℂ) r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hB
  · intro w hw
    by_contra hn
    rw [mem_closedBall, not_le] at hn
    have hpc : IsPathConnected (connectedComponentIn Kᶜ 0) :=
      hop.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 h00)
    obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 (mem_connectedComponentIn h00) w hw
    let p : ℝ → ℂ := fun t => P (Fin.ofNat 4 ⌊4 * t⌋₊) (min 1 (2 * (4 * t - ⌊4 * t⌋₊)))
    have hp : ∀ k, P k '' Icc 0 1 ⊆ p '' Icc 0 1 := by
      rintro k _ ⟨s, hs, rfl⟩
      have hk : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.2
      have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      have e : 4 * (((k : ℕ) + s / 2) / 4) = ((k : ℕ) : ℝ) + s / 2 := by ring
      have hf : ⌊((k : ℕ) : ℝ) + s / 2⌋₊ = (k : ℕ) :=
        (Nat.floor_eq_iff (by linarith [hs.1])).2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨((k : ℕ) + s / 2) / 4, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      simp only [p, e, hf]
      have e1 : Fin.ofNat 4 (k : ℕ) = k := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt k.2]
      rw [e1]; congr 1; rw [min_eq_right (by linarith [hs.2])]; ring
    have hsep := P125.separates (z := 0) hr (P := P) (fun k =>
      ⟨hc k, fun t _ => (hs k t).2.2.1.le, fun t _ => (hs k t).2.2.2.le, h0 k, h1 k⟩) hp
    obtain ⟨t, ht, hx⟩ := hsep ⟨γ.extend, γ.continuous_extend⟩ (by simp) (by simpa using hn)
    have hmem : γ.extend t ∈ connectedComponentIn Kᶜ 0 := by
      rw [γ.extend_apply ht]; exact hγ _
    obtain ⟨u, hu, hpu⟩ := hx
    refine connectedComponentIn_subset _ _ hmem ?_
    change p u = γ.extend t at hpu
    rw [← hpu, hK]
    refine mem_iUnion.2 ⟨Fin.ofNat 4 ⌊4 * u⌋₊, _, ⟨?_, ?_⟩, rfl⟩
    · exact le_min zero_le_one (by
        have := Nat.floor_le (show (0 : ℝ) ≤ 4 * u by linarith [hu.1]); linarith)
    · exact min_le_left _ _
  · intro w hw
    by_cases hwK : w ∈ K
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hwK
      exact .inr ⟨k, hk⟩
    · refine .inl ?_
      have hpre : IsPreconnected (insert w (connectedComponentIn Kᶜ 0)) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hw subset_closure)
      exact hpre.subset_connectedComponentIn (.inr (mem_connectedComponentIn h00))
        (insert_subset hwK (connectedComponentIn_subset _ _)) (mem_insert _ _)

end CriticalFK.P1485
