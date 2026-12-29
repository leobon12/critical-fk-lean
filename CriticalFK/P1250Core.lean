import CriticalFK.P1250Side

/-! P1250: the comparison in one common chart, for two simply connected windows, and
the limit of small errors. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped ENNReal
namespace CriticalFK.P1250
open P25 P25.Disc

/-- The nearest boundary point of a component of an intersection lies off one of the sets. -/
theorem cov_dist {X Y : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y) {z y : ℂ}
    (hne : (connectedComponentIn (X ∩ Y) z)ᶜ.Nonempty)
    (hy : y ∈ connectedComponentIn (X ∩ Y) z) :
    infDist y Xᶜ ≤ infDist y (connectedComponentIn (X ∩ Y) z)ᶜ ∨
      infDist y Yᶜ ≤ infDist y (connectedComponentIn (X ∩ Y) z)ᶜ := by
  set O := connectedComponentIn (X ∩ Y) z with hO
  have hOo : IsOpen O := (hX.inter hY).connectedComponentIn
  have hOs : O ⊆ X ∩ Y := connectedComponentIn_subset _ _
  obtain ⟨p, hp, hd⟩ := hOo.isClosed_compl.exists_infDist_eq_dist hne y
  have hr : dist y p ≠ 0 := fun h => hp (dist_eq_zero.1 h ▸ hy)
  have hb : ball y (dist y p) ⊆ O := fun w hw => by
    by_contra hc
    have := infDist_le_dist_of_mem (x := y) (show w ∈ Oᶜ from hc)
    rw [hd, dist_comm y w] at this
    exact absurd hw (by rw [mem_ball]; exact not_lt.2 this)
  have hpn : p ∉ X ∩ Y := fun hpH => hp (by
    have h1 : IsPreconnected (insert p (ball y (dist y p))) :=
      (convex_ball y (dist y p)).isPreconnected.subset_closure (subset_insert _ _)
        (insert_subset (by rw [closure_ball y hr, mem_closedBall, dist_comm]) subset_closure)
    rw [hO, connectedComponentIn_eq hy]
    exact h1.subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_ball_self (lt_of_le_of_ne dist_nonneg hr.symm)))
      (insert_subset hpH (hb.trans hOs)) (mem_insert _ _))
  rw [hd]
  by_cases h : p ∈ X
  · exact Or.inr (infDist_le_dist_of_mem fun k => hpn ⟨h, k⟩)
  · exact Or.inl (infDist_le_dist_of_mem h)

theorem ne_univ {X : Set ℂ} (h : Xᶜ.Nonempty) : X ≠ univ := by
  rintro rfl; simp at h

/-- **The bound in a common chart.** `E₁`, `E₂` are the two averaged errors. -/
theorem core {U₁ U₂ : Window} (s1 : IsSimplyConnected (points U₁))
    (s2 : IsSimplyConnected (points U₂)) (n1 : (points U₁)ᶜ.Nonempty)
    (n2 : (points U₂)ᶜ.Nonempty) {z : ℂ} (hz : z ∈ points U₁ ∩ points U₂) {u : ℂ → ℝ}
    (hu : Harmonic (points U₁ ∩ points U₂) u) {c e : ℝ} {E₁ E₂ : ℝ → ℝ → ℝ≥0∞}
    (h1 : ∀ φ f φ' f', Cell (connectedComponentIn (points U₁ ∩ points U₂) z) z φ f →
      Cell (points U₁) z φ' f' → ∀ t ρ : ℝ, ρ < 1 → ∫⁻ y, dens (points U₁) φ' ρ y *
        part (connectedComponentIn (points U₁ ∩ points U₂) z) φ φ' (1 / 48)
          (1 - Real.exp (-t ^ 2)) t⁻¹ (fun y => u y - c) y ≤ E₁ t ρ)
    (h2 : ∀ φ f φ' f', Cell (connectedComponentIn (points U₁ ∩ points U₂) z) z φ f →
      Cell (points U₂) z φ' f' → ∀ t ρ : ℝ, ρ < 1 → ∫⁻ y, dens (points U₂) φ' ρ y *
        part (connectedComponentIn (points U₁ ∩ points U₂) z) φ φ' (1 / 48)
          (1 - Real.exp (-t ^ 2)) t⁻¹ (fun y => u y - e) y ≤ E₂ t ρ)
    (small : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ᶠ j in atTop,
      E₁ t (rn j) + E₂ t (rn j) ≤ ENNReal.ofReal ε * mass (ball 0 (rn j))) :
    u z ≤ max c e := by
  have hD : MoT.S05M2.Disky (U₁ ⊓ U₂) z := P1132.disky_inter s1 s2 n1 hz
  have hOs : connectedComponentIn (points U₁ ∩ points U₂) z ⊆ points U₁ ∩ points U₂ :=
    connectedComponentIn_subset _ _
  have hOn : (connectedComponentIn (points U₁ ∩ points U₂) z)ᶜ.Nonempty :=
    n1.mono (compl_subset_compl.2 (hOs.trans inter_subset_left))
  obtain ⟨φ, f, hO⟩ := exists_cell (U₁ ⊓ U₂).isOpen.connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 hz) hD.2.1 hD.2.2 (mem_connectedComponentIn hz)
  obtain ⟨φ₁, f₁, hA⟩ := exists_cell U₁.isOpen s1.isPathConnected.isConnected s1 (ne_univ n1) hz.1
  obtain ⟨φ₂, f₂, hB⟩ := exists_cell U₂.isOpen s2.isPathConnected.isConnected s2 (ne_univ n2) hz.2
  set b := max c e with hb
  have key : ∀ ε : ℝ, 0 < ε → u z - b ≤ ε * (1 + 48 ^ 2) := by
    intro ε hε
    obtain ⟨t, ht, -, hj⟩ := small ε hε
    obtain ⟨R, hR, hR2⟩ := two_sides hO hA hB (hOs.trans inter_subset_left)
      (hOs.trans inter_subset_right) (fun y hy => cov_dist U₁.isOpen U₂.isOpen hOn hy)
      (fun x hx => hu x (hOs hx)) (b := b) (wA := fun y => u y - c) (wB := fun y => u y - e)
      (fun y _ => (sub_le_sub_left (le_max_left c e) _).trans (le_abs_self _))
      (fun y _ => (sub_le_sub_left (le_max_right c e) _).trans (le_abs_self _))
      (η := 1 - Real.exp (-t ^ 2)) (by
        have : Real.exp (-t ^ 2) < 1 := by
          rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (pow_pos ht 2))
        linarith) (inv_pos.2 ht) hε
    obtain ⟨j, hj1, hj2⟩ := (hj.and_eventually (rn_ev hR)).exists
    have hm := mass_pos (rn_pos j) (rn_lt j)
    have hm' : mass (ball 0 (rn j)) ≠ ⊤ := (mass_lt_top (rn_lt j)).ne
    have h3 := (hR2 _ hj2 (rn_lt j)).trans (add_le_add le_rfl (mul_le_mul_right
      ((add_le_add (h1 φ f φ₁ f₁ hO hA t _ (rn_lt j)) (h2 φ f φ₂ f₂ hO hB t _ (rn_lt j))).trans
        hj1) _))
    rw [← mul_assoc, ← add_mul, ENNReal.mul_le_mul_iff_left hm hm',
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hε.le (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    linarith
  by_contra hc
  have hpos : 0 < u z - b := by linarith [not_le.1 hc]
  have := key ((u z - b) / (2 * (1 + 48 ^ 2))) (by positivity)
  have e : (u z - b) / (2 * (1 + 48 ^ 2)) * (1 + 48 ^ 2) = (u z - b) / 2 := by
    field_simp
  rw [e] at this
  linarith

end CriticalFK.P1250
