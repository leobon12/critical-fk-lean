import CriticalFK.P201Window

/-! P1155: the boundary of a finite union of discs is good off finitely many points. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
namespace CriticalFK.P1155

/-- Two different circles meet in finitely many points. -/
theorem sphere_inter {c c' : ℂ} {r r' : ℝ} (h : c ≠ c' ∨ r ≠ r') (_ : 0 ≤ r) (_ : 0 ≤ r') :
    (sphere c r ∩ sphere c' r').Finite := by
  by_cases hc : c = c'
  · subst hc
    have hne : r ≠ r' := h.resolve_left (by simp)
    convert Set.finite_empty
    ext z
    simp only [mem_inter_iff, mem_sphere, mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 => hne (h1.symm.trans h2)
  · by_contra hinf
    obtain ⟨T, hT, hcard⟩ := (show (sphere c r ∩ sphere c' r').Infinite from hinf).exists_subset_card_eq 3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hcard
    have hx := hT (show x ∈ _ by simp)
    have hy := hT (show y ∈ _ by simp)
    have hz := hT (show z ∈ _ by simp)
    have h2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    have := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℂ) (P := ℂ) h2 hc hxy
      hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
    rcases this with h | h
    · exact hxz h.symm
    · exact hyz h.symm

/-- Moving towards the centre leads into the disc. -/
theorem move_ball {c z : ℂ} {r : ℝ} (hr : 0 < r) (hz : dist z c = r) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ζ ∈ ball z (r / 4), infDist ζ (ball c r) < s →
      ζ + s • ((4 / r : ℝ) • (c - z)) ∈ ball c r := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < r / 16 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs ζ hζ hd
  have hs : 0 < s := hs
  obtain ⟨y, hy, hζy⟩ := (infDist_lt_iff ⟨c, mem_ball_self hr⟩).1 hd
  rw [mem_ball] at hζ hy ⊢
  have a1 : dist ζ c < r + s := (dist_triangle ζ y c).trans_lt (by linarith)
  rw [dist_eq_norm] at a1 hζ hz ⊢
  have hl : 4 * s / r < 1 := by rw [div_lt_one hr]; linarith
  have hl0 : 0 ≤ 4 * s / r := by positivity
  have e : ζ + s • ((4 / r : ℝ) • (c - z)) - c =
      (1 - 4 * s / r : ℝ) • (ζ - c) + (4 * s / r : ℝ) • (ζ - z) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hl0]
  have b1 : (1 - 4 * s / r) * ‖ζ - c‖ ≤ (1 - 4 * s / r) * (r + s) :=
    mul_le_mul_of_nonneg_left a1.le (by linarith)
  have b2 : 4 * s / r * ‖ζ - z‖ ≤ 4 * s / r * (r / 4) := mul_le_mul_of_nonneg_left hζ.le hl0
  have b3 : 4 * s / r * r = 4 * s := by field_simp
  nlinarith [mul_nonneg hl0 hs.le]

/-- **Good boundary**, written out. -/
theorem balls_good (t : Finset ℕ) (c : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ N : Finset ℂ, ∀ z ∈ closure (⋃ i ∈ t, ball (c i) (r i)), z ∉ N → ∃ v : ℂ, ∃ q > 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ζ ∈ ball z q, infDist ζ (⋃ i ∈ t, ball (c i) (r i)) < s →
        ζ + s • v ∈ ⋃ i ∈ t, ball (c i) (r i) := by
  classical
  set F := ⋃ i ∈ t, ball (c i) (r i) with hF
  let D : ℕ × ℕ → Set ℂ := fun p => if c p.1 ≠ c p.2 ∨ r p.1 ≠ r p.2 then
    sphere (c p.1) (r p.1) ∩ sphere (c p.2) (r p.2) else ∅
  have hD : ∀ p, (D p).Finite := fun p => by
    simp only [D]; split_ifs with h
    · exact sphere_inter h (hr _).le (hr _).le
    · exact Set.finite_empty
  have hfin : (⋃ p ∈ t ×ˢ t, D p).Finite := (t ×ˢ t).finite_toSet.biUnion fun p _ => hD p
  refine ⟨hfin.toFinset, fun z hz hzN => ?_⟩
  have hzN' : ∀ i ∈ t, ∀ j ∈ t, dist z (c i) = r i → dist z (c j) = r j → c i = c j ∧ r i = r j := by
    intro i hi j hj h1 h2
    by_contra h
    refine hzN (hfin.mem_toFinset.2 (mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, ?_⟩))
    have h' : c i ≠ c j ∨ r i ≠ r j := by by_contra h3; push Not at h3; exact h h3
    show z ∈ if _ then _ else _
    rw [ite_eq_left h']; exact ⟨h1, h2⟩
  have hFo : IsOpen F := isOpen_biUnion fun _ _ => isOpen_ball
  by_cases hzF : z ∈ F
  · obtain ⟨q, hq, h⟩ := Metric.isOpen_iff.1 hFo z hzF
    exact ⟨0, q, hq, Eventually.of_forall fun s ζ hζ _ => by simpa using h hζ⟩
  -- a boundary point of one of the discs
  have hcl : closure F ⊆ ⋃ i ∈ t, closedBall (c i) (r i) := by
    rw [hF]
    exact closure_minimal (iUnion₂_mono fun i _ => ball_subset_closedBall)
      (isClosed_biUnion_finset fun i _ => isClosed_closedBall)
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcl hz)
  have hoff : ∀ j ∈ t, r j ≤ dist z (c j) := fun j hj => not_lt.1 fun h =>
    hzF (mem_iUnion₂.2 ⟨j, hj, h⟩)
  have hzi' : dist z (c i) = r i := le_antisymm hzi (hoff i hi)
  -- the other discs are far away
  have hfar : ∃ q > 0, ∀ j ∈ t, (c j ≠ c i ∨ r j ≠ r i) → r j + q ≤ dist z (c j) := by
    have : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ j ∈ t, (c j ≠ c i ∨ r j ≠ r i) → r j + q ≤ dist z (c j) := by
      refine (Filter.eventually_all_finset t).2 fun j hj => ?_
      by_cases h : c j ≠ c i ∨ r j ≠ r i
      · have h1 : r j < dist z (c j) := lt_of_le_of_ne (hoff j hj) fun h2 => by
          obtain ⟨a, b⟩ := hzN' j hj i hi h2.symm hzi'
          rcases h with h | h
          · exact h a
          · exact h b
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 h1))] with q hq _
        have : q < dist z (c j) - r j := hq
        linarith
      · exact Eventually.of_forall fun q h' => absurd h' h
    obtain ⟨q, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨q, h2, h1⟩
  obtain ⟨q, hq, hfar⟩ := hfar
  refine ⟨(4 / r i : ℝ) • (c i - z), min (q / 2) (r i / 4), lt_min (by positivity) (by have := hr i; positivity), ?_⟩
  have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < q / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [move_ball (hr i) hzi', hsm] with s h1 h2 ζ hζ hd
  refine mem_iUnion₂.2 ⟨i, hi, h1 ζ (ball_subset_ball (min_le_right _ _) hζ) ?_⟩
  obtain ⟨y, hy, hζy⟩ := (infDist_lt_iff ⟨c i, mem_iUnion₂.2 ⟨i, hi, mem_ball_self (hr i)⟩⟩).1 hd
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
  have hsame : c j = c i ∧ r j = r i := by
    by_contra h
    have h' : c j ≠ c i ∨ r j ≠ r i := by by_contra h3; push Not at h3; exact h h3
    have b1 := hfar j hj h'
    have b2 : dist ζ z < q / 2 := (mem_ball.1 hζ).trans_le (min_le_left _ _)
    have b3 : dist y (c j) < r j := hyj
    have b4 := dist_triangle z ζ (c j)
    have b5 := dist_triangle ζ y (c j)
    rw [dist_comm z ζ] at b4
    linarith
  rw [hsame.1, hsame.2] at hyj
  exact (infDist_le_dist_of_mem hyj).trans_lt hζy

end CriticalFK.P1155
