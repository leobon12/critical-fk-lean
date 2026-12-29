import CriticalFK.P220Retract
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Small closed paths about a point, off a null family of holes: about a point off the
closed holes (`around`), and about a point of a Jordan curve which the closed holes avoid
(`across`), where the path is cut into one arc on each side of the curve. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric MeasureTheory
namespace CriticalFK.P220

/-- A null family of disjoint open disks. -/
structure Holes {ι : Type*} (G : ι → ℂ ≃ₜ ℂ) : Prop where
  disj : ∀ i j w, ‖(G i).symm w‖ < 1 → ‖(G j).symm w‖ < 1 → i = j
  null : ∀ ε > 0, {k | ε ≤ diam (G k '' closedBall 0 1)}.Finite

variable {ι : Type*} {G : ι → ℂ ≃ₜ ℂ}

theorem open_hole (Φ : ℂ ≃ₜ ℂ) : IsOpen {w | ‖Φ.symm w‖ < 1} :=
  isOpen_lt Φ.symm.continuous.norm continuous_const

theorem rim_near (Φ : ℂ ≃ₜ ℂ) {x : ℂ} (hx : ‖Φ.symm x‖ = 1) {O : Set ℂ} (hO : IsOpen O)
    (hxO : x ∈ O) : ∃ w ∈ O, ‖Φ.symm w‖ < 1 := by
  have h1 : Φ.symm x ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; simp [hx]
  obtain ⟨u, hu, hub⟩ := mem_closure_iff.1 h1 (Φ ⁻¹' O) (hO.preimage Φ.continuous)
    (by simpa using hxO)
  exact ⟨Φ u, hu, by simpa using hub⟩

theorem Holes.rim (h : Holes G) {k j : ι} {x : ℂ} (hk : ‖(G k).symm x‖ = 1) :
    1 ≤ ‖(G j).symm x‖ := by
  by_contra hj
  obtain ⟨w, hw, hwk⟩ := rim_near (G k) hk (open_hole (G j)) (not_le.1 hj)
  obtain rfl := h.disj _ _ _ hwk hw
  exact hj hk.ge

/-- The path which comes from a small generic circle. -/
theorem Holes.core (h : Holes G) (Φ : ℂ ≃ₜ ℂ) (ζ : ℂ)
    (hz : ∀ k, Φ ζ ∉ G k '' closedBall 0 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r₁ > 0, ∀ r, 0 < r → r < r₁ → (∀ k, r ≠ ‖Φ.symm (G k 0) - ζ‖) → ∀ α : ℝ,
      ∃ (g : ℝ → ℂ) (n : ℤ), Continuous g ∧ g 0 = g 1 ∧ n ≠ 0 ∧ Turns g (Φ ζ) n ∧
        (∀ t, dist (g t) (Φ ζ) < ρ) ∧ (∀ t k, 1 ≤ ‖(G k).symm (g t)‖) ∧
        (∀ t, (∀ k, 1 ≤ ‖(G k).symm (Φ (circ ζ r α t))‖) → g t = Φ (circ ζ r α t)) ∧
        ∀ t k, ‖(G k).symm (Φ (circ ζ r α t))‖ < 1 → ‖(G k).symm (g t)‖ = 1 := by
  have hfin := h.null (ρ / 2) (by positivity)
  have h1 : ∀ᶠ w in 𝓝 (Φ ζ), ∀ k ∈ {k | ρ / 2 ≤ diam (G k '' closedBall 0 1)},
      w ∉ G k '' closedBall 0 1 := by
    refine hfin.eventually_all.2 fun k _ => ?_
    exact ((isCompact_closedBall _ _).image (G k).continuous).isClosed.isOpen_compl.mem_nhds (hz k)
  have h2 : ∀ᶠ u in 𝓝 ζ, dist (Φ u) (Φ ζ) < ρ / 2 ∧
      ∀ k ∈ {k | ρ / 2 ≤ diam (G k '' closedBall 0 1)}, Φ u ∉ G k '' closedBall 0 1 :=
    Φ.continuous.continuousAt.eventually ((Metric.eventually_nhds_iff_ball.2 ⟨ρ / 2, by positivity, fun w hw => hw⟩ : ∀ᶠ w in 𝓝 (Φ ζ), dist w (Φ ζ) < ρ / 2).and h1)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨r₁, hr₁, fun r hr hrr hgen α => ?_⟩
  have hd : ∀ t, dist (circ ζ r α t) ζ = r := fun t => by rw [dist_eq_norm, circ_dist hr.le]
  obtain ⟨n, hn, hT⟩ := image_circ_turns Φ hr ζ α
  obtain ⟨g, hg, hg01, hgT, hgoff, hgin⟩ := push_out h.disj h.null
    (Φ.continuous.comp (circ_continuous ζ r α)) (congrArg Φ (circ_closed ζ r α))
    (fun t k he => hgen k (by rw [← circ_dist hr.le ζ α t, ← he]; simp)) hz hT
  refine ⟨g, n, hg, hg01, hn, hgT, fun t => ?_, fun t k => ?_, hgoff, fun t k hk => (hgin t k hk).1⟩
  · have hb := hball (y := circ ζ r α t) (by rw [hd]; exact hrr)
    by_cases hin : ∃ k, ‖(G k).symm (Φ (circ ζ r α t))‖ < 1
    · obtain ⟨k, hk⟩ := hin
      have h3 : ¬ ρ / 2 ≤ diam (G k '' closedBall 0 1) := fun hl => hb.2 k hl (mem_disk hk.le)
      have h4 : dist (g t) (Φ (circ ζ r α t)) ≤ _ := (hgin t k hk).2
      linarith [dist_triangle (g t) (Φ (circ ζ r α t)) (Φ ζ), hb.1]
    · rw [hgoff t fun k => not_lt.1 fun hh => hin ⟨k, hh⟩]
      show dist (Φ (circ ζ r α t)) _ < ρ
      linarith [hb.1]
  · by_cases hin : ∃ k, ‖(G k).symm (Φ (circ ζ r α t))‖ < 1
    · obtain ⟨j, hj⟩ := hin
      exact h.rim (hgin t j hj).1
    · have hoff : ∀ k, 1 ≤ ‖(G k).symm (Φ (circ ζ r α t))‖ :=
        fun k => not_lt.1 fun hh => hin ⟨k, hh⟩
      rw [hgoff t hoff]; exact hoff k

/-- **About a point off the closed holes**, a limit point of the holes. -/
theorem Holes.around [Countable ι] (h : Holes G) {z : ℂ}
    (hz : ∀ k, z ∉ G k '' closedBall 0 1)
    (hlim : ∀ ε > 0, ∃ k w, dist w z < ε ∧ ‖(G k).symm w‖ < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (g : ℝ → ℂ) (n : ℤ), Continuous g ∧ g 0 = g 1 ∧ n ≠ 0 ∧ Turns g z n ∧
      (∀ t, dist (g t) z < ρ) ∧ (∀ t k, 1 ≤ ‖(G k).symm (g t)‖) ∧
      ∃ k, ‖(G k).symm (g 0)‖ = 1 := by
  obtain ⟨r₁, hr₁, hcore⟩ := h.core (Homeomorph.refl ℂ) z hz hρ
  obtain ⟨k, w₀, hw₀, hk₀⟩ := hlim r₁ hr₁
  let O : Set ℂ := ball z r₁ ∩ {w | ‖(G k).symm w‖ < 1}
  have hO : IsOpen O := isOpen_ball.inter (open_hole _)
  let N : Set ℂ := {z} ∪ ⋃ j, sphere z ‖G j 0 - z‖
  have hN : volume N = 0 := by
    refine measure_union_null (measure_singleton z) (measure_iUnion_null fun j => ?_)
    exact Measure.addHaar_sphere _ _ _
  obtain ⟨w, hwO, hwN⟩ : ∃ w ∈ O, w ∉ N := by
    by_contra hcon
    push Not at hcon
    exact (hO.measure_pos volume ⟨w₀, hw₀, hk₀⟩).ne' (measure_mono_null hcon hN)
  have hwz : w ≠ z := fun hh => hwN (Or.inl hh)
  have hr : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hwz)
  obtain ⟨g, n, hg, hg01, hn, hT, hd, hoff, -, hin⟩ := hcore ‖w - z‖ hr
    (by rw [← dist_eq_norm]; exact hwO.1)
    (fun j hj => hwN (Or.inr (mem_iUnion.2 ⟨j, by rw [mem_sphere, dist_eq_norm]; exact hj⟩)))
    (Complex.arg (w - z))
  refine ⟨g, n, hg, hg01, hn, hT, hd, hoff, k, hin 0 k ?_⟩
  have : circ z ‖w - z‖ (Complex.arg (w - z)) 0 = w := by
    simp only [circ, mul_zero, add_zero, Complex.norm_mul_exp_arg_mul_I]; ring
  show ‖(G k).symm (circ z ‖w - z‖ (Complex.arg (w - z)) 0)‖ < 1
  rw [this]; exact hwO.2

theorem circ_norm_sq (β r θ t : ℝ) :
    ‖circ (Complex.exp (β * Complex.I)) r (β + θ) t‖ ^ 2 =
      1 + r ^ 2 + 2 * r * Real.cos (θ + 2 * Real.pi * t) := by
  have e : circ (Complex.exp (β * Complex.I)) r (β + θ) t =
      Complex.exp (β * Complex.I) * (1 + r * Complex.exp ((θ + 2 * Real.pi * t : ℝ) * Complex.I)) := by
    have : ((β + θ + 2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
        β * Complex.I + (θ + 2 * Real.pi * t : ℝ) * Complex.I := by push_cast; ring
    rw [circ, this, Complex.exp_add]; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ + 2 * Real.pi * t)

/-- The part of a small circle about a point of the unit circle in the closed disk. -/
theorem exists_split {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ α τ : ℝ, 0 < τ ∧ τ < 1 ∧ (∀ t ∈ Icc 0 τ, ‖circ ζ r α t‖ ≤ 1) ∧
      ∀ t ∈ Icc τ 1, 1 ≤ ‖circ ζ r α t‖ := by
  have hπ := Real.pi_pos
  set θ := Real.arccos (-(r / 2)) with hθ
  have hcos : Real.cos θ = -(r / 2) := Real.cos_arccos (by linarith) (by linarith)
  have hθ0 : 0 < θ := Real.arccos_pos.2 (by linarith)
  have hθπ : θ < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun he => ?_
    rw [he, Real.cos_pi] at hcos; linarith
  have hζe : Complex.exp (Complex.arg ζ * Complex.I) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    simpa [hζ] using this
  have key := fun t => circ_norm_sq (Complex.arg ζ) r θ t
  rw [hζe] at key
  refine ⟨Complex.arg ζ + θ, 1 - θ / Real.pi, by rw [sub_pos, div_lt_one hπ]; exact hθπ,
    by linarith [div_pos hθ0 hπ], fun t ht => ?_, fun t ht => ?_⟩
  · have h2 : 2 * Real.pi * t ≤ 2 * Real.pi - 2 * θ := by
      have := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * Real.pi)
      rwa [show 2 * Real.pi * (1 - θ / Real.pi) = 2 * Real.pi - 2 * θ by field_simp] at this
    have h1 : 0 ≤ 2 * Real.pi * t := mul_nonneg (by positivity) ht.1
    have hc : Real.cos (θ + 2 * Real.pi * t) ≤ -(r / 2) := by
      rw [← hcos]
      rcases le_total (θ + 2 * Real.pi * t) Real.pi with h | h
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le h (by linarith)
      · rw [← Real.cos_two_pi_sub (θ + 2 * Real.pi * t)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith) (by linarith)
    have := key t
    have h3 : ‖circ ζ r (Complex.arg ζ + θ) t‖ ^ 2 ≤ 1 := by rw [this]; nlinarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3
  · have h2 : 2 * Real.pi - 2 * θ ≤ 2 * Real.pi * t := by
      have := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0 ≤ 2 * Real.pi)
      rwa [show 2 * Real.pi * (1 - θ / Real.pi) = 2 * Real.pi - 2 * θ by field_simp] at this
    have h1 : 2 * Real.pi * t ≤ 2 * Real.pi := by nlinarith [ht.2]
    have hc : -(r / 2) ≤ Real.cos (θ + 2 * Real.pi * t) := by
      rw [← hcos, ← Real.cos_sub_two_pi (θ + 2 * Real.pi * t),
        ← Real.cos_abs (θ + 2 * Real.pi * t - 2 * Real.pi)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθπ.le
        (abs_le.2 ⟨by linarith, by linarith⟩)
    have := key t
    have h3 : 1 ≤ ‖circ ζ r (Complex.arg ζ + θ) t‖ ^ 2 := by rw [this]; nlinarith
    exact (one_le_sq_iff₀ (norm_nonneg _)).1 h3

/-- **About a point of a Jordan curve**, which the closed holes avoid. -/
theorem Holes.across [Countable ι] (h : Holes G) (Φ : ℂ ≃ₜ ℂ)
    (hside : ∀ k, Disjoint (G k '' closedBall 0 1) (Φ '' sphere 0 1)) {z : ℂ}
    (hz : z ∈ Φ '' sphere 0 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (g : ℝ → ℂ) (n : ℤ) (τ : ℝ), Continuous g ∧ g 0 = g 1 ∧ n ≠ 0 ∧ Turns g z n ∧
      (∀ t, dist (g t) z < ρ) ∧ (∀ t k, 1 ≤ ‖(G k).symm (g t)‖) ∧ 0 < τ ∧ τ < 1 ∧
      (∀ t ∈ Icc 0 τ, ‖Φ.symm (g t)‖ ≤ 1) ∧ ∀ t ∈ Icc τ 1, 1 ≤ ‖Φ.symm (g t)‖ := by
  obtain ⟨ζ, hζ, rfl⟩ := hz
  have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
  obtain ⟨r₁, hr₁, hcore⟩ := h.core Φ ζ
    (fun k hk => disjoint_left.1 (hside k) hk ⟨ζ, hζ, rfl⟩) hρ
  obtain ⟨r, ⟨hr0, hr⟩, hgen⟩ : ∃ r ∈ Ioo 0 (min r₁ 1), r ∉ range fun k => ‖Φ.symm (G k 0) - ζ‖ := by
    by_contra hcon
    push Not at hcon
    have := (countable_range fun k => ‖Φ.symm (G k 0) - ζ‖).mono hcon
    exact (Cardinal.Real.Ioo_countable_iff.1 this).not_gt (lt_min hr₁ one_pos)
  obtain ⟨α, τ, hτ0, hτ1, hin, hout⟩ := exists_split hζ1 hr0 (hr.trans_le (min_le_right _ _))
  obtain ⟨g, n, hg, hg01, hn, hT, hd, hoff, hsame, hrim⟩ := hcore r hr0
    (hr.trans_le (min_le_left _ _)) (fun k hk => hgen ⟨k, hk.symm⟩) α
  -- a closed hole stays on its side
  have hstay : ∀ k, ∀ x ∈ G k '' closedBall 0 1, ∀ y ∈ G k '' closedBall 0 1,
      ‖Φ.symm x‖ ≤ 1 → ‖Φ.symm y‖ ≤ 1 := by
    intro k x hx y hy hx1
    by_contra hy1
    have hpc : IsPreconnected ((fun u => ‖Φ.symm u‖) '' (G k '' closedBall 0 1)) :=
      (((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (G k).continuous.continuousOn).image _
        Φ.symm.continuous.norm.continuousOn)
    obtain ⟨u, hu, hu1⟩ := hpc.ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      ⟨hx1, (not_le.1 hy1).le⟩
    exact disjoint_left.1 (hside k) hu ⟨Φ.symm u, by simpa using hu1, by simp⟩
  have hcase : ∀ t, g t = Φ (circ ζ r α t) ∨ ∃ k, Φ (circ ζ r α t) ∈ G k '' closedBall 0 1 ∧
      g t ∈ G k '' closedBall 0 1 := by
    intro t
    by_cases hh : ∃ k, ‖(G k).symm (Φ (circ ζ r α t))‖ < 1
    · obtain ⟨k, hk⟩ := hh
      exact Or.inr ⟨k, mem_disk hk.le, mem_disk (hrim t k hk).le⟩
    · exact Or.inl (hsame t fun k => not_lt.1 fun hk => hh ⟨k, hk⟩)
  refine ⟨g, n, τ, hg, hg01, hn, hT, hd, hoff, hτ0, hτ1, fun t ht => ?_, fun t ht => ?_⟩
  · rcases hcase t with he | ⟨k, h1, h2⟩
    · rw [he, Φ.symm_apply_apply]; exact hin t ht
    · exact hstay k _ h1 _ h2 (by rw [Φ.symm_apply_apply]; exact hin t ht)
  · rcases hcase t with he | ⟨k, h1, h2⟩
    · rw [he, Φ.symm_apply_apply]; exact hout t ht
    · by_contra hlt
      have h3 := hstay k _ h2 _ h1 (not_le.1 hlt).le
      have h4 : ‖Φ.symm (Φ (circ ζ r α t))‖ = 1 :=
        le_antisymm h3 (by rw [Φ.symm_apply_apply]; exact hout t ht)
      exact disjoint_left.1 (hside k) h1 ⟨Φ.symm (Φ (circ ζ r α t)), by simpa using h4, by simp⟩

end CriticalFK.P220
