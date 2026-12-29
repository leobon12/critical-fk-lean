import CriticalFK.P120Paths
import CriticalFK.S06DefsChains

/-! P129: uniform topology of an interior metric on compact sets, and first exits. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P120

variable {D : ℂ → ℂ → ℝ≥0∞} {U K : Set ℂ}

/-- Small `D`-distance from a compact set forces small Euclidean distance, uniformly. -/
theorem uniform_small (hD : InteriorMetric U D) (hK : IsCompact K) (hKU : K ⊆ U)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ U, D x y < ENNReal.ofReal δ → dist x y < ρ := by
  obtain ⟨hdiag, -, hsymm, htri, hcont, htop, -⟩ := hD
  have hloc : ∀ x ∈ K, ∃ V ∈ 𝓝[K] x, ∃ δ > 0, ∀ x' ∈ V, ∀ y ∈ U,
      D x' y < ENNReal.ofReal δ → dist x' y < ρ := by
    intro x hx
    obtain ⟨δ, hδ, h⟩ := htop x (hKU hx) (ρ / 2) (half_pos hρ)
    have h0 : D x x < ENNReal.ofReal (δ / 2) := by
      rw [hdiag x (hKU hx)]; exact ENNReal.ofReal_pos.mpr (half_pos hδ)
    have hc : ContinuousWithinAt (fun x' => D x x') K x := by
      have := (hcont (x, x) ⟨hKU hx, hKU hx⟩).comp (f := fun x' : ℂ => (x, x')) (s := K) (x := x)
        (by fun_prop) (fun x' hx' => ⟨hKU hx, hKU hx'⟩)
      exact this
    have e1 : ∀ᶠ x' in 𝓝[K] x, D x x' < ENNReal.ofReal (δ / 2) := hc (Iio_mem_nhds h0)
    have e2 : ∀ᶠ x' in 𝓝[K] x, x' ∈ K := eventually_mem_nhdsWithin
    have e3 : ∀ᶠ x' in 𝓝[K] x, dist x' x < ρ / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds x (half_pos hρ))
    refine ⟨_, e1.and (e2.and e3), δ / 2, half_pos hδ, ?_⟩
    rintro x' ⟨h1, h2, h3⟩ y hy h4
    have : D x y < ENNReal.ofReal δ := by
      refine (htri x (hKU hx) x' (hKU h2) y hy).trans_lt ?_
      calc _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add h1 h4
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have h5 := h y hy this
    calc dist x' y ≤ dist x' x + dist x y := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add h3 h5
      _ = ρ := by ring
  refine hK.induction_on (p := fun S => ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ U,
    D x y < ENNReal.ofReal δ → dist x y < ρ) ⟨1, one_pos, by simp⟩ ?_ ?_ hloc
  · rintro S T hST ⟨δ, hδ, h⟩; exact ⟨δ, hδ, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
    rintro x (hx | hx) y hy hxy
    · exact h x hx y hy (hxy.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    · exact h' x hx y hy (hxy.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))

/-- A path which leaves the ball of radius `ρ` about its start has a first exit time. -/
theorem first_exit {q : C(ℝ, ℂ)} {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : q 0 = x)
    (h : ∃ s ∈ Icc (0 : ℝ) 1, ρ ≤ dist x (q s)) :
    ∃ s ∈ Icc (0 : ℝ) 1, dist x (q s) = ρ ∧ ∀ u ∈ Icc (0 : ℝ) s, dist x (q u) ≤ ρ := by
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ρ ≤ dist x (q s)}
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const (continuous_const.dist q.continuous))
  have hSn : S.Nonempty := h
  have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hs := hSc.csInf_mem hSn hSb
  set s := sInf S with hsdef
  have hlt : ∀ u, 0 ≤ u → u < s → dist x (q u) < ρ := by
    intro u hu hus
    by_contra hcon
    exact absurd (csInf_le hSb ⟨⟨hu, hus.le.trans hs.1.2⟩, not_lt.mp hcon⟩) (not_le.mpr hus)
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1.1 fun e => ?_
    have := hs.2
    rw [← e, h0, dist_self] at this
    linarith
  have hle : dist x (q s) ≤ ρ := by
    have hc : Tendsto (fun u => dist x (q u)) (𝓝[<] s) (𝓝 (dist x (q s))) :=
      ((continuous_const.dist q.continuous : Continuous fun u => dist x (q u)).tendsto s).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hs0] with u hu
    exact (hlt u hu.1.le hu.2).le
  refine ⟨s, hs.1, le_antisymm hle hs.2, fun u hu => ?_⟩
  rcases hu.2.eq_or_lt with rfl | h
  · exact hle
  · exact (hlt u hu.1 h).le

/-- Close points of a compact set have small `D`-distance, uniformly. -/
theorem uniform_close (hD : InteriorMetric U D) (hK : IsCompact K) (hKU : K ⊆ U)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ r > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < r → D x y < δ := by
  have hdiag := hD.1
  have hcont := hD.2.2.2.2.1
  have hloc : ∀ x ∈ K, ∃ V ∈ 𝓝[K] x, ∃ r > 0, ∀ x' ∈ V, ∀ y ∈ K, dist x' y < r → D x' y < δ := by
    intro x hx
    have h0 : D x x < δ := by rw [hdiag x (hKU hx)]; exact hδ
    have h1 : ∀ᶠ z in 𝓝[U ×ˢ U] (x, x), D z.1 z.2 < δ :=
      hcont (x, x) ⟨hKU hx, hKU hx⟩ (Iio_mem_nhds h0)
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.mp h1
    refine ⟨K ∩ Metric.ball x (r / 2), inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))), r / 2, half_pos hr, ?_⟩
    rintro x' ⟨hx', hx''⟩ y hy hxy
    have hx'' : dist x' x < r / 2 := hx''
    refine h2 (show (x', y) ∈ _ from ⟨?_, hKU hx', hKU hy⟩)
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (by linarith : dist x' x < r) ?_
    calc dist y x ≤ dist y x' + dist x' x := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add (by rwa [dist_comm]) hx''
      _ = r := by ring
  refine hK.induction_on (p := fun S => ∃ r > 0, ∀ x ∈ S, ∀ y ∈ K, dist x y < r → D x y < δ)
    ⟨1, one_pos, by simp⟩ ?_ ?_ hloc
  · rintro S T hST ⟨r, hr, h⟩; exact ⟨r, hr, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    refine ⟨min r r', lt_min hr hr', ?_⟩
    rintro x (hx | hx) y hy hxy
    · exact h x hx y hy (hxy.trans_le (min_le_left _ _))
    · exact h' x hx y hy (hxy.trans_le (min_le_right _ _))

end CriticalFK.P129
