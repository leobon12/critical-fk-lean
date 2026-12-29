import CriticalFK.P130Reach

/-! P130: the common approach point of finitely many labels, on both sides of the strip (deterministic). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P130
open CriticalFK.S06 CriticalFK.P120

variable {γ θ : ℝ}

theorem exists_small (N : ℕ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ (N : ℝ≥0∞) * δ ≤ η := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, one_ne_zero, by simp⟩
  · refine ⟨η / N, (ENNReal.div_pos hη.ne' (ENNReal.natCast_ne_top N)).ne', ?_⟩
    exact ENNReal.mul_div_le

theorem side_cases {z : ℂ} (hz : z.im = 0 ∨ z.im = Real.pi) : ∃ u, z.im = side u := by
  rcases hz with h | h
  · exact ⟨false, by simpa [side] using h⟩
  · exact ⟨true, by simpa [side] using h⟩

theorem go_reach (r : Bool) (k : ℤ) {n : ℕ} (hn : k.natAbs ≤ n) : ∃ m ≤ 2 * n, go r k m = go r 0 n := by
  cases r
  · refine ⟨(k + n).toNat, by omega, ?_⟩
    simp only [go, Bool.false_eq_true, ite_false]; omega
  · refine ⟨(n - k).toNat, by omega, ?_⟩
    simp only [go, ite_true]; omega

/-- **Deterministic access.** -/
theorem access (hα : 0 ≤ alpha γ θ) {D : ℂ → ℂ → ℝ≥0∞} (hD : SemiMetric Str D) (w : ℂ → ℝ≥0∞) {M : Measure ℂ}
    (hM : GoodLen M) (hS : ∑' j, slabSum γ θ (weightedDistance Str D w) M j ≠ ⊤) (r : Bool)
    (hj : ∀ ε : ℝ≥0∞, 0 < ε → ∃ᶠ n : ℕ in atTop,
      weightedDistance Str D w (mid (go r 0 n) false) (mid (go r 0 n) true) < ε)
    {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, (z i).im = 0 ∨ (z i).im = Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℂ, v ∈ Str ∧ dist (S04.compactify v) (if r then 1 else -1) < ε ∧
      ∃ p : Fin n → InteriorPath Str, ∀ i, (p i).1 0 = v ∧
        dist (S04.compactify ((p i).1 1)) (S04.compactify (z i)) < ε ∧
        weightedLength D w (p i).1 ≤ 4 * (∑' j, slabSum γ θ (weightedDistance Str D w) M j) *
          M {w | w.im = (z i).im ∧ (if r then (z i).re ≤ w.re else w.re ≤ (z i).re)} ^ alpha γ θ + ENNReal.ofReal ε := by
  set Δ := weightedDistance Str D w with hΔd
  have hΔ : SemiMetric Str Δ := semi_wdist hD w
  set S := ∑' j, slabSum γ θ Δ M j with hSd
  set E : ℝ≥0∞ := ENNReal.ofReal (ε / 8) with hE
  have hE0 : 0 < E := ENNReal.ofReal_pos.2 (by positivity)
  have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hE8 : 8 * E = ENNReal.ofReal ε := by
    rw [hE, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hMt : M univ ^ alpha γ θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα hM.1.ne
  have hfin : ∀ j u, coarseCost (slabD Δ j u r) ≠ ⊤ := fun j u =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top hS (ENNReal.le_tsum j)) hMt) (coarse_all hα hM j u r)
  choose u hu using fun i => side_cases (hz i)
  obtain ⟨R, hR⟩ := compactify_near r hε
  -- the slab far away
  have hlim : Tendsto (fun n : ℕ => slabSum γ θ Δ M (go r 0 n) * M univ ^ alpha γ θ) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hS).comp (Nat.cofinite_eq_atTop ▸ (go_inj r 0).tendsto_cofinite)
    have := ENNReal.Tendsto.mul_const h1 (Or.inr hMt)
    rwa [zero_mul] at this
  have hbig : ∀ᶠ N : ℕ in atTop, R + 1 ≤ N ∧ ∀ i, (round (z i).re).natAbs ≤ N := by
    refine (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R + 1))).and ?_
    exact eventually_all.2 fun i => eventually_ge_atTop _
  obtain ⟨N, hN1, ⟨hN2, hN3⟩, hN4⟩ :=
    ((hj E hE0).and_eventually (hbig.and (hlim.eventually (gt_mem_nhds hE0)))).exists
  obtain ⟨δ, hδ, hδE⟩ := exists_small (6 * N + 3) hE0
  have hc : ∀ j u, Nonempty (Circ Δ (mid j u) (1 / 4) (wind Δ j u r + δ)) := fun j u =>
    exists_circ (ne_top_of_le_ne_top (hfin j u) (wind_le Δ j u r)) hδ
  let c : ∀ j u, Circ Δ (mid j u) (1 / 4) (wind Δ j u r + δ) := fun j u => (hc j u).some
  set J := go r 0 N with hJ
  set v := (c J false).path.1 0 with hv
  have hin : ∀ j u, (c j u).path.1 0 ∈ Str := fun j u => ann_mid_strip j u ((c j u).path.2 0 (by simp))
  have hwE : ∀ u, wind Δ J u r ≤ E := fun u => (wind_le Δ J u r).trans ((coarse_all hα hM J u r).trans hN4.le)
  have hδ1 : δ ≤ E := le_trans (by
    calc δ = 1 * δ := (one_mul δ).symm
      _ ≤ ((6 * N + 3 : ℕ) : ℝ≥0∞) * δ := mul_le_mul' (by exact_mod_cast (by omega : 1 ≤ 6 * N + 3)) le_rfl) hδE
  -- the join of the two sides
  have hjoin : ∀ u, Δ v ((c J u).path.1 0) ≤ 5 * E := by
    intro u
    cases u
    · rw [hΔ.1 _ (hin J false)]; exact zero_le
    · refine (join hD w (c J false) (c J true) hN1).trans ?_
      calc _ ≤ (E + E) + E + (E + E) := by
            gcongr
            · exact hwE false
            · exact hwE true
        _ = 5 * E := by ring
  have key : ∀ i, ∃ p : InteriorPath Str, p.1 0 = v ∧ dist (S04.compactify (p.1 1)) (S04.compactify (z i)) < ε ∧
      weightedLength D w p.1 ≤ 4 * S * M {w | w.im = (z i).im ∧ (if r then (z i).re ≤ w.re else w.re ≤ (z i).re)} ^
        alpha γ θ + ENNReal.ofReal ε := by
    intro i
    obtain ⟨m, hm, hmJ⟩ := go_reach r _ (hN3 i)
    obtain ⟨ε', hε', hcont⟩ := Metric.continuousAt_iff.1 (compactify_cont (hz i)) ε hε
    obtain ⟨y, hy, hyz, hle⟩ := reach hα hΔ hM hδ (fun j => c j (u i)) hS (hu i) m
      (ε := min ε' (ε / 8)) (lt_min hε' (by positivity))
    rw [hmJ] at hle
    set T := tail M (u i) r (z i).re with hT
    have hTe : M {w | w.im = (z i).im ∧ (if r then (z i).re ≤ w.re else w.re ≤ (z i).re)} = T := by
      rw [hT, hu i]; rfl
    rw [hTe]
    have hfinT : 4 * S * T ^ alpha γ θ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hS)
      (ENNReal.rpow_ne_top_of_nonneg hα ((tail_le _ _ _ _).trans_lt hM.1).ne)
    have h1 : Δ v y ≤ 4 * S * T ^ alpha γ θ + 7 * E := by
      refine (hΔ.2.2 _ (hin J false) _ (hin J (u i)) _ hy).trans ?_
      calc _ ≤ 5 * E + (4 * S * T ^ alpha γ θ + E + E) := by
            refine add_le_add (hjoin (u i)) (hle.trans ?_)
            gcongr
            · refine le_trans (mul_le_mul' ?_ le_rfl) hδE
              exact_mod_cast (by omega : 3 * m + 1 ≤ 6 * N + 3)
            · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = _ := by ring
    have h2 : Δ v y < 4 * S * T ^ alpha γ θ + ENNReal.ofReal ε := by
      refine h1.trans_lt (ENNReal.add_lt_add_left hfinT ?_)
      rw [← hE8, show (8 : ℝ≥0∞) = 7 + 1 by norm_num, add_mul, one_mul]
      exact ENNReal.lt_add_right (ENNReal.mul_ne_top (by simp) hEt) hE0.ne'
    obtain ⟨p, p0, p1, hp⟩ := exists_path h2
    exact ⟨p, p0, by rw [p1]; exact hcont (hyz.trans_le (min_le_left _ _)), hp.le⟩
  choose p hp using key
  refine ⟨v, hin J false, hR v ?_, p, hp⟩
  have h1 := ann_mid_re ((c J false).path.2 0 (by simp))
  rw [← hv] at h1
  cases r
  · have h2 : ((J : ℤ) : ℝ) = -(N : ℝ) := by simp [hJ, go]
    rw [h2] at h1
    simp only [Bool.false_eq_true, ite_false]; linarith [h1.2]
  · have h2 : ((J : ℤ) : ℝ) = (N : ℝ) := by simp [hJ, go]
    rw [h2] at h1
    simp only [ite_true]; linarith [h1.1]

end CriticalFK.P130
