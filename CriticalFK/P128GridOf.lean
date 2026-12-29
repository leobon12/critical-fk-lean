import CriticalFK.P128Grid

/-! P128. U4.10-grid, p.50: the statement. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04 CriticalFK.S06

/-- **U4.10-grid** (p.50). From U4.10-ratio and the barrier and oscillation packets of L4.3; the ballot bound is P95's
theorem, the scale series is elementary (`scale_series`). -/
theorem U4_10_grid_of (hratio : CriticalFK.S06.U4_10_ratio)
    (hbar : CriticalFK.S04.L4_3_barrier)
    (hosc : CriticalFK.S04.U4_2_oscillation) : CriticalFK.S06.U4_10_grid := by
  intro θ hθ
  have hd := deficit_pos hθ
  obtain ⟨γ₀, hγ₀, C₁, hC₁, hR⟩ := hratio θ hθ (48 / deficit θ) (by positivity)
  obtain ⟨Cb, hCb, mb, hB⟩ := hbar
  obtain ⟨hcont, hosc'⟩ := hosc
  obtain ⟨C₂, c, -, hC₂, hc, -, hO, -⟩ := hosc' 10 (by norm_num)
  obtain ⟨-, C₀, hC₀, m, hbal⟩ := P95.U4_2_ballot_of
  set K : ℝ := C₁ + C₂ * Real.exp (324 / c) with hK
  have hK0 : 0 < K := by positivity
  set A₀ : ℝ := 4 * Real.exp 1 * C₀ ^ (5/6 : ℝ) * K ^ (1/6 : ℝ) with hA₀
  have hA0 : 0 < A₀ := by positivity
  set S : ℝ := (∑' n, scaleTerm m n) * ∑' j, bandTerm m j with hS
  have hS0 : 0 ≤ S := mul_nonneg (tsum_nonneg (scaleTerm_nonneg m)) (tsum_nonneg (bandTerm_nonneg m))
  set C : ℝ := Cb + 3 * A₀ * S + Real.exp (deficit θ) with hC
  have hexp1 : 1 ≤ Real.exp (deficit θ) := Real.one_le_exp hd.le
  have hC1 : 1 ≤ C := by have : 0 ≤ 3 * A₀ * S := by positivity
                         linarith
  refine ⟨γ₀, hγ₀, C, by linarith, max mb m, Nat.zero_le _, fun γ hγ y hy => ?_⟩
  have hg0 : 0 < γ := gamma0_spec.1.trans (hγ₀.1.trans hγ.1)
  -- probability of the bad set at the centres
  have hbad : pinnedLaw (gridBad γ θ y) ≤
      ENNReal.ofReal (3 * (A₀ * (1 + y) ^ m * Real.exp (-y)) * S) := by
    refine grid_union (by positivity) fun n x hx j => ?_
    refine band_bound hC₀ hK0 (fun n hn x hx => (hbal n hn x hx).2) hx j ?_ hy
    obtain ⟨hm1, hm2, -⟩ := hR γ hγ n x hx
    have e : ((n + 4 : ℕ) : ℝ) = (n : ℝ) + 4 := by push_cast; ring
    rw [← e] at hm1 hm2
    exact tests_tail hd hc hC₁ hC₂ hm1 hm2 j ((hO (n + 4) x hx _ (by positivity)).2.2)
  set N : Set PlaneField := {h | ¬ Continuous (fun p : ℝ × ℝ => semicircleAverage h p.1 p.2)} with hN
  have hN0 : pinnedLaw N = 0 := hcont
  set Z : Set PlaneField := (barrier y)ᶜ ∪ (gridBad γ θ y ∪ N) with hZ
  refine ⟨(toMeasurable pinnedLaw Z)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    have h1 := (hB y (by linarith)).2
    refine (measure_union_le _ _).trans ((add_le_add h1 ((measure_union_le _ _).trans
      (add_le_add hbad hN0.le))).trans ?_)
    rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy1 : 1 ≤ 1 + y := by linarith
    have p1 : (1 + y) ^ mb ≤ (1 + y) ^ (max mb m) := pow_le_pow_right₀ hy1 (le_max_left _ _)
    have p2 : (1 + y) ^ m ≤ (1 + y) ^ (max mb m) := pow_le_pow_right₀ hy1 (le_max_right _ _)
    calc Cb * (1 + y) ^ mb * Real.exp (-y) + 3 * (A₀ * (1 + y) ^ m * Real.exp (-y)) * S
        = Cb * (1 + y) ^ mb * Real.exp (-y) + 3 * A₀ * S * (1 + y) ^ m * Real.exp (-y) := by ring
      _ ≤ Cb * (1 + y) ^ (max mb m) * Real.exp (-y) +
          3 * A₀ * S * (1 + y) ^ (max mb m) * Real.exp (-y) := by gcongr
      _ = (Cb + 3 * A₀ * S) * (1 + y) ^ (max mb m) * Real.exp (-y) := by ring
      _ ≤ _ := by
          have : Cb + 3 * A₀ * S ≤ C := by linarith
          gcongr
  · exact fun h hh => by_contra fun hn => hh (subset_toMeasurable _ _ (Or.inl hn))
  · intro h hh
    have hh' : h ∉ Z := fun hn => hh (subset_toMeasurable _ _ hn)
    have hbarr : h ∈ barrier y := by_contra fun hn => hh' (Or.inl hn)
    have hgood : h ∉ gridBad γ θ y := fun hn => hh' (Or.inr (Or.inl hn))
    have hct : Continuous (fun p : ℝ × ℝ => semicircleAverage h p.1 p.2) :=
      by_contra fun hn => hh' (Or.inr (Or.inr hn))
    -- the tests at the centres
    have key : ∀ n : ℕ, ∀ x ∈ meshCenters n, ∀ j : ℕ, X h n x ∈ Icc (-y + j) (-y + j + 1) →
        residual γ θ h n x ≤ ENNReal.ofReal (Real.exp (deficit θ * j / 4)) ∧
          oscillation 10 (n + 4) x h ≤ (j : ℝ) / 3 := by
      rintro n x ⟨k, rfl, hk⟩ j hj
      by_contra hcon
      refine hgood (mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨k, label_mem hk, mem_iUnion.2 ⟨j, hk, hbarr, hj, ?_⟩⟩⟩)
      rw [not_and_or, not_le, not_le] at hcon
      exact hcon
    refine ⟨fun n x hx j hj => ⟨(key n x hx j hj).1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩, ?_⟩
    · exact le_mul_of_one_le_left (Real.exp_pos _).le hC1
    · linarith [(key n x hx j hj).2]
    · intro z hz n
      set k := n + 1 with hk
      have hs : 0 < scale k := Real.exp_pos _
      have hs1 : scale k ≤ 1/2 := by
        have : scale k ≤ Real.exp (-1) := Real.exp_le_exp.2 (by
          have : (0 : ℝ) ≤ k := k.cast_nonneg
          linarith)
        have h2 : Real.exp (-1) ≤ 1/2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have := Real.add_one_le_exp (1 : ℝ); norm_num at this ⊢; linarith
        linarith
      set x := mesh k z with hx
      have hxz : x ≤ z ∧ z < x + scale k := by
        have a := Int.floor_le (z / scale k)
        have b := Int.lt_floor_add_one (z / scale k)
        rw [le_div_iff₀ hs] at a
        rw [div_lt_iff₀ hs] at b
        simp only [hx, mesh]
        constructor <;> linarith
      have hzI : z ∈ enlargedInterval := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hxI : x ∈ enlargedInterval := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hxM : x ∈ meshCenters k := ⟨⌊z / scale k⌋, by simp only [hx, mesh]; ring, hxI⟩
      have e : ((k + 4 : ℕ) : ℝ) = (k : ℝ) + 4 := by push_cast; ring
      have hlow : ∀ w ∈ enlargedInterval, 0 ≤ X h k w + y := fun w hw => by
        have := hbarr (k + 4) (by omega) w hw
        rw [e] at this
        simp only [X]; linarith
      have hx0 := hlow x hxI
      obtain ⟨j, hj⟩ : ∃ j : ℕ, X h k x ∈ Icc (-y + j) (-y + j + 1) :=
        ⟨⌊X h k x + y⌋₊, by linarith [Nat.floor_le hx0], by linarith [Nat.lt_floor_add_one (X h k x + y)]⟩
      obtain ⟨hr, ho⟩ := key k x hxM j hj
      have hdist : |X h k z - X h k x| ≤ oscillation 10 (k + 4) x h := by
        have e2 : |X h k z - X h k x| =
            |semicircleAverage h (k + 4 : ℕ) z - semicircleAverage h (k + 4 : ℕ) x| := by
          simp only [X, e]
          rw [abs_sub_comm]; congr 1; ring
        rw [e2]
        have hc' : Continuous fun w : ℝ =>
            |semicircleAverage h (k + 4 : ℕ) w - semicircleAverage h (k + 4 : ℕ) x| :=
          ((hct.comp (continuous_const.prodMk continuous_id)).sub continuous_const).abs
        refine le_csSup ?_ (mem_image_of_mem _ ?_)
        · exact ((isCompact_Icc.inter isCompact_Icc).image hc').bddAbove
        · have e3 : Real.exp (-((k + 4 : ℕ) : ℝ)) = scale k := by rw [e]; rfl
          refine ⟨hzI, ?_⟩
          rw [e3]
          constructor <;> linarith [hxz.1, hxz.2]
      refine (modelRatio_le hg0 hd h k x).trans ((mul_le_mul' hr le_rfl).trans ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have hch := chain_real hd j.cast_nonneg hj hdist ho
      calc Real.exp (deficit θ * j / 4 + -deficit θ * X h k x)
          ≤ Real.exp (deficit θ * (0 + 1) + deficit θ * y + -deficit θ * (X h k z + y) / 3) :=
            Real.exp_le_exp.2 hch
        _ = Real.exp (deficit θ) * Real.exp (deficit θ * y) *
            Real.exp (-deficit θ * (X h k z + y) / 3) := by
            rw [Real.exp_add, Real.exp_add, zero_add, mul_one]
        _ ≤ _ := by
            have : Real.exp (deficit θ) ≤ C := by
              have : 0 ≤ 3 * A₀ * S := by positivity
              linarith
            gcongr

end CriticalFK.P128
