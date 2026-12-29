import CriticalFK.F09RankIntegral

/-! P584: integrated rank from lower bounds in disjoint scale bands, and a lower bound of
the threshold rank by an injective linear map (p.206). No spanning forest is chosen. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace CriticalFK.P584

/-- Bands with real lower bounds of the rank; negative bounds are allowed. -/
theorem bands_le_rankIntegral {E L J : Type*} [Fintype E] [Fintype L] [Fintype J]
    (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) {g : ℝ} (hg : 0 ≤ g) (lo hi x : J → ℝ)
    (hwidth : ∀ j, g ≤ hi j - lo j)
    (hdis : Pairwise fun i j => Disjoint (Ioc (lo i) (hi i)) (Ioc (lo j) (hi j)))
    (hx : ∀ j, ∀ t ∈ Ioc (lo j) (hi j), x j ≤ (F09.thresholdRank M w a t : ℝ)) :
    g * ∑ j, x j ≤ F09.rankIntegral M w a := by
  let f (j : J) : ℝ → ℝ := (Ioc (lo j) (hi j)).indicator (fun _ => max (x j) 0)
  have hf (j : J) : Integrable (f j) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hmono (t : ℝ) : (∑ j, f j t) ≤ (F09.thresholdRank M w a t : ℝ) := by
    by_cases h : ∃ j, t ∈ Ioc (lo j) (hi j)
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single j]
      · change (Ioc (lo j) (hi j)).indicator (fun _ : ℝ => max (x j) 0) t ≤ _
        rw [Set.indicator_of_mem hj]
        exact max_le (hx j t hj) (Nat.cast_nonneg _)
      · intro i _ hij
        have hi : t ∉ Ioc (lo i) (hi i) := fun hi => Set.disjoint_left.mp (hdis hij) hi hj
        exact Set.indicator_of_notMem hi _
      · simp
    · have hz : ∀ j, f j t = 0 := fun j =>
        Set.indicator_of_notMem (fun hj => h ⟨j, hj⟩) _
      simp only [hz, Finset.sum_const_zero]
      positivity
  have hband (j : J) : g * x j ≤ ∫ t, f j t := by
    have hle : lo j ≤ hi j := by linarith [hwidth j]
    dsimp only [f]
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle),
      smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hg).trans
      (mul_le_mul_of_nonneg_right (hwidth j) (le_max_right _ _))
  calc g * ∑ j, x j = ∑ j, g * x j := by rw [Finset.mul_sum]
    _ ≤ ∑ j, ∫ t, f j t := Finset.sum_le_sum (fun j _ => hband j)
    _ = ∫ t, ∑ j, f j t := (integral_finsetSum _ (fun j _ => hf j)).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun j _ => hf j)
        (F09.integrable_thresholdRank M w a) hmono

/-- Potentials on `N` give column vectors `y`. If only the zero potential has zero image
in the precise rows, in `A` and in `B`, then the rank is at least `|N|-|C|-|I|`. -/
theorem threshold_rank_bound {E L N C I : Type*} [Fintype E] [Fintype L] [Fintype N]
    [Fintype C] [Fintype I] (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) (t : ℝ)
    (y : (N → ℚ) →ₗ[ℚ] (L → ℚ)) (hy : ∀ h l, y h l ≠ 0 → t ≤ Real.log (a l))
    (A : (N → ℚ) →ₗ[ℚ] (C → ℚ)) (B : (N → ℚ) →ₗ[ℚ] (I → ℚ))
    (hinj : ∀ h, (∀ e, Real.log (w e) ≤ t → ∑ l, (M e l : ℚ) * y h l = 0) →
      A h = 0 → B h = 0 → h = 0) :
    Fintype.card N ≤ F09.thresholdRank M w a t + Fintype.card C + Fintype.card I := by
  let R := {e // Real.log (w e) ≤ t}
  let K := {l // t ≤ Real.log (a l)}
  let Q : Matrix R K ℚ := fun i j => (M i.val j.val : ℚ)
  let y' : (N → ℚ) →ₗ[ℚ] (K → ℚ) := (LinearMap.funLeft ℚ ℚ (Subtype.val : K → L)).comp y
  have hQ : ∀ h (e : R), Q.mulVec (y' h) e = ∑ l, (M e.val l : ℚ) * y h l := by
    intro h e
    change (∑ l : K, (M e.val l.val : ℚ) * y h l.val) = _
    apply Fintype.sum_of_injective (fun l : K => l.val) Subtype.val_injective
    · intro l hl
      have hz : y h l = 0 := by
        by_contra hn
        exact hl ⟨⟨l, hy h l hn⟩, rfl⟩
      simp [hz]
    · intro l; rfl
  let Φ : (N → ℚ) →ₗ[ℚ] (LinearMap.range Q.mulVecLin × (C → ℚ) × (I → ℚ)) :=
    (Q.mulVecLin.rangeRestrict.comp y').prod (A.prod B)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg (fun z => z.2.1) hh
    have h3 := congrArg (fun z => z.2.2) hh
    refine hinj h (fun e he => ?_) h2 h3
    rw [← hQ h ⟨e, he⟩]
    exact congrFun (congrArg Subtype.val h1) ⟨e, he⟩
  have h := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  have hr : F09.thresholdRank M w a t = Module.finrank ℚ (LinearMap.range Q.mulVecLin) := by
    unfold F09.thresholdRank Matrix.rank
    congr!
  rw [hr]
  omega

end CriticalFK.P584
