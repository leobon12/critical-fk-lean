import CriticalFK.P1893Parts
import CriticalFK.P1957
import CriticalFK.P1960Defs

/-! P1984: near a typical scale no step of a sweep lies near a cutoff. So the exchange of the ring words of the sweeps, which moves
the size of a ring step by at most 2 P^(3/4), changes no rank. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1984
open I01 P1402 P1923 P1957 P1893

/-- No upward move of the word lies in the window (θ - C P^(3/4), θ]. -/
def Clear (w : List S08.RawMove) (θ δ : ℝ) : Prop := ∀ z ∈ w, ¬ (θ - δ < (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ θ)

theorem clear_of {w : List S08.RawMove} {θ δ : ℝ} (h : bigMoves w true (θ - δ) = bigMoves w true θ) : Clear w θ δ := by
  rintro z hz ⟨h1, h2⟩
  unfold bigMoves at h
  simp only [ite_true] at h
  have hs : (w.filter fun z => decide (θ < (z.2 : ℝ))).Sublist (w.filter fun z => decide (θ - δ < (z.2 : ℝ))) :=
    List.monotone_filter_right w fun a ha => by simp only [decide_eq_true_eq] at ha ⊢; linarith
  have he := hs.eq_of_length h.symm
  have hm : z ∈ w.filter fun z => decide (θ - δ < (z.2 : ℝ)) := List.mem_filter.2 ⟨hz, by simpa using h1⟩
  rw [← he] at hm
  have := (List.mem_filter.1 hm).2
  simp only [decide_eq_true_eq] at this
  linarith

/-- One sweep, one cutoff: f is the size of the cutoff at the scale s. -/
theorem clear_near {c : FiniteChartCode} {P : ℕ → ℝ} (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) {f : ChartScales → ℝ}
    (hf : Continuous f) {s : ChartScales} (h0 : 0 < f s) {i : ℕ} (hi : i < c.key.schema.sweeps)
    (h1 : ∀ (a : Fin 2) (t : ℝ≥0), (t : ℝ) ≤ s.2.1 i → |leap (s.2.2 i) a t| ≠ f s)
    (h2 : ∀ (a : Fin 2) (t : ℝ≥0), (t : ℝ) = s.2.1 i → |leap (s.2.2 i) a t| < f s) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, keyScales c (P j) k ∈ V →
      Clear (keyWord c k i) (P j * f (keyScales c (P j) k)) (4 * P j ^ (3/4 : ℝ)) := by
  obtain ⟨η, hη, hev⟩ := num_near (s.2.2 i) h0 h1 h2
  have c1 : Continuous fun s' : ChartScales => s'.2.2 i := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have c2 : Continuous fun s' : ChartScales => s'.2.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have n1 := (c1.tendsto s).eventually hev
  have n2 := (c2.tendsto s).eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ η ∧ ρ ≤ f s := ⟨min η (f s), lt_min hη h0, min_le_left _ _, min_le_right _ _⟩
  have n3 := (hf.tendsto s).eventually (Metric.ball_mem_nhds _ (half_pos hρ))
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 (n1.and (n2.and n3))
  refine ⟨V, hVo, hsV, ?_⟩
  have hlim : Tendsto (fun j => 4 * P j ^ (-(1/4) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp hP).const_mul 4
  filter_upwards [hlim.eventually_lt_const (half_pos hρ)] with j hj k hk
  obtain ⟨e1, e2, e3⟩ := hV _ hk
  have hp : 0 < P j := by linarith [hP1 j]
  have hpp : 0 ≤ P j ^ (3/4 : ℝ) := by positivity
  set θ := P j * f (keyScales c (P j) k) with hθ
  have e3 : |f (keyScales c (P j) k) - f s| < ρ / 2 := e3
  have hdur : (keyScales c (P j) k).2.1 i = ((keyWord c k i).length : ℝ) / F05.peelingTime (P j) := ite_eq_left hi
  have h2' : P j ^ (3/4 : ℝ) / P j = P j ^ (-(1/4) : ℝ) := by rw [← Real.rpow_sub_one hp.ne']; norm_num
  have key : ∀ θ', |θ' - θ| ≤ 4 * P j ^ (3/4 : ℝ) → bigMoves (keyWord c k i) true θ' = num (s.2.2 i) (s.2.1 i) (f s) true := by
    intro θ' hθ'
    have e4 : |θ' / P j - f (keyScales c (P j) k)| < ρ / 2 := by
      have h3 : θ' / P j - f (keyScales c (P j) k) = (θ' - θ) / P j := by rw [hθ]; field_simp
      rw [h3, abs_div, abs_of_pos hp]
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right hθ' hp.le) ?_
      rwa [mul_div_assoc, h2']
    have e5 : |θ' / P j - f s| < ρ := by
      have := abs_sub_le (θ' / P j) (f (keyScales c (P j) k)) (f s)
      linarith
    have hpos : 0 < θ' := by
      have h3 : 0 < θ' / P j := by linarith [(abs_lt.1 e5).1]
      exact (div_pos_iff_of_pos_right hp).1 h3
    rw [num_word (hP1 j) _ true hpos, ← hdur]
    exact e1 _ _ true e2 (e5.trans_le hρ1)
  refine clear_of ((key _ ?_).trans (key _ ?_).symm)
  · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  · rw [sub_self, abs_zero]; positivity

/-- All cutoffs which a chart reads: those of the jump requests, and those in the names of the callers. -/
structure Calm (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : Prop where
  jump : ∀ i < c.key.schema.sweeps, ∀ ε ∈ jumpCutoffs c, 0 < ε → Clear (keyWord c k i) (ε * P) (4 * P ^ (3/4 : ℝ))
  name : ∀ i < c.key.schema.sweeps, ∀ κ ∈ cutoffs c,
    Clear (keyWord c k i) (κ * (P * lin c (centralForm c) (keyScales c P k))) (4 * P ^ (3/4 : ℝ))

theorem jumpCutoffs_finite (c : FiniteChartCode) : (jumpCutoffs c).Finite := by
  refine ((P1751.requests c).toFinset.finite_toSet.image fun r => match r with
    | .bridge _ ε | .face _ ε | .chunk _ ε _ _ => ε | _ => 0).subset ?_
  rintro ε ⟨r, hr, (⟨a, rfl | rfl⟩ | ⟨a, t, u, rfl⟩)⟩ <;> exact ⟨_, by simpa using hr, rfl⟩

theorem cutoffs_finite (c : FiniteChartCode) : (cutoffs c).Finite := by
  refine ((P1302.callers c).toFinset.finite_toSet.image fun b => ((childName b).map fun q => q.2.1).getD 0).subset ?_
  rintro κ ⟨-, b, hb, f, r, h⟩
  exact ⟨b, by simpa using hb, by simp [h]⟩

/-- The central form has integer coefficients. -/
theorem central_int (c : FiniteChartCode) : ∃ w : Fin c.firsts → ℤ, ∀ i, (w i : ℝ) = centralForm c i := by
  refine ⟨fun i => ∑ j ∈ P865.centrals (P1752.reqs c), if c.key.schema.first[i] = .outer (chunkRank (P1752.reqs c) j) then 1 else 0, fun i => ?_⟩
  unfold centralForm
  rw [Finset.sum_apply]
  push_cast
  exact Finset.sum_congr rfl fun j _ => rfl

theorem central_generic {c : FiniteChartCode} {s : ChartScales} (h : Generic c s) (h0 : lin c (centralForm c) s = 0) : centralForm c = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := central_int c
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hne (funext fun i => by rw [← hw]; simp)
  refine h.sizes w 0 (.inl hw0) 0 ?_
  simp only [hw, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Rat.cast_zero]
  exact h0

/-- **Near a typical scale all cutoffs are calm.** -/
theorem calm_near {c : FiniteChartCode} {P : ℕ → ℝ} (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) {s : ChartScales} (hs : Generic c s) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, keyScales c (P j) k ∈ V → 0 < lin c (centralForm c) (keyScales c (P j) k) → Calm c (P j) k := by
  have hc := lin_continuous c (centralForm c)
  rcases lt_trichotomy (lin c (centralForm c) s) 0 with h | h | h
  · exact ⟨{s | lin c (centralForm c) s < 0}, isOpen_lt hc continuous_const, h, .of_forall fun j k h1 h2 => absurd h1 (not_lt.2 h2.le)⟩
  · refine ⟨univ, isOpen_univ, mem_univ _, .of_forall fun j k _ h2 => ?_⟩
    rw [central_generic hs h, lin_zero] at h2
    exact absurd h2 (lt_irrefl _)
  have hL : ∀ i < c.key.schema.sweeps, ∀ a (t : ℝ≥0) (u : ℝ), 0 < u → (t : ℝ) = s.2.1 i → |leap (s.2.2 i) a t| < u := fun i hi a t u hu ht => by
    rw [(hs.leaps i hi a t).1 ht, abs_zero]; exact hu
  have h1 : ∀ q ∈ (Iio c.key.schema.sweeps ×ˢ {ε ∈ jumpCutoffs c | 0 < ε} : Set (ℕ × ℚ)), ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop,
      ∀ k, keyScales c (P j) k ∈ V → Clear (keyWord c k q.1) (q.2 * P j) (4 * P j ^ (3/4 : ℝ)) := by
    rintro ⟨i, ε⟩ ⟨hi, hε, h0⟩
    have h0 : (0 : ℝ) < ε := by exact_mod_cast h0
    obtain ⟨V, g1, g2, g3⟩ := clear_near hP1 hP (f := fun _ => (ε : ℝ)) continuous_const (s := s) h0 hi
      (fun a t ht => ((hs.leaps i hi a t).2 ht).1 ε hε (by exact_mod_cast h0)) fun a t ht => hL i hi a t _ h0 ht
    exact ⟨V, g1, g2, g3.mono fun j hj k hk => by simpa only [mul_comm] using hj k hk⟩
  have h2 : ∀ q ∈ (Iio c.key.schema.sweeps ×ˢ cutoffs c : Set (ℕ × ℚ)), ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop,
      ∀ k, keyScales c (P j) k ∈ V → Clear (keyWord c k q.1) (q.2 * (P j * lin c (centralForm c) (keyScales c (P j) k))) (4 * P j ^ (3/4 : ℝ)) := by
    rintro ⟨i, κ⟩ ⟨hi, hκ⟩
    have h0 : (0 : ℝ) < κ * lin c (centralForm c) s := mul_pos (by exact_mod_cast hκ.1) h
    obtain ⟨V, g1, g2, g3⟩ := clear_near hP1 hP (f := fun s => (κ : ℝ) * lin c (centralForm c) s) (continuous_const.mul hc) (s := s) h0 hi
      (fun a t ht => ((hs.leaps i hi a t).2 ht).2 κ hκ) fun a t ht => hL i hi a t _ h0 ht
    exact ⟨V, g1, g2, g3.mono fun j hj k hk => by simpa only [mul_left_comm] using hj k hk⟩
  have f1 : (Iio c.key.schema.sweeps ×ˢ {ε ∈ jumpCutoffs c | 0 < ε} : Set (ℕ × ℚ)).Finite :=
    (finite_Iio _).prod ((jumpCutoffs_finite c).subset fun _ h => h.1)
  have f2 : (Iio c.key.schema.sweeps ×ˢ cutoffs c : Set (ℕ × ℚ)).Finite := (finite_Iio _).prod (cutoffs_finite c)
  choose! V1 a1 a2 a3 using h1
  choose! V2 b1 b2 b3 using h2
  refine ⟨(⋂ q ∈ _, V1 q) ∩ ⋂ q ∈ _, V2 q, (f1.isOpen_biInter a1).inter (f2.isOpen_biInter b1), ⟨mem_iInter₂.2 a2, mem_iInter₂.2 b2⟩, ?_⟩
  filter_upwards [(eventually_all_finite f1).2 a3, (eventually_all_finite f2).2 b3] with j e1 e2 k hk _
  exact ⟨fun i hi ε hε h0 => e1 (i, ε) ⟨hi, hε, h0⟩ k (mem_iInter₂.1 hk.1 _ ⟨hi, hε, h0⟩),
    fun i hi κ hκ => e2 (i, κ) ⟨hi, hκ⟩ k (mem_iInter₂.1 hk.2 _ ⟨hi, hκ⟩)⟩

end CriticalFK.P1984
