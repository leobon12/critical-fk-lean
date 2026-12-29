import CriticalFK.P2091Show
import CriticalFK.P1984Leaps

/-! P2091: along keys whose scales tend to a typical s, the sizes lie on fixed sides of the cutoffs (`near_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2091
open I01 P1402 P1893 P1987 P1923 P1957
open P1751 (requests)
open P1752 (durOf sweepSet outerOf)

variable {c : FiniteChartCode} {Q θ : ℕ → ℝ} {K : ℕ → RawChartKey c} {s : ChartScales} {τ : ℝ}

/-- The coordinate q of the scales. -/
def sval (c : FiniteChartCode) (s : ChartScales) (q : S12.CoordinateKey) : ℝ :=
  if h : ∃ i : Fin c.firsts, c.key.schema.first[i] = q then s.1 h.choose else 0

theorem val_lim (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) (q : S12.CoordinateKey) :
    Tendsto (fun i => (val c (K i) q : ℝ) / Q i) atTop (𝓝 (sval c s q)) := by
  unfold sval val firstValue
  split_ifs with h
  · have c1 : Continuous fun s' : ChartScales => s'.1 h.choose := (continuous_apply h.choose.val).comp continuous_fst
    refine ((c1.tendsto s).comp hK).congr fun i => ?_
    simp [keyScales]
  · simp

/-- Limit of the outer number of the slice j. -/
def olim (c : FiniteChartCode) (s : ChartScales) (j : ℕ) : ℝ := max (sval c s (.outer (chunkRank (requests c) j))) 0

theorem outer_lim (hQ : ∀ i, 1 < Q i) (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) (j : ℕ) :
    Tendsto (fun i => (outerOf c (K i) j : ℝ) / Q i) atTop (𝓝 (olim c s j)) := by
  refine ((val_lim hK (.outer (chunkRank (requests c) j))).max tendsto_const_nhds).congr fun i => ?_
  have hp : 0 < Q i := by linarith [hQ i]
  have h1 : (outerOf c (K i) j : ℝ) = max (val c (K i) (.outer (chunkRank (requests c) j)) : ℝ) 0 := by
    have h2 : ((outerOf c (K i) j : ℕ) : ℤ) = max (val c (K i) (.outer (chunkRank (requests c) j))) 0 := Int.toNat_eq_max _
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h2
  rw [h1, ← max_div_div_right hp.le, zero_div]

theorem sum_lim (hQ : ∀ i, 1 < Q i) (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) (S : Finset ℕ) :
    Tendsto (fun i => ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) / Q i) atTop (𝓝 (∑ j ∈ S, olim c s j)) := by
  refine (tendsto_finsetSum S fun j _ => outer_lim hQ hK j).congr fun i => ?_
  push_cast
  rw [Finset.sum_div]

theorem pow_small (hQ : ∀ i, 1 < Q i) (hl : Tendsto Q atTop atTop) {b : ℝ} (hb : b < 1) : Tendsto (fun i => Q i ^ b / Q i) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 - b by linarith)).comp hl).congr fun i => ?_
  have hp : 0 < Q i := by linarith [hQ i]
  simp only [Function.comp_apply]
  rw [← Real.rpow_sub_one hp.ne']; congr 1; ring

/-- Two sequences with different limits keep their order. -/
theorem side_ev (hQ : ∀ i, 1 < Q i) {z : ℕ → ℝ} {l : ℝ} (hθ : Tendsto (fun i => θ i / Q i) atTop (𝓝 τ)) (hz : Tendsto (fun i => z i / Q i) atTop (𝓝 l))
    (h : l ≠ τ) : ∀ᶠ i in atTop, (θ i < z i ↔ τ < l) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hz.eventually_lt hθ h] with i hi
    rw [div_lt_div_iff_of_pos_right (by linarith [hQ i])] at hi
    exact iff_of_false hi.not_gt h.not_gt
  · filter_upwards [hθ.eventually_lt hz h] with i hi
    rw [div_lt_div_iff_of_pos_right (by linarith [hQ i])] at hi
    exact iff_of_true hi h

/-- What is asked of the limit τ of a cutoff. -/
structure Free (c : FiniteChartCode) (s : ChartScales) (τ : ℝ) : Prop where
  pos : 0 < τ
  leap : ∀ i < c.key.schema.sweeps, ∀ (a : Fin 2) (t : ℝ≥0), (t : ℝ) ≤ s.2.1 i → |P1923.leap (s.2.2 i) a t| ≠ τ
  last : ∀ i < c.key.schema.sweeps, ∀ (a : Fin 2) (t : ℝ≥0), (t : ℝ) = s.2.1 i → P1923.leap (s.2.2 i) a t = 0
  bridge : ∀ j a ε, (requests c)[j]? = some (.bridge a ε) → sval c s (.bridge j) ≠ τ
  ring : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, ∃ r, (requests c)[i]? = some r ∧ P865.isRing r = true) → ∑ j ∈ S, olim c s j ≠ τ

theorem moves_ev (hQ : ∀ i, 1 < Q i) (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) (F : Free c s τ)
    (hθ : Tendsto (fun i => θ i / Q i) atTop (𝓝 τ)) {j : ℕ} (hj : j < c.key.schema.sweeps) (f : Bool) :
    ∀ᶠ i in atTop, bigMoves (keyWord c (K i) j) f (θ i) = num (s.2.2 j) (s.2.1 j) τ f := by
  obtain ⟨η, hη, hev⟩ := num_near (s.2.2 j) F.pos (F.leap j hj) fun a t ht => by rw [F.last j hj a t ht, abs_zero]; exact F.pos
  have c1 : Continuous fun s' : ChartScales => s'.2.2 j := (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have c2 : Continuous fun s' : ChartScales => s'.2.1 j := (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  filter_upwards [hK.eventually ((c1.tendsto s).eventually hev), hK.eventually ((c2.tendsto s).eventually (Metric.ball_mem_nhds _ hη)),
    hθ.eventually (Metric.ball_mem_nhds _ hη), hθ.eventually (lt_mem_nhds F.pos)] with i e1 e2 e3 e4
  have hdur : (keyScales c (Q i) (K i)).2.1 j = ((keyWord c (K i) j).length : ℝ) / F05.peelingTime (Q i) := ite_eq_left hj
  rw [num_word (hQ i) _ f ((div_pos_iff_of_pos_right (by linarith [hQ i])).1 e4), ← hdur]
  exact e1 _ _ f e2 e3

/-- **All sizes keep their sides.** -/
theorem near_ev (hQ : ∀ i, 1 < Q i) (hl : Tendsto Q atTop atTop) (hK : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)) (F : Free c s τ)
    (hθ : Tendsto (fun i => θ i / Q i) atTop (𝓝 τ)) :
    ∀ᶠ i in atTop, Near c (K i) (Q i) (θ i) (fun j f => num (s.2.2 j) (s.2.1 j) τ f) (fun j => τ < sval c s (.bridge j)) fun S => τ < ∑ j ∈ S, olim c s j := by
  have hinv : ∀ u : ℝ, Tendsto (fun i => u / Q i) atTop (𝓝 0) := fun u => tendsto_const_nhds.div_atTop hl
  have hp := pow_small hQ hl (show (3/4:ℝ) < 1 by norm_num)
  have hθ1 : Tendsto (fun i => (θ i + 2) / Q i) atTop (𝓝 τ) := by
    simpa only [add_div, add_zero] using hθ.add (hinv 2)
  have hθ2 : Tendsto (fun i => (θ i - Q i ^ (3/4 : ℝ) - 2) / Q i) atTop (𝓝 τ) := by
    simpa only [sub_div, sub_zero] using (hθ.sub hp).sub (hinv 2)
  have w1 : ∀ᶠ i in atTop, ∀ j < c.key.schema.sweeps, ∀ f, bigMoves (keyWord c (K i) j) f (θ i + 2) = num (s.2.2 j) (s.2.1 j) τ f ∧
      bigMoves (keyWord c (K i) j) f (θ i - Q i ^ (3/4 : ℝ) - 2) = num (s.2.2 j) (s.2.1 j) τ f :=
    (eventually_all_finite (finite_Iio c.key.schema.sweeps)).2 fun j hj => eventually_all.2 fun f =>
      (moves_ev hQ hK F hθ1 hj f).and (moves_ev hQ hK F hθ2 hj f)
  have w2 : ∀ᶠ i in atTop, ∀ j < (requests c).length, ∀ a ε, (requests c)[j]? = some (.bridge a ε) →
      (θ i < (val c (K i) (.bridge j) : ℝ) ↔ τ < sval c s (.bridge j)) := by
    refine (eventually_all_finite (finite_Iio (requests c).length)).2 fun j hj => ?_
    by_cases h : ∃ a ε, (requests c)[j]? = some (.bridge a ε)
    · obtain ⟨a, ε, h⟩ := h
      exact (side_ev hQ hθ (val_lim hK _) (F.bridge j a ε h)).mono fun i hi _ _ _ => hi
    · exact .of_forall fun i a ε h' => (h ⟨a, ε, h'⟩).elim
  have w3 : ∀ᶠ i in atTop, ∀ S ∈ (Finset.range (requests c).length).powerset, S.Nonempty →
      (∀ i ∈ S, ∃ r, (requests c)[i]? = some r ∧ P865.isRing r = true) → ∀ z : ℝ, |z - (∑ j ∈ S, outerOf c (K i) j : ℕ)| ≤ Q i ^ (3/4 : ℝ) →
      (θ i < max ((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) z ↔ τ < ∑ j ∈ S, olim c s j) := by
    refine (eventually_all_finset _).2 fun S _ => ?_
    by_cases h : S.Nonempty ∧ ∀ i ∈ S, ∃ r, (requests c)[i]? = some r ∧ P865.isRing r = true
    · have h1 := F.ring S h.1 h.2
      have h2 := sum_lim hQ hK S
      have h3 : Tendsto (fun i => (((∑ j ∈ S, outerOf c (K i) j : ℕ) : ℝ) + Q i ^ (3/4 : ℝ)) / Q i) atTop (𝓝 (∑ j ∈ S, olim c s j)) := by
        simpa only [add_div, add_zero] using h2.add hp
      filter_upwards [side_ev hQ hθ h2 h1, side_ev hQ hθ h3 h1] with i e1 e2 _ _ z hz
      have := (abs_le.1 hz).2
      constructor
      · intro h4
        rcases lt_max_iff.1 h4 with h4 | h4
        · exact e1.1 h4
        · exact e2.1 (by linarith)
      · exact fun h4 => lt_max_of_lt_left (e1.2 h4)
    · exact .of_forall fun i h1 h2 => (h ⟨h1, h2⟩).elim
  filter_upwards [w1, w2, w3, hθ.eventually (lt_mem_nhds F.pos)] with i e1 e2 e3 e4
  refine ⟨((div_pos_iff_of_pos_right (by linarith [hQ i])).1 e4).le, e1, fun j a ε h => e2 j (List.getElem?_eq_some_iff.1 h).1 a ε h, fun S h1 h2 => ?_⟩
  refine e3 S (Finset.mem_powerset.2 fun i hi => ?_) h1 h2
  obtain ⟨r, hr, -⟩ := h2 i hi
  exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1

/-! ## The cutoffs of a code are free -/

/-- A sum of coordinates as an integer form. -/
def form (c : FiniteChartCode) (q : S12.CoordinateKey) : Fin c.firsts → ℤ := fun i =>
  if h : ∃ i : Fin c.firsts, c.key.schema.first[i] = q then (if i = h.choose then 1 else 0) else 0

theorem form_sum (q : S12.CoordinateKey) : ∑ i, (form c q i : ℝ) * s.1 i = sval c s q := by
  unfold form sval
  split_ifs with h
  · simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp

/-- The form of q reads only the place of q. -/
theorem form_at {q q' : S12.CoordinateKey} {i : Fin c.firsts} (hi : c.key.schema.first[i] = q') (h : q ≠ q') : form c q i = 0 := by
  unfold form
  split_ifs with h1 h2
  · exact (h (by rw [← hi, h2]; exact h1.choose_spec.symm)).elim
  · rfl
  · rfl

theorem form_one {q : S12.CoordinateKey} (h : q ∈ c.key.schema.first) : ∃ i : Fin c.firsts, c.key.schema.first[i] = q ∧ form c q i = 1 := by
  obtain ⟨n, hn, h⟩ := List.getElem_of_mem h
  have h1 : ∃ i : Fin c.firsts, c.key.schema.first[i] = q := ⟨⟨n, hn⟩, h⟩
  exact ⟨h1.choose, h1.choose_spec, by unfold form; rw [dite_eq_left h1, ite_eq_left rfl]⟩

theorem form_nonneg (q : S12.CoordinateKey) (i : Fin c.firsts) : 0 ≤ form c q i := by
  unfold form; split_ifs <;> simp

/-- A form which is not 0 has no rational value. -/
theorem free_form (hs : Generic c s) {v : Fin c.firsts → ℤ} (hv : v ≠ 0) (q : ℚ) : ∑ i, (v i : ℝ) * s.1 i ≠ q := fun h =>
  hs.sizes v 0 (.inl hv) q (by simpa using h)

end CriticalFK.P2091
