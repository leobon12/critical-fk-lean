import CriticalFK.P1925Defs
import CriticalFK.P1957
import CriticalFK.P1960
import CriticalFK.P1986Defs

/-! P2014. Near a typical scale the number of large steps in each sweep and each designated jump is the same for all charts, for a threshold
which is a continuous function of the scales. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2014
open I01 P1402 P1893 P1957
open P1923 (lin lin_continuous keyForm outerForm centralForm bigMoves isUp leap lin_zero)
open P1960 (Big outerSize sizeForm)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {s : ChartScales}

/-- Steps of the caller a beyond the size θ, upwards or downwards. -/
def large (x : PalmSample) (a : S12.Address) (θ : ℝ) (up : Bool) : List ℕ :=
  (List.range (mosaicTrace x a).length).filter fun i => decide (∃ e, (mosaicTrace x a)[i]? = some e ∧ Big θ up e.step)

theorem indices_large (a : S12.Address) (κ : ℚ) (up : Bool) (R : ℝ) : mosaicJumpIndices x a R κ up = large x a (κ * R) up :=
  P1960.indices_eq a κ up R

/-- Entries of a list in the steps of request number i. -/
def seg (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : ℕ) (r : MosaicRequest) (L : List ℕ) : ℕ :=
  (L.filter fun l => decide ((P1752.pieceOf c x P m i r).first ≤ l ∧ l < (P1752.pieceOf c x P m i r).last)).length

theorem seg_large (i : ℕ) (r : MosaicRequest) (θ : ℝ) (up : Bool) : seg c P m x i r (large x r.address θ up) =
    (((mosaicTrace x r.address).drop (P1752.pieceOf c x P m i r).first).take
      ((P1752.pieceOf c x P m i r).last - (P1752.pieceOf c x P m i r).first)).countP fun e => decide (Big θ up e.step) := by
  unfold seg large
  convert P1960.range_count (fun e : PeelEvent (ST1.representative x.2.1.1.1) => Big θ up e.step) _ _ (fun _ => Iff.rfl) _ _

/-- A designated jump counts for 0 or 1. -/
theorem seg_jump (H : H22.Whole c P m x) {i r} (hi : (P1752.reqs c)[i]? = some r) (hr : r.isJump = true) {e}
    (he : (P1752.pieceOf c x P m i r).events = [e]) (θ : ℝ) (up : Bool) :
    seg c P m x i r (large x r.address θ up) = if Big θ up e.step then 1 else 0 := by
  obtain ⟨e', he', h1, h2, -⟩ := P1960.jump_get H.1 hi hr
  obtain rfl : e = e' := by rw [he] at he'; simpa using he'
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
  rw [seg_large, h1, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons h3, h4]
  simp [List.countP_cons]

/-- Large steps of a sweep between two numbers of its word. -/
theorem seg_sweep (H : H22.Whole c P m x) {i a t u} (hi : (P1752.reqs c)[i]? = some (.sweep a t u)) {θ : ℝ} (h0 : 0 ≤ θ) (up : Bool) :
    bigMoves (keyWord c (rawChartKey c x P m) (sweepRank (P1752.reqs c) i)) up (θ + 2) ≤ seg c P m x i (.sweep a t u) (large x a θ up) ∧
      seg c P m x i (.sweep a t u) (large x a θ up) ≤ bigMoves (keyWord c (rawChartKey c x P m) (sweepRank (P1752.reqs c) i)) up
        (θ - P ^ (3/4 : ℝ) - 2) := by
  have hp : 0 ≤ P ^ (3/4 : ℝ) := Real.rpow_nonneg (by linarith [((P865.adm_of H.1.1).valid i _ hi).1]) _
  rw [P1960.word_eq hi, P1960.moves_eq, P1960.moves_eq, show seg c P m x i (.sweep a t u) (large x a θ up) = _ from seg_large i (.sweep a t u) θ up]
  change _ ≤ (P1752.pieceOf c x P m i (.sweep a t u)).events.countP _ ∧ (P1752.pieceOf c x P m i (.sweep a t u)).events.countP _ ≤ _
  constructor <;> refine List.countP_mono_left fun e he h => ?_
  · rcases hs : e.step with ⟨s, k⟩ | ⟨s, runs⟩ <;> cases up <;> simp [hs, Big, F14.Step.increment] at h ⊢ <;> first | linarith | skip
    exact .inl (by linarith)
  · rcases hs : e.step with ⟨s, k⟩ | ⟨s, runs⟩ <;> cases up <;> simp [hs, Big, F14.Step.increment] at h ⊢
    · linarith
    · have h2 := abs_le.1 (P1960.sides H hi he hs)
      push_cast at h2
      rcases h with h | h <;> linarith

/-! ## Forms with rational coefficients -/

/-- A form with rational coefficients. -/
def Ratl (F : Fin c.firsts → ℝ) : Prop := ∃ w : Fin c.firsts → ℚ, F = fun i => (w i : ℝ)

theorem Ratl.key (K : S12.CoordinateKey) : Ratl (keyForm c K) := ⟨fun i => if c.key.schema.first[i] = K then 1 else 0, funext fun i => by
  unfold keyForm; beta_reduce; by_cases h : c.key.schema.first[i] = K
  · rw [ite_eq_left h, ite_eq_left h]; simp
  · rw [ite_eq_right h, ite_eq_right h]; simp⟩
theorem Ratl.zero : Ratl (0 : Fin c.firsts → ℝ) := ⟨0, funext fun i => by simp⟩
theorem Ratl.add {F G : Fin c.firsts → ℝ} (h : Ratl F) (h' : Ratl G) : Ratl (F + G) := by
  obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨w + w', funext fun i => by simp⟩
theorem Ratl.sub {F G : Fin c.firsts → ℝ} (h : Ratl F) (h' : Ratl G) : Ratl (F - G) := by
  obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨w - w', funext fun i => by simp⟩
theorem Ratl.smul {F : Fin c.firsts → ℝ} (h : Ratl F) (κ : ℚ) : Ratl ((κ : ℝ) • F) := by
  obtain ⟨w, rfl⟩ := h; exact ⟨κ • w, funext fun i => by simp⟩
theorem Ratl.sum {ι : Type} (A : Finset ι) {F : ι → Fin c.firsts → ℝ} (h : ∀ i, Ratl (F i)) : Ratl (∑ i ∈ A, F i) := by
  induction A using Finset.induction_on with
  | empty => simpa using Ratl.zero
  | insert a A ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

theorem rat_central : Ratl (centralForm c) := Ratl.sum _ fun _ => Ratl.key _
theorem rat_size (j : ℕ) : Ratl (sizeForm c j) := by
  unfold sizeForm
  split
  · exact Ratl.key _
  · exact Ratl.key _
  · exact Ratl.sum _ fun _ => Ratl.key _
  · exact Ratl.zero

/-- **No rational relation between the first coordinates of a typical scale.** -/
theorem gen_ne (G : Generic c s) {F : Fin c.firsts → ℝ} (h : Ratl F) (h0 : F ≠ 0) (q : ℚ) : lin c F s ≠ q := by
  obtain ⟨w, rfl⟩ := h
  set N : ℕ := ∏ i, (w i).den with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (w i).den_nz
  have key : ∀ i, ∃ z : ℤ, (z : ℚ) = N * w i := fun i => by
    obtain ⟨k, hk⟩ : (w i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨k * (w i).num, ?_⟩
    rw [hk]; push_cast
    have : ((w i).den : ℚ) * w i = (w i).num := by rw [mul_comm]; exact Rat.mul_den_eq_num (w i)
    linear_combination (-(k : ℚ)) * this
  choose z hz using key
  have hz' : ∀ i, (z i : ℝ) = N * (w i : ℝ) := fun i => by exact_mod_cast hz i
  intro h
  refine G.sizes z 0 (.inl fun hz0 => h0 (funext fun i => ?_)) (N * q) ?_
  · have h1 := hz' i
    rw [hz0] at h1
    have h2 : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
    simpa [h2] using h1.symm
  · unfold lin at h
    simp only [hz', Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_assoc]
    rw [← Finset.mul_sum, h]; push_cast; rfl

/-! ## The numbers near s -/

/-- A threshold in units of P which no step of s meets. -/
structure Thr (c : FiniteChartCode) (s : ChartScales) (f : ChartScales → ℝ) : Prop where
  cont : Continuous f
  pos : 0 < f s
  leap : ∀ i < c.key.schema.sweeps, ∀ (a : Fin 2) (t : ℝ≥0), (t : ℝ) ≤ s.2.1 i → |leap (s.2.2 i) a t| ≠ f s
  size : ∀ j r, (P1752.reqs c)[j]? = some r → r.isJump = true → lin c (sizeForm c j) s ≠ f s

/-- All whole charts with keys near s have a property, from some index on. -/
def Whl (c : FiniteChartCode) (P : ℕ → ℝ) (s : ChartScales) (S : ℕ → MosaicMarks → PalmSample → Prop) : Prop :=
  ∀ᶠ q : ℕ × ChartScales in atTop ×ˢ 𝓝 s, ∀ m x, H22.Whole c (P q.1) m x → keyScales c (P q.1) (rawChartKey c x (P q.1) m) = q.2 → S q.1 m x

theorem pow_lt {P : ℕ → ℝ} (ht : Tendsto P atTop atTop) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j in atTop, P j ^ (3/4 : ℝ) + 2 < P j * δ := by
  filter_upwards [P1960.power_small ht (half_pos hδ), ht.eventually_gt_atTop (4 / δ)] with j h1 h2
  rw [div_lt_iff₀ hδ] at h2
  linarith

variable {P : ℕ → ℝ}

theorem count_sweep (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) (G : Generic c s) {f : ChartScales → ℝ} (T : Thr c s f) (up : Bool)
    {i a t u} (hi : (P1752.reqs c)[i]? = some (.sweep a t u)) :
    ∃ N : ℕ, Whl c P s fun j m x => seg c (P j) m x i (.sweep a t u) (large x a (P j * f (keyScales c (P j) (rawChartKey c x (P j) m))) up) = N := by
  set k := sweepRank (P1752.reqs c) i with hk
  have hlt : k < c.key.schema.sweeps := (List.getElem?_eq_some_iff.1 (P865.filter_get MosaicRequest.isSweep _ hi rfl)).1
  obtain ⟨η, hη, hev⟩ := num_near (s.2.2 k) T.pos (fun a t h => T.leap k hlt a t h) (fun a t h => by
    rw [(G.leaps k hlt a t).1 h, abs_zero]; exact T.pos)
  have c1 : Continuous fun s' : ChartScales => s'.2.2 k := (continuous_apply k).comp (continuous_snd.comp continuous_snd)
  have c2 : Continuous fun s' : ChartScales => s'.2.1 k := (continuous_apply k).comp (continuous_fst.comp continuous_snd)
  refine ⟨num (s.2.2 k) (s.2.1 k) (f s) up, ?_⟩
  have e1 := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s) |>.eventually ((c1.tendsto s).eventually hev)
  have e2 := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s) |>.eventually ((c2.tendsto s).eventually (Metric.ball_mem_nhds _ hη))
  have e3 := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s) |>.eventually
    ((T.cont.tendsto s).eventually (Metric.ball_mem_nhds _ (half_pos (lt_min hη T.pos))))
  have e4 := tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 s) |>.eventually (pow_lt ht (half_pos (lt_min hη T.pos)))
  filter_upwards [e1, e2, e3, e4] with ⟨j, s'⟩ h1 h2 h3 h4 m x H hs'
  dsimp only at h1 h2 h3 h4 H hs' ⊢
  subst hs'
  set K := rawChartKey c x (P j) m
  have hP0 : 0 < P j := by linarith [hP j]
  rw [Real.dist_eq] at h2 h3
  have h3' := abs_lt.1 h3
  have m1 := min_le_left η (f s); have m2 := min_le_right η (f s)
  have hword : ∀ θ : ℝ, 0 < θ → |θ / P j - f s| < η → bigMoves (keyWord c K k) up θ = num (s.2.2 k) (s.2.1 k) (f s) up := fun θ hθ hd => by
    rw [num_word (hP j) _ up hθ]
    have hdur : (keyScales c (P j) K).2.1 k = ((keyWord c K k).length : ℝ) / F05.peelingTime (P j) := ite_eq_left hlt
    rw [← hdur]
    exact h1 _ _ up h2 hd
  have hp : 0 ≤ P j ^ (3/4 : ℝ) := by positivity
  have hθ0 : 0 ≤ P j * f (keyScales c (P j) K) := by
    refine mul_nonneg hP0.le ?_; linarith
  obtain ⟨b1, b2⟩ := seg_sweep H hi hθ0 up
  rw [hword _ (by linarith) (by
    rw [add_div, mul_div_cancel_left₀ _ hP0.ne', abs_lt]
    have : 0 < 2 / P j := by positivity
    have h5 : 2 / P j < min η (f s) / 2 := by rw [div_lt_iff₀ hP0]; linarith
    constructor <;> linarith)] at b1
  rw [hword _ (by nlinarith) (by
    have h5 : (P j ^ (3/4 : ℝ) + 2) / P j < min η (f s) / 2 := by rw [div_lt_iff₀ hP0]; linarith
    have h6 : 0 ≤ (P j ^ (3/4 : ℝ) + 2) / P j := by positivity
    rw [sub_sub, sub_div, mul_div_cancel_left₀ _ hP0.ne', abs_lt]
    constructor <;> linarith)] at b2
  exact le_antisymm b2 b1

theorem count_jump (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) {f : ChartScales → ℝ} (T : Thr c s f) (up : Bool)
    {i r} (hi : (P1752.reqs c)[i]? = some r) (hr : r.isJump = true) :
    ∃ N : ℕ, Whl c P s fun j m x => seg c (P j) m x i r (large x r.address (P j * f (keyScales c (P j) (rawChartKey c x (P j) m))) up) = N := by
  refine ⟨if up = isUp r ∧ f s < lin c (sizeForm c i) s then 1 else 0, ?_⟩
  set g : ChartScales → ℝ := fun s' => lin c (sizeForm c i) s' - f s'
  have hg : Continuous g := (lin_continuous c _).sub T.cont
  have h0 : g s ≠ 0 := sub_ne_zero.2 (T.size i r hi hr)
  have hδ : 0 < |g s| / 2 := half_pos (abs_pos.2 h0)
  have e3 := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s) |>.eventually ((hg.tendsto s).eventually (Metric.ball_mem_nhds _ hδ))
  have e4 := tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 s) |>.eventually (pow_lt ht hδ)
  filter_upwards [e3, e4] with ⟨j, s'⟩ h3 h4 m x H hs'
  dsimp only at h3 h4 H hs' ⊢
  subst hs'
  have hP0 : 0 < P j := by linarith [hP j]
  obtain ⟨e, he, -, -, hk⟩ := P1960.jump_get H.1 hi hr
  rw [seg_jump H hi hr he]
  have hz := P1960.size_key H hi hr he
  set s' := keyScales c (P j) (rawChartKey c x (P j) m)
  have h5 : P j * g s' = outerSize e.step - P j * f s' := by simp only [g, hz]; field_simp
  rw [Real.dist_eq] at h3
  have h3 := abs_lt.1 h3
  -- the sign of g and its size
  have sg : (0 < g s' ↔ f s < lin c (sizeForm c i) s) ∧ P j ^ (3/4 : ℝ) < |P j * g s'| := by
    rw [abs_mul, abs_of_pos hP0]
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [abs_of_neg h] at h3 h4
      have h6 : g s' < g s / 2 := by linarith
      refine ⟨⟨fun h' => by linarith, fun h' => absurd (sub_pos.2 h') (not_lt.2 h.le)⟩, ?_⟩
      rw [abs_of_neg (by linarith)]
      nlinarith
    · rw [abs_of_pos h] at h3 h4
      have h6 : g s / 2 < g s' := by linarith
      refine ⟨⟨fun _ => sub_pos.1 h, fun h' => by linarith⟩, ?_⟩
      rw [abs_of_pos (by linarith)]
      nlinarith
  refine if_congr ?_ rfl rfl
  rw [← sg.1, ← mul_pos_iff_of_pos_left hP0, h5]
  have hb := sg.2
  rw [h5] at hb
  cases hu : isUp r with
  | false =>
    obtain ⟨s, k, hs⟩ : ∃ s k, e.step = .bridge s k := by simpa [hu] using hk
    simp only [hs, Big, outerSize, sub_pos]
  | true =>
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa [hu] using hk
    have h2 := abs_le.1 (P1960.sides H hi (by rw [he]; simp) hs)
    simp only [hs, Big, outerSize, sub_pos] at hb ⊢
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => h.trans_le (le_max_left _ _)⟩
    by_contra h3
    rw [abs_of_nonpos (by linarith)] at hb
    rcases lt_max_iff.1 h with h | h <;> linarith

/-- **The numbers of large steps are the same for all charts near s.** -/
theorem count_near (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) (G : Generic c s) {f : ChartScales → ℝ} (T : Thr c s f) (up : Bool) :
    ∃ N : ℕ → ℕ, Whl c P s fun j m x => ∀ i r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) →
      seg c (P j) m x i r (large x r.address (P j * f (keyScales c (P j) (rawChartKey c x (P j) m))) up) = N i := by
  have key : ∀ i : ℕ, ∃ N : ℕ, Whl c P s fun j m x => ∀ r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) →
      seg c (P j) m x i r (large x r.address (P j * f (keyScales c (P j) (rawChartKey c x (P j) m))) up) = N := fun i => by
    rcases hi : (P1752.reqs c)[i]? with _ | r
    · exact ⟨0, .of_forall fun q m x _ _ r h => by simp at h⟩
    · by_cases hj : r.isJump = true
      · obtain ⟨N, hN⟩ := count_jump hP ht T up hi hj
        exact ⟨N, hN.mono fun q h m x H e r' h' _ => by cases h'; exact h m x H e⟩
      · by_cases hs : r.isSweep = true
        · obtain ⟨a, t, u, rfl⟩ : ∃ a t u, r = .sweep a t u := by cases r <;> first | exact ⟨_, _, _, rfl⟩ | cases hs
          obtain ⟨N, hN⟩ := count_sweep hP ht G T up hi
          exact ⟨N, hN.mono fun q h m x H e r' h' _ => by cases h'; exact h m x H e⟩
        · exact ⟨0, .of_forall fun q m x _ _ r' h h' => by cases h; exact absurd h' (by simp [hj, hs])⟩
  choose N hN using key
  refine ⟨N, ?_⟩
  have := (Filter.eventually_all_finite (Set.finite_Iio (P1752.reqs c).length)).2 fun i _ => hN i
  exact this.mono fun q h m x H e i r hi hr => h i (List.getElem?_eq_some_iff.1 hi).1 m x H e r hi hr

end CriticalFK.P2014
