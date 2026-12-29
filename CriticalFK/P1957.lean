import CriticalFK.P1957Count

/-! P1957: `P1923.Gap3`, the numbers of large jumps in the sweeps are locally constant. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1957
open I01 P1402 P1923

/-- Number of a side. -/
def ix (s : F14.Side) : Fin 2 := if s = .left then 0 else 1

/-- Partial sums of one side of a word. -/
def part (P : ℝ) (w : List S08.RawMove) (a : Fin 2) (k : ℕ) : ℝ :=
  ((((w.take k).map fun z => if ix z.1 = a then z.2 else 0).sum : ℤ) : ℝ) / P

theorem word_apply {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (t : ℝ≥0) (a : Fin 2) :
    stepWordPath P w t a = part P w a ⌊t / P163.clockMesh P⌋₊ := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  have e0 : ∀ s : F14.Side, (ix s = 0) = (s = .left) := by intro s; cases s <;> simp [ix]
  have e1 : ∀ s : F14.Side, (ix s = 1) = (s = .right) := by intro s; cases s <;> simp [ix]
  unfold stepWordPath GMCTilings.stepPath
  rw [dite_eq_left h]
  fin_cases a
  · simp only [part, Fin.zero_eta, e0]; rfl
  · simp only [part, Fin.mk_one, e1]; rfl

theorem part_succ (P : ℝ) (w : List S08.RawMove) (a : Fin 2) {k : ℕ} (hk : k < w.length) :
    part P w a (k + 1) - part P w a k = if ix w[k].1 = a then (w[k].2 : ℝ) / P else 0 := by
  unfold part
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← sub_div]
  push_cast
  rw [add_sub_cancel_left]
  split_ifs with h <;> simp [h]

/-- A jump of the path of a word lies at the end of a step. -/
theorem word_leap {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (a : Fin 2) {t : ℝ≥0} (h : leap (stepWordPath P w) a t ≠ 0) :
    ∃ k : ℕ, t = ((k : ℝ≥0) + 1) * P163.clockMesh P := by
  have ht : 0 < t := pos_iff_ne_zero.2 fun h0 => h (h0 ▸ leap_zero _ a)
  have he : (fun r => stepWordPath P w r a) = fun s : ℝ≥0 => part P w a ⌊s / P163.clockMesh P⌋₊ := funext fun r => word_apply hP w r a
  unfold leap at h
  rw [he, word_apply hP] at h
  obtain ⟨i, h1, -⟩ := P163.floor_path_jump (P163.clockMesh_pos hP) ht (part P w a) (sub_ne_zero.1 h)
  exact ⟨i, h1⟩

theorem word_leap_at {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (a : Fin 2) (k : ℕ) :
    leap (stepWordPath P w) a (((k : ℝ≥0) + 1) * P163.clockMesh P) = part P w a (k + 1) - part P w a k := by
  have hm := P163.clockMesh_pos hP
  have he : (fun r => stepWordPath P w r a) = fun s : ℝ≥0 => part P w a ⌊s / P163.clockMesh P⌋₊ := funext fun r => word_apply hP w r a
  have ht : 0 < ((k : ℝ≥0) + 1) * P163.clockMesh P := by positivity
  unfold leap
  rw [he, word_apply hP]
  obtain ⟨i, h1, h2, h3⟩ := P163.floor_path_left hm ht (part P w a)
  have h4 : i = k := by
    have h5 := lt_of_mul_lt_mul_right h1 hm.le
    have h6 := le_of_mul_le_mul_right h2 hm
    have h5 : i < k + 1 := by exact_mod_cast h5
    have h6 : k + 1 ≤ i + 1 := by exact_mod_cast h6
    omega
  rw [h3, h4, mul_div_cancel_right₀ _ hm.ne', show ⌊(k : ℝ≥0) + 1⌋₊ = k + 1 by exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (k + 1)]

theorem filter_card {α : Type*} (w : List α) (p : α → Prop) :
    (w.filter fun z => decide (p z)).length = (Finset.univ.filter fun l : Fin w.length => p w[l]).card := by
  conv_lhs => rw [← List.map_get_finRange w]
  rw [List.filter_map, List.length_map, ← List.toFinset_finRange, (List.nodup_finRange _).card_eq_countP, List.countP_eq_length_filter]
  rfl

/-- **The jumps of the path of a word are its moves.** -/
theorem num_word {P : ℝ} (hP : 1 < P) (w : List S08.RawMove) (up : Bool) {θ : ℝ} (hθ : 0 < θ) :
    bigMoves w up θ = num (stepWordPath P w) ((w.length : ℝ) / F05.peelingTime P) (θ / P) up := by
  have hP0 : 0 < P := by linarith
  have hT := P163.clock_pos hP
  have hm := P163.clockMesh_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  have hb : bigMoves w up θ = (w.filter fun z => decide (θ < sgn up * (z.2 : ℝ))).length := by
    unfold bigMoves; cases up <;> simp [sgn]
  have hdiv : ∀ u : ℝ, θ / P < sgn up * (u / P) ↔ θ < sgn up * u := fun u => by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hP0]
  have hθP : 0 < θ / P := by positivity
  rw [hb, filter_card, num, ← ncard_coe_finset]
  rw [← ncard_image_of_injective _ (f := fun l : Fin w.length => ((ix w[l].1, (((l : ℕ) : ℝ≥0) + 1) * P163.clockMesh P) : Fin 2 × ℝ≥0))
    (fun l l' h => by
      have h1 := mul_right_cancel₀ hm.ne' (Prod.ext_iff.1 h).2
      have h2 : ((l : ℕ) : ℝ≥0) = (l' : ℕ) := add_right_cancel h1
      exact Fin.ext (by exact_mod_cast h2))]
  congr 1
  ext ⟨a, t⟩
  simp only [mem_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨l, h1, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · push_cast
      rw [hmT, mul_one_div, div_le_div_iff_of_pos_right hT]
      exact_mod_cast l.2
    · rw [word_leap_at hP, part_succ P w _ l.2, ite_eq_left (show ix w[(l : ℕ)].1 = ix w[l].1 from rfl)]
      exact (hdiv _).2 h1
  · rintro ⟨h1, h2⟩
    have hne : leap (stepWordPath P w) a t ≠ 0 := fun h => by rw [h, mul_zero] at h2; linarith
    obtain ⟨k, rfl⟩ := word_leap hP w a hne
    have hk : k < w.length := by
      push_cast at h1
      rw [hmT, mul_one_div, div_le_div_iff_of_pos_right hT] at h1
      exact_mod_cast h1
    rw [word_leap_at hP, part_succ P w _ hk] at h2
    split_ifs at h2 with h3
    · exact ⟨⟨k, hk⟩, (hdiv _).1 h2, h3, rfl⟩
    · rw [mul_zero] at h2; linarith

/-- **`P1923.Gap3`**: the numbers of large jumps in the sweeps are locally constant. -/
theorem Gap3_of : CriticalFK.P1923.Gap3 := by
  intro c _ _ P hP1 hP
  refine ⟨fun s i κ up => num (s.2.2 i) (s.2.1 i) (κ * lin c (centralForm c) s) up, fun s hs hb i hi κ hκ up => ?_⟩
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ.1
  have hθ₀ : 0 < κ * lin c (centralForm c) s := mul_pos hκ0 hb
  have hcalm := hs.2 hb i hi κ hκ
  obtain ⟨η, hη, hev⟩ := num_near (s.2.2 i) hθ₀ (fun a => (hcalm a).1) (fun a => (hcalm a).2)
  have c1 : Continuous fun s' : ChartScales => s'.2.2 i := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have c2 : Continuous fun s' : ChartScales => s'.2.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have c3 : Continuous fun s' : ChartScales => (κ : ℝ) * lin c (centralForm c) s' := continuous_const.mul (lin_continuous c _)
  have n1 := (c1.tendsto s).eventually hev
  have n2 := (c2.tendsto s).eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ η ∧ ρ ≤ κ * lin c (centralForm c) s :=
    ⟨min η (κ * lin c (centralForm c) s), lt_min hη hθ₀, min_le_left _ _, min_le_right _ _⟩
  have n3 := (c3.tendsto s).eventually (Metric.ball_mem_nhds _ (half_pos hρ))
  refine ⟨?_, fun C => ?_⟩
  · filter_upwards [n1, n2, n3] with s' e1 e2 e3
    exact e1 _ _ up e2 (lt_of_lt_of_le e3 (by linarith))
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 (n1.and (n2.and n3))
  refine ⟨V, hVo, hsV, ?_⟩
  have hlim : Tendsto (fun j => C * P j ^ (-(1/4) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp hP).const_mul C
  filter_upwards [hlim.eventually_lt_const (half_pos hρ)] with j hj k hk θ hθ
  obtain ⟨e1, e2, e3⟩ := hV _ hk
  have hp : 0 < P j := by linarith [hP1 j]
  have e3 : |κ * lin c (centralForm c) (keyScales c (P j) k) - κ * lin c (centralForm c) s| < ρ / 2 := e3
  have e4 : |θ / P j - κ * lin c (centralForm c) (keyScales c (P j) k)| < ρ / 2 := by
    have h1 : θ / P j - κ * lin c (centralForm c) (keyScales c (P j) k) =
        (θ - κ * (P j * lin c (centralForm c) (keyScales c (P j) k))) / P j := by field_simp
    have h2 : P j ^ (3/4 : ℝ) / P j = P j ^ (-(1/4) : ℝ) := by
      rw [← Real.rpow_sub_one hp.ne']; norm_num
    rw [h1, abs_div, abs_of_pos hp]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hθ hp.le) ?_
    rwa [mul_div_assoc, h2]
  have e5 : |θ / P j - κ * lin c (centralForm c) s| < ρ := by
    have := abs_sub_le (θ / P j) (κ * lin c (centralForm c) (keyScales c (P j) k)) (κ * lin c (centralForm c) s)
    linarith
  have hpos : 0 < θ := by
    have h1 : 0 < θ / P j := by linarith [(abs_lt.1 e5).1]
    exact (div_pos_iff_of_pos_right hp).1 h1
  have hdur : (keyScales c (P j) k).2.1 i = ((keyWord c k i).length : ℝ) / F05.peelingTime (P j) := ite_eq_left hi
  rw [num_word (hP1 j) _ up hpos, ← hdur]
  exact e1 _ _ up e2 (e5.trans_le hρ1)

end CriticalFK.P1957
#print axioms CriticalFK.P1957.Gap3_of
