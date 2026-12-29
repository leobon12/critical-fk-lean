import CriticalFK.P1956Step

/-! P1956: words with a prescribed end point which have a step in a narrow window of sizes, or a macroscopic step near their end;
summed over all durations beyond δ·T_P. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P1956
open P33

/-- A step whose size is about x, or a step not much smaller than x among the last ε·T_P steps. -/
def Hit (P ε x : ℝ) (w : List S08.RawMove) : Prop := ∃ (l : ℕ) (z : S08.RawMove), w[l]? = some z ∧ x - ε < |(z.2 : ℝ)| / P ∧
  (|(z.2 : ℝ)| / P < x + ε ∨ (w.length : ℝ) - ε * F05.peelingTime P < l + 1)

/-- Mass of the words of length n with end point z and the property Q. -/
def event (n : ℕ) (Q : List S08.RawMove → Prop) (z : ℤ × ℤ) : ℝ≥0∞ :=
  words n {v | S12.integerEndpoint v = z ∧ Q (List.ofFn v)}

/-- The same over all durations at least δ·T_P. -/
def layer (P δ : ℝ) (Q : List S08.RawMove → Prop) (z : ℤ × ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, if δ * F05.peelingTime P ≤ n then S13.positiveCountMass (F05.peelingTime P) n * event n Q z else 0

theorem event_list (n : ℕ) (Q : List S08.RawMove → Prop) (z : ℤ × ℤ) :
    (∑' w : List S08.RawMove, if w.length = n ∧ I01.wordEndpoint w = z ∧ Q w then P1297.rawWordWeight w else 0) = event n Q z := by
  have hsupp : Function.support (fun w : List S08.RawMove =>
      if w.length = n ∧ I01.wordEndpoint w = z ∧ Q w then P1297.rawWordWeight w else 0) ⊆
      range (List.ofFn : (Fin n → S08.RawMove) → List S08.RawMove) := by
    intro w hw
    have hl : w.length = n := by
      by_contra hn
      exact hw (by simp [hn])
    subst n
    exact ⟨w.get, List.ofFn_get w⟩
  rw [← List.ofFn_injective.tsum_eq hsupp]
  simp only [List.length_ofFn, true_and, P1297.wordEndpoint_ofFn]
  simp_rw [← P1297.rawWord_singleton P1298.raw_law]
  simpa [Set.indicator_apply, event] using
    Measure.tsum_indicator_apply_singleton (words n) {w | S12.integerEndpoint w = z ∧ Q (List.ofFn w)} MeasurableSet.of_discrete

/-- The layer as a sum over lists. -/
theorem layer_list (P δ : ℝ) (Q : List S08.RawMove → Prop) (z : ℤ × ℤ) :
    (∑' w : List S08.RawMove, if I01.wordEndpoint w = z ∧ δ * F05.peelingTime P ≤ w.length ∧ Q w then
      S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w else 0) = layer P δ Q z := by
  have h1 : ∀ w : List S08.RawMove, (if I01.wordEndpoint w = z ∧ δ * F05.peelingTime P ≤ w.length ∧ Q w then
      S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w else 0) =
      ∑' n : ℕ, (if δ * F05.peelingTime P ≤ n then S13.positiveCountMass (F05.peelingTime P) n else 0) *
        if w.length = n ∧ I01.wordEndpoint w = z ∧ Q w then P1297.rawWordWeight w else 0 := by
    intro w
    rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
    by_cases a1 : I01.wordEndpoint w = z <;> by_cases a2 : δ * F05.peelingTime P ≤ w.length <;> by_cases a3 : Q w <;> simp [a1, a2, a3]
  rw [tsum_congr h1, ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_mul_left, event_list, ite_zero_mul]

theorem layer_mono {P δ : ℝ} {Q Q' : List S08.RawMove → Prop} (h : ∀ w, Q w → Q' w) (z : ℤ × ℤ) : layer P δ Q z ≤ layer P δ Q' z := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs
  · refine mul_le_mul_right ?_ _
    exact measure_mono (μ := words n) (fun v hv => And.intro hv.1 (h _ hv.2) :
      {v | S12.integerEndpoint v = z ∧ Q (List.ofFn v)} ⊆ {v | S12.integerEndpoint v = z ∧ Q' (List.ofFn v)})
  · exact le_rfl

/-- Counts weighted with their duration. -/
lemma count_moment {T : ℝ} (hT : 1 ≤ T) :
    ∑' n : ℕ, S13.positiveCountMass T n * ENNReal.ofReal ((n : ℝ) / T + 2) ≤ ENNReal.ofReal (4 * Real.exp 4 * T) := by
  have h0 : 0 < T := by linarith
  have h : ENNReal.ofReal (4 * Real.exp 4 * T) = ENNReal.ofReal (2 * Real.exp 4) * ENNReal.ofReal (2 * T) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [h]
  refine le_trans ?_ (mul_le_mul_right (P1431.exp_sum T hT) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold S13.positiveCountMass
  split_ifs
  · rw [zero_mul]; exact zero_le
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := (n : ℝ) / T
  have h1 : u + 2 ≤ 2 * Real.exp u := by linarith [Real.add_one_le_exp u, show 0 ≤ u by positivity]
  have h2 : -(u - 1) ^ 2 / 2 + u ≤ 4 + -u := by nlinarith [sq_nonneg (u - 3)]
  calc _ ≤ Real.exp (-(u - 1) ^ 2 / 2) * (2 * Real.exp u) := by gcongr
    _ = 2 * Real.exp (-(u - 1) ^ 2 / 2 + u) := by rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (4 + -u) := by linarith [Real.exp_le_exp.2 h2]
    _ = _ := by rw [Real.exp_add]; ring

/-- All words. -/
theorem layer_all {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ z,
    layer P δ (fun _ => True) z ≤ ENNReal.ofReal (C * (F05.peelingTime P / P ^ 2)) := by
  obtain ⟨C, hC, H⟩ := P1427.endpointLaw_le hδ
  refine ⟨2 * Real.exp 2 * C, by positivity, fun P hP z => ?_⟩
  have hT := P1431.one_lt_peeling hP
  have hP0 : 0 < P := by linarith
  calc layer P δ (fun _ => True) z ≤ ∑' n : ℕ, S13.positiveCountMass (F05.peelingTime P) n * ENNReal.ofReal (C / P ^ 2) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        split_ifs with h
        · refine mul_le_mul_right (le_trans (le_of_eq ?_) (H P hP n h z)) _
          rw [S12.endpointLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), event]
          congr 1; ext v; simp
        · exact zero_le
    _ ≤ ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) * ENNReal.ofReal (C / P ^ 2) := by
        rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left (P1431.count_upper _ hT.le) _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- One duration: n steps in the window, or one of the last ε·T_P steps macroscopic. -/
lemma hit_event {P ε x B p q : ℝ} (n : ℕ) (z : ℤ × ℤ) (hB : 0 ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q) (hεT : 0 ≤ ε * F05.peelingTime P)
    (h1 : steps {m | x - ε < |(m.2 : ℝ)| / P ∧ |(m.2 : ℝ)| / P < x + ε} ≤ ENNReal.ofReal p)
    (h2 : steps {m | x - ε < |(m.2 : ℝ)| / P} ≤ ENNReal.ofReal q)
    (h3 : ∀ y, S12.endpointLaw n {y} ≤ ENNReal.ofReal B) :
    event (n + 1) (Hit P ε x) z ≤ ENNReal.ofReal (((n + 1) * p + (ε * F05.peelingTime P + 1) * q) * B) := by
  set W : Set S08.RawMove := {m | x - ε < |(m.2 : ℝ)| / P ∧ |(m.2 : ℝ)| / P < x + ε}
  set V : Set S08.RawMove := {m | x - ε < |(m.2 : ℝ)| / P}
  let L : Finset (Fin (n + 1)) := Finset.univ.filter fun i => ((n + 1 : ℕ) : ℝ) - ε * F05.peelingTime P < (i : ℕ) + 1
  have hL : (L.card : ℝ) ≤ ε * F05.peelingTime P + 1 := by
    set r := ε * F05.peelingTime P
    have hs : L.map Fin.valEmbedding ⊆ Finset.Ico (n - ⌊r⌋₊) (n + 1) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
      have h4 := (Finset.mem_filter.1 hi).2
      push_cast at h4
      have h5 : ((n - i : ℕ) : ℝ) ≤ r := by
        rw [Nat.cast_sub (by omega)]; linarith
      have h6 := Nat.le_floor h5
      exact Finset.mem_Ico.2 ⟨by change _ ≤ (i : ℕ); omega, i.isLt⟩
    have h4 := Finset.card_le_card hs
    rw [Finset.card_map, Nat.card_Ico] at h4
    have h5 : L.card ≤ ⌊r⌋₊ + 1 := by omega
    have h6 := Nat.floor_le hεT
    have : (L.card : ℝ) ≤ ⌊r⌋₊ + 1 := by exact_mod_cast h5
    linarith
  have hsub : {v : Fin (n + 1) → S08.RawMove | S12.integerEndpoint v = z ∧ Hit P ε x (List.ofFn v)} ⊆
      (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), {v | S12.integerEndpoint v = z ∧ v i ∈ W}) ∪
        ⋃ i ∈ L, {v | S12.integerEndpoint v = z ∧ v i ∈ V} := by
    rintro v ⟨a1, l, m, a2, a3, a4⟩
    obtain ⟨hl, a5⟩ := List.getElem?_eq_some_iff.1 a2
    rw [List.length_ofFn] at hl a4
    rw [List.getElem_ofFn] at a5
    rcases a4 with a4 | a4
    · exact Or.inl (mem_iUnion₂.2 ⟨⟨l, hl⟩, Finset.mem_univ _, a1, by rw [a5]; exact ⟨a3, a4⟩⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨⟨l, hl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a4⟩, a1, by rw [a5]; exact a3⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => (one_step n i W z h3).trans (mul_le_mul_left h1 _)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); push_cast; ring
  · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => (one_step n i V z h3).trans (mul_le_mul_left h2 _)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- **The window costs a factor ε**, uniformly in the end point and in the size x. -/
theorem layer_hit {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ x : ℝ, a ≤ x - ε →
    ∀ z, layer P δ (Hit P ε x) z ≤ ENNReal.ofReal (C * ε * (F05.peelingTime P / P ^ 2)) := by
  obtain ⟨B, hB, H1⟩ := P1427.endpointLaw_le (half_pos hδ)
  obtain ⟨C₁, P₁, hC₁, H2⟩ := step_tail ha
  obtain ⟨C₂, hC₂, H3⟩ := step_window ha
  refine ⟨4 * Real.exp 4 * ((C₁ + C₂) * B), by positivity, fun ε hε => ?_⟩
  obtain ⟨P₂, H3⟩ := H3 ε hε
  have hT := P33.tendsto_peelingTime
  obtain ⟨P₃, H4⟩ := eventually_atTop.1 ((hT.eventually_ge_atTop (2 / δ)).and (hT.eventually_ge_atTop (1 / ε)))
  refine ⟨max (max P₁ P₂) P₃, fun P hP h1 x hx z => ?_⟩
  obtain ⟨g1, g2⟩ := H4 P ((le_max_right _ _).trans hP)
  have hT1 := P1431.one_lt_peeling h1
  set T := F05.peelingTime P with hTd
  have hT0 : 0 < T := by linarith
  have hP0 : 0 < P := by linarith
  rw [div_le_iff₀ hδ] at g1
  rw [div_le_iff₀ hε] at g2
  have s1 := H3 P ((le_max_right _ _).trans ((le_max_left _ _).trans hP)) h1 x hx
  have s2 : steps {m | x - ε < |(m.2 : ℝ)| / P} ≤ ENNReal.ofReal (C₁ / T) :=
    (measure_mono fun m (hm : x - ε < _) => hx.trans_lt hm).trans (H2 P ((le_max_left _ _).trans ((le_max_left _ _).trans hP)) h1)
  calc layer P δ (Hit P ε x) z ≤ ∑' n : ℕ, S13.positiveCountMass T n * ENNReal.ofReal ((n : ℝ) / T + 2) *
          ENNReal.ofReal ((C₁ + C₂) * ε * (B / P ^ 2)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        split_ifs with h
        · rw [mul_assoc]
          refine mul_le_mul_right ?_ _
          rcases n with _ | n
          · exfalso
            rw [Nat.cast_zero] at h
            have : 0 < δ * T := by positivity
            linarith
          have h5 : δ / 2 * T ≤ n := by push_cast at h; nlinarith
          refine (hit_event n z (B := B / P ^ 2) (p := C₂ * ε / T) (q := C₁ / T) (by positivity) (by positivity) (by positivity) (by positivity)
            s1 s2 (H1 P h1 n h5)).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have h6 : (ε * T + 1) * (C₁ / T) ≤ 2 * C₁ * ε := by
            rw [← mul_div_assoc, div_le_iff₀ hT0]; nlinarith
          have h7 : ((n:ℝ) + 1) * (C₂ * ε / T) = C₂ * ε * ((n + 1) / T) := by ring
          have h8 : 0 ≤ C₁ * ε * (((n:ℝ) + 1) / T) := by positivity
          have h9 : 0 ≤ C₂ * ε := by positivity
          push_cast
          rw [h7]; linarith
        · exact zero_le
    _ ≤ ENNReal.ofReal (4 * Real.exp 4 * T) * ENNReal.ofReal ((C₁ + C₂) * ε * (B / P ^ 2)) := by
        rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left (count_moment hT1.le) _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end CriticalFK.P1956
