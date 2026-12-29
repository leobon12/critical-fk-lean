import CriticalFK.X6Lemmas

/-! Route: a sandwich `W (v + g) ⊆ Q r ⊆ W v` moves down one step at a time; a difference of labels makes the gap `g` smaller, gap `0` is a common member, and
if the labels agree for `L + 1` steps, then `w` has period `g` there. The last event has probability at most `2 ^ (-L)` at a fixed place. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P803
open X6

/-- One step down in both chains. -/
lemma step {W Q : ℕ → Set ℂ} {w q : ℕ → ℤ} (hW : ∀ j, W (j + 1) ⊂ W j)
    (hw : ∀ j, w (j + 1) = w j + 1 ∨ w (j + 1) = w j - 1)
    (hWQ : ∀ j k, W j ⊆ Q k → w j ≠ q k → W j ⊆ Q (k + 1)) {j k : ℕ} (h : W j ⊆ Q k) : W (j + 1) ⊆ Q (k + 1) := by
  by_cases e : w j = q k
  · exact hWQ _ _ ((hW j).subset.trans h) (by rcases hw j with h | h <;> omega)
  · exact (hW j).subset.trans (hWQ _ _ h e)

lemma steps {W Q : ℕ → Set ℂ} {w q : ℕ → ℤ} (hW : ∀ j, W (j + 1) ⊂ W j)
    (hw : ∀ j, w (j + 1) = w j + 1 ∨ w (j + 1) = w j - 1)
    (hWQ : ∀ j k, W j ⊆ Q k → w j ≠ q k → W j ⊆ Q (k + 1)) {j k : ℕ} (h : W j ⊆ Q k) (i : ℕ) : W (j + i) ⊆ Q (k + i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact step hW hw hWQ ih

/-- The deterministic part: without a periodic stretch a sandwich of gap `g` leads to a common member. -/
lemma common {W Q : ℕ → Set ℂ} {w q : ℕ → ℤ} (hW : ∀ j, W (j + 1) ⊂ W j) (hQ : ∀ j, Q (j + 1) ⊂ Q j)
    (hw : ∀ j, w (j + 1) = w j + 1 ∨ w (j + 1) = w j - 1) (hq : ∀ j, q (j + 1) = q j + 1 ∨ q (j + 1) = q j - 1)
    (hWQ : ∀ j k, W j ⊆ Q k → w j ≠ q k → W j ⊆ Q (k + 1)) (hQW : ∀ j k, Q k ⊆ W j → q k ≠ w j → Q k ⊆ W (j + 1))
    (L B G : ℕ) (hN : ∀ v < B, ∀ p < G, ¬ ∀ i < L + 1, w (v + (p + 1) + i) = w (v + i)) :
    ∀ g ≤ G, ∀ v r, v + g * (L + 1) < B → W (v + g) ⊆ Q r → Q r ⊆ W v →
      ∃ j ≤ v + g + g * (L + 1), ∃ k ≤ r + g * (L + 1), W j = Q k := by
  intro g
  induction g with
  | zero => exact fun _ v r _ h1 h2 => ⟨v, by omega, r, by omega, h1.antisymm h2⟩
  | succ g ih =>
    intro hg v r hv h1 h2
    rw [Nat.succ_mul] at hv ⊢
    have hn := hN v (by omega) g (by omega)
    push Not at hn
    obtain ⟨i, hi, hne⟩ := hn
    have a1 := steps hW hw hWQ h1 i
    have a2 := steps (W := Q) (Q := W) hQ hq (fun j k => hQW k j) h2 i
    by_cases e : w (v + (g + 1) + i) = q (r + i)
    · have a3 := hQW _ _ a2 (by rw [← e]; exact hne)
      obtain ⟨j, hj, k, hk, h⟩ := ih (by omega) (v + i + 1) (r + i) (by omega)
        (by rwa [show v + i + 1 + g = v + (g + 1) + i by omega]) a3
      exact ⟨j, by omega, k, by omega, h⟩
    · have a3 := hWQ _ _ a1 e
      obtain ⟨j, hj, k, hk, h⟩ := ih (by omega) (v + i + 1) (r + i + 1) (by omega)
        (by rwa [show v + i + 1 + g = v + (g + 1) + i by omega])
        (step (W := Q) (Q := W) hQ hq (fun j k => hQW k j) a2)
      exact ⟨j, by omega, k, by omega, h⟩

/-- Sequences of coins which have period `p` from place `v` on are determined by their first `v + p` members. -/
lemma card_periodic (v p L : ℕ) (hp : 0 < p) :
    (Finset.univ.filter fun s : Fin (v + p + L) → Bool =>
      ∀ i (hi : i < L), s ⟨v + p + i, by omega⟩ = s ⟨v + i, by omega⟩).card ≤ 2 ^ (v + p) := by
  have : (Finset.univ : Finset (Fin (v + p) → Bool)).card = 2 ^ (v + p) := by simp
  rw [← this]
  refine Finset.card_le_card_of_injOn (fun s i => s ⟨i, by omega⟩) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro s hs t ht hst
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hs ht
  have key : ∀ n (hn : n < v + p + L), s ⟨n, hn⟩ = t ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h : n < v + p
      · exact congrFun hst ⟨n, h⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        rw [hs i (by omega), ht i (by omega)]
        exact ih _ (by omega) _
  exact funext fun i => key i i.2

/-- A fair walk repeats itself with period `p` on a stretch of `L + 1` places with probability at most `2 ^ (-L)`. -/
lemma prob_periodic {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {w : ℕ → Ω → ℤ} (h : FairSteps P w) (v p L : ℕ) (hp : 0 < p) :
    P {ω | ∀ i < L + 1, w (v + p + i) ω = w (v + i) ω} ≤ (1 / 2 : ℝ≥0∞) ^ L := by
  obtain ⟨-, h1, h2⟩ := h
  set S := Finset.univ.filter fun s : Fin (v + p + L) → Bool =>
      ∀ i (hi : i < L), s ⟨v + p + i, by omega⟩ = s ⟨v + i, by omega⟩ with hS
  calc P {ω | ∀ i < L + 1, w (v + p + i) ω = w (v + i) ω}
      ≤ P (⋃ s ∈ S, {ω | ∀ i : Fin (v + p + L), w (i + 1) ω = w i ω + (if s i then 1 else -1)}) := by
        refine measure_mono_ae ?_
        filter_upwards [h1] with ω hω hE
        refine mem_iUnion₂.2 ⟨fun i => decide (w (i + 1) ω = w i ω + 1), ?_, ?_⟩
        · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          have e1 := hE i (by omega)
          have e2 := hE (i + 1) (by omega)
          rw [← add_assoc, ← add_assoc] at e2
          rw [e1, e2]
        · intro i
          rcases hω i with h | h
          · simp [h]
          · have : ¬ (w (i + 1) ω = w i ω + 1) := by omega
            simp only [this, decide_false, Bool.false_eq_true, ite_false]
            omega
    _ ≤ ∑ s ∈ S, P {ω | ∀ i : Fin (v + p + L), w (i + 1) ω = w i ω + (if s i then 1 else -1)} := measure_biUnion_finset_le _ _
    _ = S.card * (1 / 2 : ℝ≥0∞) ^ (v + p + L) := by simp only [h2, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (v + p) * (1 / 2 : ℝ≥0∞) ^ (v + p + L) := by
        gcongr
        exact_mod_cast card_periodic v p L hp
    _ = (1 / 2 : ℝ≥0∞) ^ L := by
        rw [pow_add _ (v + p) L, ← mul_assoc, ← mul_pow, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]

/-- The choice of the length of a stretch. -/
lemma exists_length (G : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ L : ℕ, ((G * (L + 1) + 1 : ℕ) : ℝ) * (G * (1 / 2) ^ L) ≤ ε := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h3 := (h1.const_mul ((G : ℝ) * G)).add (h2.const_mul ((G + 1 : ℝ) * G))
  simp only [mul_zero, add_zero] at h3
  obtain ⟨L, hL⟩ := (h3.eventually (eventually_le_nhds hε)).exists
  refine ⟨L, le_of_eq_of_le ?_ hL⟩
  push_cast
  ring

/-- **Uniform coalescence of two nested chains.** -/
theorem Coalesce_of : X6.Coalesce := by
  intro M ε hε
  obtain ⟨L, hL⟩ := exists_length (2 * M) hε
  set G := 2 * M with hG
  set B := G * (L + 1) + 1 with hB
  refine ⟨G + G * (L + 1), ?_⟩
  intro Ω _ P _ Q W q w hq hw hQ hW hWQ hQW
  refine ⟨⋃ v ∈ Finset.range B, ⋃ p ∈ Finset.range G, {ω | ∀ i < L + 1, w (v + (p + 1) + i) ω = w (v + i) ω}, ?_, ?_, ?_⟩
  · refine Finset.measurableSet_biUnion _ fun v _ => Finset.measurableSet_biUnion _ fun p _ => ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun (hw.1 _) (hw.1 _)
  · calc _ ≤ ∑ v ∈ Finset.range B, ∑ p ∈ Finset.range G, (1 / 2 : ℝ≥0∞) ^ L :=
          (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun v _ =>
            (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun p _ => prob_periodic hw v (p + 1) L p.succ_pos
      _ = ENNReal.ofReal ((B : ℝ) * (G * (1 / 2) ^ L)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by norm_num)]
          simp
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hL
  · filter_upwards [hq.2.1, hw.2.1, hQ, hW, hWQ, hQW] with ω hq hw hQ hW hWQ hQW
    rintro ⟨j0, hj, h1⟩ ⟨k0, hk, h2⟩ hN
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists] at hN
    have h3 := steps (W := fun j => W j ω) (Q := fun k => Q k ω) (w := fun j => w j ω) (q := fun k => q k ω) hW hw hWQ h1 k0
    have hle : (j0 + k0) * (L + 1) ≤ G * (L + 1) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨j, hj', k, hk', h⟩ := common (W := fun j => W j ω) (Q := fun k => Q k ω) (w := fun j => w j ω) (q := fun k => q k ω)
      hW hQ hw hq hWQ hQW L B G hN (j0 + k0) (by omega) 0 k0 (by omega) (by simpa using h3) h2
    exact ⟨j, by omega, k, by omega, h⟩

end CriticalFK.P803
