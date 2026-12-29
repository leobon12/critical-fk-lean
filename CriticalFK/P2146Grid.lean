import CriticalFK.P2146Balls

/-! P2146, part 4 (elementary): positions of marks from given dense sets. `clock_grid`: marks on a clock, so close that neighbours differ by less than δ, and the last one comes late. `ring_grid`: cuts of a path which avoid a closed set F, such that every piece which
meets O stays near O, if F is near O. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2146

theorem clock_grid {D : ℕ → Set ℝ} (hD : ∀ k, Dense (D k)) (num : ℕ → ℕ) {σ σ' δ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < σ') (hδ : 0 < δ) :
    ∃ (S : Set ℕ) (φ : ℕ → ℝ), S.Finite ∧ (∀ n ∈ S, φ n ∈ D (num n) ∧ 0 < φ n ∧ φ n < σ') ∧ InjOn φ S ∧
      (∀ s t, 0 ≤ s → s < t → t ≤ σ' → (∀ n ∈ S, ¬ (s < φ n ∧ φ n < t)) → t - s < δ) ∧ ∀ s, (∀ n ∈ S, φ n ≤ s) → σ ≤ s := by
  have h2 : 0 < σ' := h0.trans_lt h1
  obtain ⟨N, hN⟩ := exists_nat_gt (σ' / min (δ/2) (σ' - σ))
  have hm : 0 < min (δ/2) (σ' - σ) := lt_min (half_pos hδ) (sub_pos.2 h1)
  have hN0 : (0 : ℝ) < N := (div_pos h2 hm).trans hN
  set d := σ' / N with hd
  have hd0 : 0 < d := div_pos h2 hN0
  have hNd : N * d = σ' := by rw [hd]; field_simp
  have hdm : d < min (δ/2) (σ' - σ) := by rw [hd, div_lt_iff₀ hN0]; rwa [div_lt_iff₀ hm, mul_comm] at hN
  have hd1 := hdm.trans_le (min_le_left _ _)
  have hd2 := hdm.trans_le (min_le_right _ _)
  have ex : ∀ n : ℕ, ∃ φ, φ ∈ Ioo (n * d) ((n+1) * d) ∧ φ ∈ D (num n) := fun n =>
    (hD (num n)).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 (by nlinarith))
  choose φ hφ hφD using ex
  have up : ∀ {n m : ℕ}, n ≤ m → (n : ℝ) * d ≤ m * d := fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd0.le
  refine ⟨Iio N, φ, finite_Iio N, fun n hn => ⟨hφD n, (by positivity : (0 : ℝ) ≤ n * d).trans_lt (hφ n).1, (hφ n).2.trans_le ?_⟩, ?_, ?_, ?_⟩
  · have := up (Nat.succ_le_of_lt hn); push_cast at this; linarith
  · have mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => (hφ n).2.trans (by have := (hφ (n+1)).1; push_cast at this; exact this)
    exact mono.injective.injOn
  · intro s t hs hst ht hno
    by_contra hn
    have hf := Nat.floor_le (div_nonneg hs hd0.le)
    have hf' := Nat.lt_floor_add_one (s / d)
    set m := ⌊s / d⌋₊
    rw [le_div_iff₀ hd0] at hf
    rw [div_lt_iff₀ hd0] at hf'
    have h3 := hφ (m+1)
    push_cast at h3
    have h4 : (m + 1 + 1) * d ≤ t := by nlinarith [not_lt.1 hn]
    refine hno (m+1) ?_ ⟨hf'.trans h3.1, h3.2.trans_le h4⟩
    have : ((m + 1 + 1 : ℝ)) * d ≤ N * d := by rw [hNd]; exact h4.trans ht
    have := le_of_mul_le_mul_right this hd0
    have : m + 1 + 1 ≤ N := by exact_mod_cast this
    exact Nat.lt_of_succ_le this
  · intro s hs
    have hN1 : 0 < N := by exact_mod_cast hN0
    have h3 := (hφ (N-1)).1
    rw [Nat.cast_pred hN1] at h3
    have := hs (N-1) (Nat.sub_lt hN1 one_pos)
    nlinarith

/-- A grid on which a path moves little. -/
theorem steps {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} (hγ : Continuous γ) {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, 0 < N ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ 1 / N → dist (γ s) (γ t) ≤ δ := by
  obtain ⟨η, h0, h1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (hγ.continuousOn (s := Icc (0 : ℝ) 1))) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt h0
  exact ⟨N+1, N.succ_pos, fun s hs t ht h => (h1 s hs t ht (by rw [Real.dist_eq]; push_cast at h; exact h.trans_lt hN)).le⟩

theorem ring_grid {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} (hγ : Continuous γ) {D : ℕ → Set ℝ} (hD : ∀ k, Dense (D k)) (num : ℕ → ℕ) {F O : Set X} (hF : IsClosed F) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hFO : ∀ p ∈ F, ∃ o ∈ O, dist p o ≤ ε) :
    ∃ (S : Set ℕ) (φ : ℕ → ℝ), S.Finite ∧ (∀ n ∈ S, φ n ∈ D (num n) ∧ 0 < φ n ∧ φ n < 1 ∧ γ (φ n) ∉ F) ∧ InjOn φ S ∧
      ∀ e f, 0 ≤ e → f ≤ 1 → (∀ n ∈ S, ¬ (e < φ n ∧ φ n < f)) → (∃ p ∈ Icc e f, γ p ∈ O) → ∀ q ∈ Icc e f, ∃ o ∈ O, dist (γ q) o ≤ 2 * δ + ε := by
  obtain ⟨N, hN, hs⟩ := steps hγ hδ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ex : ∀ n : ℕ, ∃ φ, (∃ p ∈ Ioo ((n : ℝ) / N) ((n+1) / N), γ p ∉ F) → φ ∈ Ioo ((n : ℝ) / N) ((n+1) / N) ∧ γ φ ∉ F ∧ φ ∈ D (num n) := fun n => by
    by_cases h : ∃ p ∈ Ioo ((n : ℝ) / N) ((n+1) / N), γ p ∉ F
    · obtain ⟨p, h1, h2⟩ := h
      obtain ⟨φ, ⟨h3, h4⟩, h5⟩ := (hD (num n)).inter_open_nonempty _ (isOpen_Ioo.inter (hF.isOpen_compl.preimage hγ)) ⟨p, h1, h2⟩
      exact ⟨φ, fun _ => ⟨h3, h4, h5⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose φ hφ using ex
  have up : ∀ {n m : ℕ}, n ≤ m → (n : ℝ) / N ≤ m / N := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) hN0.le
  have wid : ∀ x : ℝ, (x + 1) / N = x / N + 1 / N := fun x => add_div _ _ _
  let S : Set ℕ := {n | n < N ∧ ∃ p ∈ Ioo ((n : ℝ) / N) ((n+1) / N), γ p ∉ F}
  have top : ∀ n < N, ((n : ℝ) + 1) / N ≤ 1 := fun n hn => by rw [div_le_one hN0]; exact_mod_cast hn
  -- a cell without a cut lies in F
  have full : ∀ n < N, n ∉ S → ∀ q ∈ Icc ((n : ℝ) / N) ((n+1) / N), γ q ∈ F := fun n hn hS q hq => by
    have hlt : (n : ℝ) / N < (n+1) / N := by rw [wid]; exact lt_add_of_pos_right _ (by positivity)
    have h1 : Ioo ((n : ℝ) / N) ((n+1) / N) ⊆ γ ⁻¹' F := fun p hp => by
      by_contra h; exact hS ⟨hn, p, hp, h⟩
    rw [← closure_Ioo hlt.ne] at hq
    exact closure_minimal h1 (hF.preimage hγ) hq
  refine ⟨S, φ, (finite_Iio N).subset fun n hn => hn.1, fun n hn => ?_, fun n hn m hm h => ?_, fun e f he hf hno ⟨p, hp, hpO⟩ q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hφ n hn.2
    exact ⟨h3, (by positivity : (0 : ℝ) ≤ n / N).trans_lt h1.1, h1.2.trans_le (top n hn.1), h2⟩
  · have h1 := (hφ n hn.2).1
    have h2 := (hφ m hm.2).1
    rw [← h] at h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have := up (Nat.succ_le_of_lt h3); push_cast at this; linarith [h1.2, h2.1]
    · have := up (Nat.succ_le_of_lt h3); push_cast at this; linarith [h1.1, h2.2]
  have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨he.trans hq.1, hq.2.trans hf⟩
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨he.trans hp.1, hp.2.trans hf⟩
  -- the cell of a point
  obtain ⟨m, hm, m1, m2⟩ : ∃ m < N, (m : ℝ) / N ≤ q ∧ q ≤ (m+1) / N := by
    rcases hq01.2.lt_or_eq with h | rfl
    · refine ⟨⌊q * N⌋₊, (Nat.floor_lt (by nlinarith [hq01.1])).2 (by nlinarith), ?_, ?_⟩
      · rw [div_le_iff₀ hN0]; exact Nat.floor_le (by nlinarith [hq01.1])
      · rw [le_div_iff₀ hN0]; exact (Nat.lt_floor_add_one _).le
    · refine ⟨N-1, Nat.sub_lt hN one_pos, ?_, ?_⟩ <;> rw [Nat.cast_pred hN]
      · rw [div_le_one hN0]; linarith
      · rw [sub_add_cancel, div_self hN0.ne']
  have near : ∀ {o}, o ∈ F → ∀ {c}, dist (γ q) o ≤ c → c ≤ 2 * δ → ∃ o ∈ O, dist (γ q) o ≤ 2 * δ + ε := fun {o} ho {c} h1 h2 => by
    obtain ⟨o', h3, h4⟩ := hFO o ho
    exact ⟨o', h3, by linarith [dist_triangle (γ q) o o']⟩
  by_cases hmS : m ∈ S
  swap
  · exact near (full m hm hmS q ⟨m1, m2⟩) (dist_self _).le (by positivity)
  have g := (hφ m hmS.2).1
  have w := wid m
  rcases not_and_or.1 (hno m hmS) with h | h
  · -- the cut lies before the piece
    have h := not_lt.1 h
    rcases le_total p (((m : ℝ)+1) / N) with h1 | h1
    · exact ⟨_, hpO, (hs q hq01 p hp01 (abs_le.2 ⟨by linarith [hp.1, g.1], by linarith [hp.1, g.1]⟩)).trans (by linarith)⟩
    have hb : ((m : ℝ)+1) / N ∈ Icc (0 : ℝ) 1 := ⟨hq01.1.trans m2, top m hm⟩
    have h2 := hs q hq01 _ hb (abs_le.2 ⟨by linarith [hp.1, g.1], by linarith [show (0:ℝ) ≤ 1/N by positivity]⟩)
    rcases h1.eq_or_lt with h1 | h1
    · exact ⟨_, hpO, by rw [← h1]; linarith⟩
    have hm1 : m + 1 < N := by
      have := h1.trans_le hp01.2
      rw [div_lt_one hN0] at this; exact_mod_cast this
    have w' := wid ((m : ℝ)+1)
    by_cases hS1 : m + 1 ∈ S
    · have g' := (hφ (m+1) hS1.2).1
      push_cast at g'
      have h3 := not_lt.1 ((not_and_or.1 (hno (m+1) hS1)).resolve_left fun h => h (by linarith [hq.1, g'.1]))
      have h4 := hs _ hb p hp01 (abs_le.2 ⟨by linarith [hp.2, g'.2], by linarith [show (0:ℝ) ≤ 1/N by positivity]⟩)
      exact ⟨_, hpO, by linarith [dist_triangle (γ q) (γ (((m : ℝ)+1) / N)) (γ p)]⟩
    · refine near (full (m+1) hm1 hS1 (((m : ℝ)+1) / N) ?_) h2 (by linarith)
      push_cast
      exact ⟨le_rfl, by rw [w']; linarith [show (0:ℝ) ≤ 1/N by positivity]⟩
  · -- the cut lies behind the piece
    have h := not_lt.1 h
    rcases le_total ((m : ℝ) / N) p with h1 | h1
    · exact ⟨_, hpO, (hs q hq01 p hp01 (abs_le.2 ⟨by linarith [hp.2, g.2], by linarith [hp.2, g.2]⟩)).trans (by linarith)⟩
    have hb : (m : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, m1.trans hq01.2⟩
    have h2 := hs q hq01 _ hb (abs_le.2 ⟨by linarith [show (0:ℝ) ≤ 1/N by positivity], by linarith [hq.2, g.2]⟩)
    rcases h1.eq_or_lt with h1 | h1
    · exact ⟨_, hpO, by rw [h1]; linarith⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
      rcases m with - | n
      · rw [Nat.cast_zero, zero_div] at h1; exact absurd hp01.1 h1.not_ge
      · exact ⟨n, rfl⟩
    push_cast at *
    have w' := wid (n : ℝ)
    have hn1 : n < N := by omega
    by_cases hS1 : n ∈ S
    · have g' := (hφ n hS1.2).1
      have h3 := not_lt.1 ((not_and_or.1 (hno n hS1)).resolve_right fun h => h (by linarith [hq.2, g'.2]))
      have h4 := hs _ hb p hp01 (abs_le.2 ⟨by linarith [show (0:ℝ) ≤ 1/N by positivity], by linarith [hp.1, g'.1]⟩)
      exact ⟨_, hpO, by linarith [dist_triangle (γ q) (γ (((n : ℝ)+1) / N)) (γ p)]⟩
    · exact near (full n hn1 hS1 (((n : ℝ)+1) / N) ⟨by rw [w']; linarith [show (0:ℝ) ≤ 1/N by positivity], le_rfl⟩) h2 (by linarith)

end CriticalFK.P2146
