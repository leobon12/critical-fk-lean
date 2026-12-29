import CriticalFK.P488Level

/-! P488: the common subsequence for the words (Borel–Cantelli). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

/-- **Words and limit path.** `e p` is an error for a piece of perimeter `p`; the expected errors are summable for every jump. -/
theorem word_coupling (h1 : S48.UniformStart) (h2 : S48.TailSmall) {e : ℕ → ℝ≥0∞} (he : ∀ p, e p ≤ 1)
    (he0 : Tendsto e atTop (𝓝 0)) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ (∀ n, 2 ≤ k (ι n)) ∧ ∃ Q : Measure ((ℕ → Word) × S07.CornerPath), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun z => z.1 n) = S48.wordLaw (k (ι n))) ∧ Q.map Prod.snd = S07.uniformSplitLaw 1 ∧
      ∃ σ : ℕ → ℕ → Word × S07.CornerPath → ℕ, (∀ n m, Measurable (σ n m)) ∧
        (∀ m, ∑' n, ∫⁻ z, errAt e σ n m z ∂Q ≠ ⊤) ∧ ∀ᵐ z ∂Q, Good (k ∘ ι) σ z := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨ι₀, hι, Q, hQ, hw, hv, hM⟩ := h1 k hk
  set k₀ := k ∘ ι₀ with hk₀
  have hk0 : Tendsto k₀ atTop atTop := hk.comp hι.tendsto_atTop
  obtain ⟨σ, hσm, hσ⟩ := exists_steps k₀
  have hends : ∀ᵐ z ∂Q, Ends z.2 := by
    have h := ends_ae
    rw [← hv] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hval := word_ae (k := k₀) hw
  -- three kinds of small quantities
  let φ : ℕ ⊕ ℕ ⊕ (ℕ × ℕ × ℕ) → ℕ → ℝ≥0∞ := fun x n => match x with
    | .inl m => ∫⁻ z, errAt e σ n m z ∂Q
    | .inr (.inl l) => Q {z | Thicks ⌈ep l * k₀ n⌉₊ (k₀ n ^ 2) (z.1 n)}
    | .inr (.inr y) => Q {z | Quiet y.1 y.2.1 y.2.2 z.2 ∧ Lates y.1 y.2.1 y.2.2 (k₀ n) (z.1 n)}
  have hφ1 : ∀ x n, φ x n ≤ 1 := by
    rintro (m | l | y) n
    · calc ∫⁻ z, errAt e σ n m z ∂Q ≤ ∫⁻ _, 1 ∂Q := lintegral_mono fun z => by unfold errAt; split_ifs <;> simp [he]
        _ = 1 := by simp
    · exact prob_le_one
    · exact prob_le_one
  have hφ0 : ∀ x, Tendsto (φ x) atTop (𝓝 0) := by
    rintro (m | l | y)
    · refine errAt_tendsto he he0 hk0 hσm m ?_
      filter_upwards [hval, hM] with z g1 g2
      exact ⟨g1, fun j hj => hσ z.1 z.2 g2 m j hj⟩
    · exact (thicks_tendsto hk0 l).congr fun n => (read_law hw n _).symm
    · refine lates_tendsto h2 hk0 hw ?_ y.1 y.2.1 y.2.2
      filter_upwards [hends, hval, hM] with z g1 g2 g3 using ⟨g1, g2, g3.1⟩
  let c : ℕ ≃ ℕ ⊕ ℕ ⊕ (ℕ × ℕ × ℕ) := (Denumerable.eqv _).symm
  obtain ⟨s, hs, hsum⟩ := exists_summable_subseq (φ := fun i => φ (c i)) (fun i => hφ1 (c i)) fun i => hφ0 (c i)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hk0.eventually_ge_atTop 2)
  let r : ℕ → ℕ := fun n => s (n + N)
  have hr : StrictMono r := fun a b h => hs (by omega)
  have hrt := hr.tendsto_atTop
  have hsum' : ∀ x, ∑' n, φ x (r n) ≠ ⊤ := fun x => by
    have h := hsum (c.symm x)
    rw [c.apply_symm_apply] at h
    exact ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) fun n => φ x (s n))
  have hkr : Tendsto (k₀ ∘ r) atTop atTop := hk0.comp hrt
  let cut : (ℕ → Word) × S07.CornerPath → (ℕ → Word) × S07.CornerPath := fun z => (fun n => z.1 (r n), z.2)
  have hcut : Measurable cut := by fun_prop
  refine ⟨ι₀ ∘ r, hι.comp hr, fun n => hN _ ((by omega : N ≤ n + N).trans hs.le_apply), Q.map cut, inferInstance,
    fun n => ?_, ?_, fun n m => σ (r n) m, fun n m => hσm _ _, fun m => ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) hcut]; exact hw (r n)
  · rw [Measure.map_map measurable_snd hcut]; exact hv
  · have h := hsum' (.inl m)
    change ∑' n, ∫⁻ z, errAt e σ (r n) m z ∂Q ≠ ⊤ at h
    refine ne_of_eq_of_ne (tsum_congr fun n => ?_) h
    rw [lintegral_map (measurable_errAt (fun n m => hσm (r n) m) n m) hcut]
    rfl
  refine P192.ae_map_push hcut ?_
  have a2 : ∀ᵐ z ∂Q, ∀ l, ∀ᶠ n in atTop, ¬ Thicks ⌈ep l * k₀ (r n)⌉₊ (k₀ (r n) ^ 2) (z.1 (r n)) :=
    ae_all_iff.2 fun l => ae_eventually_notMem (hsum' (.inr (.inl l)))
  have a3 : ∀ᵐ z ∂Q, ∀ y : ℕ × ℕ × ℕ, ∀ᶠ n in atTop,
      ¬ (Quiet y.1 y.2.1 y.2.2 z.2 ∧ Lates y.1 y.2.1 y.2.2 (k₀ (r n)) (z.1 (r n))) :=
    ae_all_iff.2 fun y => ae_eventually_notMem (hsum' (.inr (.inr y)))
  filter_upwards [a2, a3, hends, hval, hM] with z b2 b3 b4 b5 b6
  have hnear : ∀ m j, S07.jumpEnumeration z.2 m = some j → ∀ ε > 0, ∀ᶠ n in atTop,
      S48.JumpNear ε (k₀ (r n)) (z.1 (r n)).1 (z.1 (r n)).2 (σ (r n) m (z.1 (r n), z.2)) z.2 j.1 j.2 :=
    fun m j hj ε hε => hrt.eventually (hσ z.1 z.2 b6 m j hj ε hε)
  have hM' := marked_sub (k := k₀) (q := z.1) hrt b6
  refine ⟨fun n => b5 _, hM', fun ε hε => path_near (k := k₀ ∘ r) b4 hM'.1 hε, hnear, fun ε hε => ?_⟩
  have h := late_clause (k := k₀ ∘ r) (q := fun n => z.1 (r n)) (σ := fun n m => σ (r n) m (z.1 (r n), z.2)) hkr
      (fun n => b5 _) b4 hM'.1 hnear b2 (fun l a b hq => (b3 (l, a, b)).mono fun n h h' => h ⟨hq, h'⟩) (ε := ε) hε
  exact h

end CriticalFK.P488
#print axioms CriticalFK.P488.word_coupling
