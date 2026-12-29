import CriticalFK.P1663Mean

/-! P1663: induction over the address. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193 S48

theorem Wide.mono {ρ ρ' : ℝ} (h : ρ' ≤ ρ) {k : ℕ} {E : Set ℕ} (hE : Wide ρ k E) : Wide ρ' k E := by
  obtain ⟨A, B, rfl, h1, h2⟩ := hE
  exact ⟨A, B, rfl, fun i => ⟨(h1 i).1, (h1 i).2.imp_right fun h3 => (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)).trans h3⟩, h2⟩

theorem Broad.mono {ρ ρ' : ℝ} (h : ρ' ≤ ρ) {k : ℕ} : ∀ {n : ℕ} {E : Set ℕ}, Broad ρ k n E → Broad ρ' k n E
  | 0, _, hE => hE
  | _+1, _, ⟨F, G, hE, hF, hG⟩ => ⟨F, G, hE, hF.imp_right (Wide.mono h), hG.mono h⟩

theorem broad_empty (ρ : ℝ) (k : ℕ) : ∀ n : ℕ, Broad ρ k n ∅
  | 0 => rfl
  | n+1 => ⟨∅, ∅, by simp, .inl rfl, broad_empty ρ k n⟩

theorem FineN.mono {n : ℕ} {ρ ρ' : ℝ} (h : ρ' ≤ ρ) {k : ℕ} {E : Set ℕ} {i : ℕ} {q : Word} (hq : FineN n ρ k E i q) : FineN n ρ' k E i q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
  exact ⟨h1, h2, h3, (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans h4,
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans h5, h6.mono h⟩

theorem kept_union (q : Word) (e : ℕ) (F G : Set ℕ) : kept q e (F ∪ G) = kept q e F ∪ kept q e G := by
  ext s; simp only [kept, mem_ofPred_eq, mem_union]; constructor
  · rintro ⟨x, h1 | h1, h2⟩
    · exact .inl ⟨x, h1, h2⟩
    · exact .inr ⟨x, h1, h2⟩
  · rintro (⟨x, h1, h2⟩ | ⟨x, h1, h2⟩)
    · exact ⟨x, .inl h1, h2⟩
    · exact ⟨x, .inr h1, h2⟩

/-- **One step for several windows**: the estimate for one pair of intervals, applied to each pair. -/
theorem steps (hS : StepEstimate) (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : ∀ (n : ℕ) (η : ℝ≥0∞), 0 < η →
    ∃ ρ' : ℝ, 0 < ρ' ∧ ∃ K : ℕ, ∀ b : S08.SideLengths, K ≤ b.perimeter → (∀ s, ρ * b.perimeter ≤ b.get s) →
    ∀ E, Ends ρ b.perimeter (b.left + 1) n E → S08.peelingSequenceLaw b {s | ¬ FineN n ρ' b.perimeter E i (b, S48.stopWord s)} ≤ η
  | 0, η, hη => by
    obtain ⟨ρ', h1, K, hK⟩ := hS i ρ η hρ hη
    refine ⟨ρ', h1, K, fun b hb hs E hE => (measure_mono ?_).trans
      (hK b hb hs (fun _ => 0) (fun _ => 0) fun i => ⟨Nat.zero_le _, .inl le_rfl⟩)⟩
    intro s (hn : ¬ FineN 0 ρ' b.perimeter E i (b, stopWord s)) hf
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := hf
    exact hn ⟨f1, f2, f3, f4, f5, by rw [show E = ∅ from hE]; simp [Broad, kept]⟩
  | n+1, η, hη => by
    have h2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨ρ₁, h1, K₁, hK₁⟩ := hS i ρ (η / 2) hρ h2
    obtain ⟨ρ₂, h3, K₂, hK₂⟩ := steps hS i hρ n (η / 2) h2
    refine ⟨min ρ₁ ρ₂, lt_min h1 h3, max K₁ K₂, fun b hb hs E hE => ?_⟩
    obtain ⟨A, B, G, rfl, hAB, hG⟩ := hE
    refine (measure_mono (t := {s | ¬ Fine ρ₁ b.perimeter (arcs A B) i (b, stopWord s)} ∪ {s | ¬ FineN n ρ₂ b.perimeter G i (b, stopWord s)})
      fun s hn => ?_).trans ((measure_union_le _ _).trans ((add_le_add (hK₁ b (le_of_max_le_left hb) hs A B fun i => ?_)
        (hK₂ b (le_of_max_le_right hb) hs G hG)).trans (ENNReal.add_halves η).le))
    · by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
      obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, g⟩ := hc
      obtain ⟨-, -, -, g4, g5, g6⟩ := g.mono (min_le_right ρ₁ ρ₂)
      have f7 : ∀ x : ℕ, min ρ₁ ρ₂ * (x:ℝ) ≤ ρ₁ * x := fun x => mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      exact hn ⟨f1, f2, f3, (f7 _).trans f4, (f7 _).trans f5, _, _, kept_union _ _ _ _, f6.imp_right (Wide.mono (min_le_left _ _)), g6⟩
    · have := hAB i
      push_cast at this
      exact this

/-- The estimate at one address: every entry with a flat list, and every fresh entry. -/
def Claim (n : ℕ) (a : S12.Address) : Prop :=
  ∀ (ρ₀ : ℝ) (η : ℝ≥0∞), 0 < ρ₀ → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (∀ E κ p, Range (n+1) ρ₀ k E → Flat k E κ → (∀ s ∈ p, Dead k s) → loss ρ k κ a p ≤ η) ∧
    ∀ m : EntryMode, m.1 = true → lossAt ρ k m a ≤ η

theorem uniform_prob {k : ℕ} {E : Set ℕ} (hE : E ⊆ Iio k) (hn : E.Nonempty) : IsProbabilityMeasure (ProbabilityTheory.uniformOn E) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn ((finite_Iio k).subset hE) hn

theorem uniform_flat {k : ℕ} {E F : Set ℕ} (hE : E ⊆ Iio k) (hn : E.Nonempty) (hF : ∀ t, 0 < t → t < k → (t ∈ E ↔ t ∈ F)) :
    Flat k F (ProbabilityTheory.uniformOn E) := by
  have hf := (finite_Iio k).subset hE
  refine ⟨uniform_prob hE hn, (Measure.count E)⁻¹, ENNReal.inv_ne_zero.2 (Measure.count_apply_lt_top.2 hf).ne, fun s hs h0 => ?_⟩
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply .of_discrete]
  simp only [← hF s h0 hs]
  split_ifs with h
  · rw [inter_eq_right.2 (singleton_subset_iff.2 h), Measure.count_singleton, mul_one]
  · rw [inter_singleton_eq_empty.2 h, measure_empty, mul_zero]

/-- The law of the entry with a uniform list, for the bad event. -/
theorem entryPaths_loss {k : ℕ} {E : Set ℕ} (hE : E ⊆ Iio k) (hn : E.Nonempty) (ρ : ℝ) (a : S12.Address) :
    entryPaths k E {T | ¬ Sound ρ k T a} = loss ρ k (ProbabilityTheory.uniformOn E) a [] := by
  have := uniform_prob hE hn
  unfold entryPaths loss
  simp only [put_nil]
  exact Measure.prod_apply (bad_measurable ρ k k a)

/-- A birth is an entry with a uniform list, so it is enough to have the estimate for lists. -/
theorem claim_of_lists (n : ℕ) (hQ : QueryIsEntry) {a : S12.Address}
    (h : ∀ (ρ₀ : ℝ) (η : ℝ≥0∞), 0 < ρ₀ → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ E κ p, Range (n+1) ρ₀ k E → Flat k E κ → (∀ s ∈ p, Dead k s) → loss ρ k κ a p ≤ η) : Claim n a := by
  intro ρ₀ η h0 hη
  obtain ⟨ρ, hρ, K, hK⟩ := h (min ρ₀ 1) η (lt_min h0 one_pos) hη
  refine ⟨ρ, hρ, max K 2, fun k hk => ⟨fun E κ p hE => hK k (le_of_max_le_left hk) E κ p ?_, fun m hm => ?_⟩⟩
  · exact ⟨hE.1.mono (min_le_left _ _), hE.2⟩
  · have hk2 : 2 ≤ k := le_of_max_le_right hk
    have hne : (Iio k).Nonempty := ⟨0, by simp; omega⟩
    refine ((hQ k hk2 {T | ¬ Sound ρ k T a} (sound_measurable ρ k a).compl).2 m hm).trans ?_
    rw [entryPaths_loss subset_rfl hne]
    refine hK k (le_of_max_le_left hk) _ _ _ ⟨⟨Iio k, ∅, by simp, .inr ⟨fun _ => 0, fun _ => k, ?_, fun i => ⟨le_rfl, .inr ?_⟩, 0, (by omega : 0 < k)⟩,
      broad_empty _ _ _⟩, hne⟩
      (uniform_flat subset_rfl hne fun _ _ _ => Iff.rfl) (by simp)
    · ext t; simp [arcs]
    · have := mul_le_mul_of_nonneg_right (min_le_right ρ₀ 1) (Nat.cast_nonneg (α := ℝ) k)
      push_cast; linarith

theorem claim_nil (n : ℕ) (hB : FiniteBranch) (hQ : QueryIsEntry) : Claim n [] := by
  refine claim_of_lists n hQ fun ρ₀ η h0 hη => ?_
  obtain ⟨δ, hδ, hδ1, K, hK⟩ := average (n+1) h0 hη
  refine ⟨δ, hδ, max K 2, fun k hk E κ p hE hκ hp => ?_⟩
  refine (hK k (le_of_max_le_left hk) δ [] E κ 0 hE hκ (fun t ht htk _ hg p hp => ?_) p hp).trans (by rw [zero_add])
  refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun τ => ?_))
  have hs := split_eq ht htk hp τ
  refine one_root hB hδ1 (le_of_max_le_right hk) rfl (by rw [aim_put ht htk hp]; exact ht) ?_ fun s => ?_
  · rw [hs]; simp only [S08.SideLengths.perimeter]; omega
  · rw [hs]
    cases s
    · have := hg.1
      change δ * k ≤ ((t - 1 : ℕ) : ℝ) + 1
      linarith
    · have := hg.2.1
      change δ * k ≤ ((k - t - 1 : ℕ) : ℝ) + 1
      linarith

theorem claim_cons (n : ℕ) (hB : FiniteBranch) (hQ : QueryIsEntry) (hS : StepEstimate) (i : ℕ) {a : S12.Address} (ha : Claim n a) :
    Claim n (i :: a) := by
  refine claim_of_lists n hQ fun ρ₀ η h0 hη => ?_
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by finiteness)
  obtain ⟨δ, hδ, hδ1, K₁, hK₁⟩ := average (n+1) h0 hη3
  obtain ⟨r, hr, K₂, hK₂⟩ := steps hS i hδ (n+1) (η/3) hη3
  obtain ⟨ρ₂, hρ₂, K₃, hK₃⟩ := ha (min r 1) (η/3) (lt_min hr one_pos) hη3
  have hm : 0 < min r 1 := lt_min hr one_pos
  refine ⟨min r 1 * ρ₂, by positivity, max (max K₁ K₂) (max 2 ⌈K₃ / min r 1⌉₊), fun k hk E κ p hE hκ hp => ?_⟩
  have k1 : K₁ ≤ k := le_of_max_le_left (le_of_max_le_left hk)
  have k2 : K₂ ≤ k := le_of_max_le_right (le_of_max_le_left hk)
  have k3 : (K₃ : ℝ) ≤ min r 1 * k := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 (le_of_max_le_right (le_of_max_le_right hk)))
    rwa [div_le_iff₀' hm] at this
  have hc : ∀ k' : ℕ, min r 1 * k ≤ k' → Small (n+1) (min r 1) ρ₂ k' a (η/3) := fun k' hk' => by
    have h1 := hK₃ k' (by exact_mod_cast k3.trans hk')
    exact ⟨h1.2, fun E κ p hne hE => h1.1 E κ p ⟨hE, hne⟩⟩
  refine (hK₁ k k1 _ (i :: a) E κ (η/3 + η/3) hE hκ (fun t ht htk _ hg p hp => ?_) p hp).trans (ENNReal.add_thirds η).le
  obtain ⟨g1, g2, g3⟩ := hg
  have hEk : E ∩ Iio k = E := inter_eq_left.2 hE.1.sub
  have hbk : (⟨t - 1, k - t - 1⟩ : S08.SideLengths).perimeter = k := by simp only [S08.SideLengths.perimeter]; omega
  refine (step_le hB hm (min_le_right _ _) hρ₂ hκ hc hp ht htk (F := E) fun q _ e => by rw [hEk]).trans (add_le_add ?_ le_rfl)
  have h5 := hK₂ ⟨t - 1, k - t - 1⟩ (by rw [hbk]; exact k2) (fun s => by
    rw [hbk]
    cases s
    · exact g1
    · exact g2) E (by
      rw [hbk]
      change Ends δ k (t - 1 + 1) (n+1) E
      rwa [show t - 1 + 1 = t by omega])
  rw [hbk] at h5
  exact (measure_mono fun s (hs : ¬ FineN (n+1) (min r 1) k E i _) (hf : FineN (n+1) r k E i _) => hs (hf.mono (min_le_left _ _))).trans h5

theorem claim_all (n : ℕ) (hB : FiniteBranch) (hQ : QueryIsEntry) (hS : StepEstimate) : ∀ a : S12.Address, Claim n a
  | [] => claim_nil n hB hQ
  | i :: a => claim_cons n hB hQ hS i (claim_all n hB hQ hS a)

end CriticalFK.P1663
