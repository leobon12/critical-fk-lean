import CriticalFK.P1790Jump
import CriticalFK.P593Rank

/-! P1880: a condition on the jumps of finite paths which says in the limit "X is the size of the jump of rank k". The numbers
of jumps above X - ε and above X + ε are bounded from below and above, and two large jumps have different sizes. The limit is taken
through closures, so nothing has to be closed. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1880
open P1294 (RankedJump jumpSize)
open P593 (size_nonneg size_zero)

/-- k + 1 jumps of size at least about X, at most k jumps larger than X + ε, no two jumps of nearly the same size, no jump after time n. -/
structure Spec (k n : ℕ) (ε : ℝ) (q : S12.SidePath × ℝ) : Prop where
  up : 3 * ε ≤ q.2 → ∃ s : Finset ℝ≥0, s.card = k + 1 ∧ ∀ τ ∈ s, q.2 - ε ≤ jumpSize q.1 τ
  down : ∀ s : Finset ℝ≥0, (∀ τ ∈ s, q.2 + ε < jumpSize q.1 τ) → s.card ≤ k
  apart : ∀ σ τ : ℝ≥0, σ ≠ τ → ε ≤ jumpSize q.1 σ → ε ≤ jumpSize q.1 τ → 1 / ((n : ℝ) + 1) ≤ |jumpSize q.1 σ - jumpSize q.1 τ|
  stop : ∀ τ : ℝ≥0, (n : ℝ) ≤ τ → jumpSize q.1 τ = 0

theorem Spec.mono {k n n' : ℕ} (h : n ≤ n') {ε q} (H : Spec k n ε q) : Spec k n' ε q where
  up := H.up
  down := H.down
  apart σ τ a b c := le_trans (by have : (n : ℝ) ≤ n' := by exact_mod_cast h
                                  gcongr) (H.apart σ τ a b c)
  stop τ a := H.stop τ (le_trans (by exact_mod_cast h) a)

/-- A point of the closure and a point of the set have nearly the same jumps. -/
theorem near {S : Set (S12.SidePath × ℝ)} {w : S12.SidePath} {X : ℝ} (h : (w, X) ∈ closure S) {η : ℝ} (hη : 0 < η) (K : ℝ≥0) :
    ∃ z Y, (z, Y) ∈ S ∧ |Y - X| ≤ η ∧ ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t : ℝ≥0, |(l t : ℝ) - t| ≤ η) ∧
      ∀ τ ≤ K, |jumpSize z (l τ) - jumpSize w τ| ≤ 2 * η := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.1 h
  have h1 := (continuous_fst.tendsto _).comp ht
  have h2 := (continuous_snd.tendsto _).comp ht
  obtain ⟨n, ⟨l, l1, l2⟩, h3⟩ := ((GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 h1 η hη K).and
    (h2.eventually (Metric.closedBall_mem_nhds X hη))).exists
  refine ⟨(x n).1, (x n).2, hx n, h3, l, l1, fun τ hτ => ?_⟩
  rcases eq_or_ne τ 0 with rfl | h0
  · rw [show l 0 = 0 from l.map_bot, size_zero, size_zero, sub_self, abs_zero]; positivity
  have := P1790.leap_near l2 (pos_iff_ne_zero.2 h0) hτ
  refine le_trans (abs_norm_sub_norm_le _ _) ?_
  rwa [dist_eq_norm] at this

section
variable {w : S12.SidePath} {X : ℝ} {k : ℕ}

/-- The hypothesis of the limit lemma. -/
def Limit (k : ℕ) (w : S12.SidePath) (X : ℝ) : Prop := ∀ m : ℕ, ∃ n, (w, X) ∈ closure {q | Spec k n (1 / ((m : ℝ) + 1)) q}

theorem Limit.stop (h : Limit k w X) : ∃ N : ℕ, ∀ τ : ℝ≥0, (N : ℝ) ≤ τ → jumpSize w τ = 0 := by
  obtain ⟨n, hn⟩ := h 0
  refine ⟨n + 1, fun τ hτ => ?_⟩
  by_contra h0
  have hp : 0 < jumpSize w τ := (size_nonneg w τ).lt_of_ne' h0
  obtain ⟨z, Y, hz, -, l, l1, l2⟩ := near hn (lt_min one_pos (show 0 < jumpSize w τ / 4 by positivity)) τ
  have h1 := l2 τ le_rfl
  have e1 := min_le_left 1 (jumpSize w τ / 4)
  have e2 := min_le_right 1 (jumpSize w τ / 4)
  have h2 := (abs_le.1 (l1 τ)).1
  push_cast at hτ
  rw [hz.stop (l τ) (by linarith)] at h1
  linarith [(abs_le.1 h1).1]

theorem Limit.ties (h : Limit k w X) {σ τ : ℝ≥0} (hp : 0 < jumpSize w σ) (he : jumpSize w τ = jumpSize w σ) : τ = σ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hp)
  obtain ⟨n, hn⟩ := h m
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨z, Y, hz, -, l, l1, l2⟩ := near hn (lt_min (show 0 < jumpSize w σ / 4 by positivity) (show 0 < 1 / ((n : ℝ) + 1) / 5 by positivity)) (max σ τ)
  have e1 := min_le_left (jumpSize w σ / 4) (1 / ((n : ℝ) + 1) / 5)
  have e2 := min_le_right (jumpSize w σ / 4) (1 / ((n : ℝ) + 1) / 5)
  have h1 := abs_le.1 (l2 σ (le_max_left _ _))
  have h2 := abs_le.1 (l2 τ (le_max_right _ _))
  have h3 := hz.apart (l τ) (l σ) (fun h => hne (l.injective h)) (by dsimp only; linarith [h2.1]) (by dsimp only; linarith [h1.1])
  dsimp only at h3
  rcases le_abs.1 h3 with h4 | h4 <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem Limit.up (h : Limit k w X) (hX : 0 < X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℝ≥0, s.card = k + 1 ∧ ∀ τ ∈ s, X - δ ≤ jumpSize w τ := by
  wlog hs : δ < X generalizing δ
  · obtain ⟨s, h1, h2⟩ := this (δ := X / 2) (by positivity) (by linarith)
    exact ⟨s, h1, fun τ hτ => by linarith [h2 τ hτ, not_lt.1 hs]⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < δ / 8 by positivity)
  obtain ⟨n, hn⟩ := h m
  obtain ⟨z, Y, hz, hY, l, l1, l2⟩ := near hn (lt_min one_pos (show 0 < δ / 8 by positivity)) ((n : ℝ≥0) + 1)
  have e1 := min_le_left 1 (δ / 8)
  have e2 := min_le_right 1 (δ / 8)
  have hY := abs_le.1 hY
  obtain ⟨s, h1, h2⟩ := hz.up (by dsimp only; linarith [hY.1])
  refine ⟨s.map l.symm.toEquiv.toEmbedding, by rw [Finset.card_map, h1], fun τ hτ => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hτ
  change X - δ ≤ jumpSize w (l.symm u)
  have h3 := h2 u hu
  dsimp only at h3
  have h4 : (u : ℝ) < n := by
    by_contra h4
    have := hz.stop u (not_lt.1 h4)
    dsimp only at this
    linarith [hY.1]
  have h5 := (abs_le.1 (l1 (l.symm u))).1
  have h6 := l2 (l.symm u) (by
    rw [← NNReal.coe_le_coe]; push_cast; rw [l.apply_symm_apply] at h5; linarith)
  rw [l.apply_symm_apply] at h6
  linarith [(abs_le.1 h6).2, hY.1]

theorem Limit.down (h : Limit k w X) {δ : ℝ} (hδ : 0 < δ) (s : Finset ℝ≥0) (hs : ∀ τ ∈ s, X + δ < jumpSize w τ) : s.card ≤ k := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < δ / 4 by positivity)
  obtain ⟨n, hn⟩ := h m
  obtain ⟨z, Y, hz, hY, l, l1, l2⟩ := near hn (show 0 < δ / 8 by positivity) (s.sup id)
  have hY := abs_le.1 hY
  rw [← Finset.card_map l.toEquiv.toEmbedding]
  refine hz.down _ fun τ hτ => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hτ
  change Y + _ < jumpSize z (l u)
  have h6 := abs_le.1 (l2 u (Finset.le_sup (f := id) hu))
  linarith [hs u hu, hY.2, h6.1]

/-- **X is the size of the jump of rank k.** -/
theorem Limit.ranked (h : Limit k w X) (hX : 0 < X) {D : ℝ≥0∞} (hD : ∀ s : ℝ≥0, D ≤ s → jumpSize w s = 0) :
    ∃ s, RankedJump w D k s ∧ X = jumpSize w s := by
  obtain ⟨N, hN⟩ := h.stop
  have hfin : {s : ℝ≥0 | X / 2 < jumpSize w s}.Finite := by
    refine (P593.finite_big w N (half_pos hX)).subset fun s hs => ⟨?_, hs⟩
    by_contra h1
    have := hN s (by have : (N : ℝ≥0) < s := not_le.1 h1
                     exact_mod_cast this.le)
    rw [mem_ofPred_eq, this] at hs; linarith
  -- a gap below and above X
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ s, |jumpSize w s - X| ≤ δ → jumpSize w s = X := by
    have hne : ∀ᶠ y in 𝓝 X, ∀ s ∈ hfin.toFinset, jumpSize w s ≠ X → y ≠ X → |y - X| < |jumpSize w s - X| := by
      refine (Finset.eventually_all _).2 fun s _ => ?_
      by_cases he : jumpSize w s = X
      · exact Eventually.of_forall fun y h => absurd he h
      · filter_upwards [Metric.ball_mem_nhds X (abs_pos.2 (sub_ne_zero.2 he))] with y hy _ _ using hy
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hne
    refine ⟨min (r / 2) (X / 4), by positivity, fun s hs => ?_⟩
    by_contra he
    have m1 := min_le_left (r / 2) (X / 4)
    have m2 := min_le_right (r / 2) (X / 4)
    have h1 := (abs_le.1 hs).1
    have h2 := hb (y := jumpSize w s) (by rw [Real.dist_eq]; linarith) s (hfin.mem_toFinset.2 (by
      change X / 2 < _; linarith)) he he
    exact lt_irrefl _ h2
  set A : Finset ℝ≥0 := hfin.toFinset.filter fun s => X < jumpSize w s with hA
  have mA : ∀ s, s ∈ A ↔ X < jumpSize w s := fun s => by
    rw [hA, Finset.mem_filter, hfin.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨by change X / 2 < _; linarith, h⟩⟩
  have hAk : A.card ≤ k := h.down (half_pos hδ) A fun s hs => by
    by_contra hlt
    have h1 := (mA s).1 hs
    have := hgap s (by rw [abs_le]; constructor <;> linarith [not_lt.1 hlt])
    linarith
  obtain ⟨B, hB, hB'⟩ := h.up hX hδ
  obtain ⟨σ, hσ, hσA⟩ : ∃ σ ∈ B, σ ∉ A := by
    by_contra hno
    push Not at hno
    have := Finset.card_le_card hno
    omega
  have hσX : jumpSize w σ = X := hgap σ (by
    have h1 := hB' σ hσ
    have h2 := not_lt.1 fun h => hσA ((mA σ).2 h)
    rw [abs_le]; constructor <;> linarith)
  have hBA : B ⊆ insert σ A := fun τ hτ => by
    rw [Finset.mem_insert, mA]
    by_cases hlt : X < jumpSize w τ
    · exact .inr hlt
    · left
      have h1 := hB' τ hτ
      have h2 := hgap τ (by rw [abs_le]; constructor <;> linarith [not_lt.1 hlt])
      exact h.ties (hσX ▸ hX) (h2.trans hσX.symm)
  have hAc : A.card = k := by
    have h1 := Finset.card_le_card hBA
    have h2 := Finset.card_insert_le σ A
    omega
  have hlife : ∀ s : ℝ≥0, 0 < jumpSize w s → (s : ℝ≥0∞) < D := fun s hs => by
    by_contra hge
    rw [hD s (not_lt.1 hge)] at hs; exact lt_irrefl _ hs
  have hset : {r : ℝ≥0 | (r : ℝ≥0∞) < D ∧ jumpSize w σ < jumpSize w r} = (A : Set ℝ≥0) := by
    ext r
    rw [Finset.mem_coe, mA, hσX]
    exact ⟨fun h => h.2, fun h => ⟨hlife r (hX.trans h), h⟩⟩
  refine ⟨σ, ⟨pos_iff_ne_zero.2 fun h0 => ?_, hlife σ (hσX ▸ hX), hσX ▸ hX, ?_, ?_, fun r _ hr => h.ties (hσX ▸ hX) hr⟩, hσX.symm⟩
  · rw [h0, size_zero] at hσX; linarith
  · rw [hset]; exact A.finite_toSet
  · rw [hset, Set.ncard_coe_finset, hAc]
end

end CriticalFK.P1880
