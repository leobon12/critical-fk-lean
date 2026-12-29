import CriticalFK.P583Tests
import CriticalFK.P404Nodes
import CriticalFK.P415

/-! P584: sums of potentials over the chunks before a leaf (p.206). A potential which is
constant on the blocks of level `j` telescopes along all full gaps. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P584
open CriticalFK.I01

/-- The leaf with the least label among those at the same time. -/
theorem exists_least {n : ℕ} (F : S21.Leaves n) (e : Fin n) :
    ∃ a, F.time a = F.time e ∧ ∀ x, F.time x = F.time a → a ≤ x := by
  have hS : (Finset.univ.filter fun x => F.time x = F.time e).Nonempty := ⟨e, by simp⟩
  have h := Finset.min'_mem _ hS
  refine ⟨_, (Finset.mem_filter.1 h).2, fun x hx => Finset.min'_le _ _ ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.trans (Finset.mem_filter.1 h).2⟩

theorem telescope {n : ℕ} (F : S21.Leaves n) {r : ℝ} (hr : 4 ≤ r) (G : Fin n → ℚ)
    (hG : ∀ e f, F.node r e = F.node r f → G e = G f) (e₀ : Fin n)
    (h₀ : ∀ f, F.time e₀ ≤ F.time f) (e : Fin n) :
    ∑ z ∈ AddressFrame.chunkSet F, (if F.time z.2 ≤ F.time e then G z.2 - G z.1 else 0) =
      G e - G e₀ := by
  have hclose : ∀ a b, |F.time a - F.time b| < 32 → G a = G b := by
    intro a b hab
    refine hG a b (P404.node_of_close F r a b ?_)
    have : |(F.time a : ℝ) - F.time b| < 32 := by exact_mod_cast hab
    linarith
  induction hk : (Finset.univ.filter fun f => F.time f < F.time e).card using
    Nat.strong_induction_on generalizing e with
  | _ k ih =>
  subst hk
  rcases (Finset.univ.filter fun f => F.time f < F.time e).eq_empty_or_nonempty with hE | hE
  · have h1 : ∀ f, F.time e ≤ F.time f := fun f => by
      by_contra h
      have : f ∈ (Finset.univ.filter fun f => F.time f < F.time e) := by simp; omega
      rw [hE] at this; simp at this
    rw [hclose e e₀ (by have := h1 e₀; have := h₀ e; rw [abs_lt]; omega), sub_self]
    refine Finset.sum_eq_zero fun z hz => ?_
    have h2 := (P583.mem_chunkSet.1 hz).2.2.1
    have h3 := h1 z.1
    rw [ite_eq_right (by omega)]
  · obtain ⟨e', he', hmax⟩ := Finset.exists_max_image _ F.time hE
    have h1 : F.time e' < F.time e := (Finset.mem_filter.1 he').2
    have h2 : ∀ f, F.time f < F.time e → F.time f ≤ F.time e' := fun f hf =>
      hmax f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)
    have h3 := ih _ (Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun f hf => by
        have := (Finset.mem_filter.1 hf).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) |>.2
          ⟨e', he', by simp⟩)) e' rfl
    have hz1 : ∀ z ∈ AddressFrame.chunkSet F, F.time z.2 = F.time e → F.time z.1 = F.time e' := by
      intro z hz h
      have a1 := (P583.mem_chunkSet.1 hz).2.2
      have a2 := h2 z.1 (by omega)
      have a3 := a1.2 e'
      omega
    have key : ∑ z ∈ AddressFrame.chunkSet F,
        (if F.time z.2 = F.time e then G z.2 - G z.1 else 0) = G e - G e' := by
      by_cases hgap : F.time e' + 32 ≤ F.time e
      · obtain ⟨a, ha, ha'⟩ := exists_least F e'
        obtain ⟨b, hb, hb'⟩ := exists_least F e
        have hab : (a, b) ∈ AddressFrame.chunkSet F := by
          refine P583.mem_chunkSet.2 ⟨ha', hb', by dsimp only; omega, fun x hx => ?_⟩
          dsimp only at hx
          have := h2 x (by omega)
          omega
        rw [Finset.sum_eq_single_of_mem _ hab]
        · rw [ite_eq_left hb, hclose b e (by rw [hb]; simp), hclose a e' (by rw [ha]; simp)]
        · intro z hz hne
          rw [ite_eq_right]
          intro h
          exact hne (P583.chunk_fst hz hab ((hz1 z hz h).trans ha.symm))
      · rw [hclose e e' (by rw [abs_lt]; omega), sub_self]
        refine Finset.sum_eq_zero fun z hz => ite_eq_right fun h => ?_
        have a1 := (P583.mem_chunkSet.1 hz).2.2.1
        have a2 := hz1 z hz h
        omega
    have hsplit : ∀ z ∈ AddressFrame.chunkSet F,
        (if F.time z.2 ≤ F.time e then G z.2 - G z.1 else 0) =
          (if F.time z.2 ≤ F.time e' then G z.2 - G z.1 else 0) +
          (if F.time z.2 = F.time e then G z.2 - G z.1 else 0) := by
      intro z _
      have a1 := h2 z.2
      by_cases c1 : F.time z.2 = F.time e
      · rw [ite_eq_left c1.le, ite_eq_right (by omega), ite_eq_left c1, zero_add]
      · by_cases c2 : F.time z.2 ≤ F.time e'
        · rw [ite_eq_left (by omega), ite_eq_left c2, ite_eq_right c1, add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right c2, ite_eq_right c1, add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, h3, key]
    ring

/-- The chunk of a full gap lies before a leaf iff the right end does. -/
theorem chunk_before {l r u : ℤ} (h : l + 32 ≤ r) (hu : u ≤ l ∨ r ≤ u) :
    ((S22.middleChunk l r).Nonempty ∧ ∀ q ∈ S22.middleChunk l r, q < u) ↔ r ≤ u := by
  have hn : (S22.middleChunk l r).Nonempty := by
    refine ⟨l + (3 * (r - l) + 7) / 8, ?_⟩
    unfold S22.middleChunk
    rw [Finset.mem_Ico]
    omega
  constructor
  · rintro ⟨-, h2⟩
    obtain ⟨q, hq⟩ := hn
    have := h2 q hq
    have := P583.mem_middle hq
    omega
  · intro h2
    exact ⟨hn, fun q hq => by have := P583.mem_middle hq; omega⟩

/-- A long gap has a chunk of at least one eighth of its length. -/
theorem chunk_scale {l r : ℤ} (h : l + 32 ≤ r) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hgap : 8 * ρ < (r : ℝ) - l) :
    2 / Real.pi ^ 2 * ρ * Real.log ρ ≤ F10.chunkScale (S22.middleChunk l r).card := by
  have h1 := ((P415.U11_4a_of).1 l r (by omega)).1
  have hle : ρ ≤ ((S22.middleChunk l r).card : ℝ) := by linarith
  have h2 : (0:ℝ) ≤ 2 / Real.pi ^ 2 := by positivity
  unfold F10.chunkScale
  exact mul_le_mul (mul_le_mul_of_nonneg_left hle h2) (Real.log_le_log (by linarith) hle)
    (Real.log_nonneg hρ) (mul_nonneg h2 (by linarith))

end CriticalFK.P584
