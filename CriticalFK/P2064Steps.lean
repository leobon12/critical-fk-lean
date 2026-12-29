import CriticalFK.P1233Path
import CriticalFK.P1230Rank

/-! P2064: words only. Outside of finitely many matched steps all steps have a small detached part, and, up to a time before the lifetime, a small
increment (`small_steps`); near the end the side sums are small (`P1233.sums_small`). No balance of the rings is used: a large detached part without a jump would be
one more large child than the fan has. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P2064
open F14 S08 P488

/-- A small entry number `N` of the sorted list: at most `N` entries are large. -/
theorem sort_count {A : Type*} (f : A → ℕ) (L : List A) {N : ℕ} {y : A} (h : (L.mergeSort (fun x y => decide (f x ≥ f y)))[N]? = some y) {M : ℝ}
    (hy : (f y : ℝ) < M) : L.countP (fun x => decide (M ≤ (f x : ℝ))) ≤ N := by
  set S := L.mergeSort (fun x y => decide (f x ≥ f y)) with hS
  have hp : S.Pairwise fun a b => decide (f a ≥ f b) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  rw [← (List.mergeSort_perm L (fun x y => decide (f x ≥ f y))).countP_eq, ← hS, ← List.take_append_drop N S, List.countP_append]
  have h1 : (S.drop N).countP (fun x => decide (M ≤ (f x : ℝ))) = 0 := by
    refine List.countP_eq_zero.2 fun a ha => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_drop] at hi
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h
    have h5 : f a ≤ f y := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [← h2, ← h4]; rfl
      · have := List.pairwise_iff_getElem.1 hp N (N + i) h3 h1 (by omega)
        rw [h2, h4, decide_eq_true_eq] at this; exact this
    have h6 : (f a : ℝ) ≤ f y := by exact_mod_cast h5
    simp only [decide_eq_true_eq]; linarith
  rw [h1, Nat.add_zero]
  exact List.countP_le_length.trans (by simp)

/-- Different positions with large entries. -/
theorem card_count {A : Type*} (p : A → Bool) : ∀ (L : List A) (I : Finset ℕ), (∀ i ∈ I, ∃ a, L[i]? = some a ∧ p a = true) → I.card ≤ L.countP p := by
  intro L
  induction L with
  | nil =>
    intro I h
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i hi => by obtain ⟨a, ha, -⟩ := h i hi; simp at ha)]; exact Nat.zero_le _
  | cons b L ih =>
    intro I h
    let I' := (I.erase 0).image Nat.pred
    have h1 : I'.card = (I.erase 0).card := Finset.card_image_of_injOn fun i hi j hj hij => by
      have := (Finset.mem_erase.1 hi).1; have := (Finset.mem_erase.1 hj).1
      simp only [Nat.pred_eq_sub_one] at hij; omega
    have h2 := ih I' fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hj
      obtain ⟨a, ha, hp⟩ := h j h4
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3
      exact ⟨a, by simpa using ha, hp⟩
    rw [h1] at h2
    rw [List.countP_cons]
    by_cases h0 : 0 ∈ I
    · obtain ⟨a, ha, hp⟩ := h 0 h0
      obtain rfl : b = a := by simpa using ha
      rw [ite_eq_left hp, ← Finset.card_erase_add_one h0]; omega
    · rw [Finset.erase_eq_of_notMem h0] at h2; omega

variable {k : ℕ → ℕ} {q : ℕ → P488.Word} {v : S07.CornerPath} {σ : ℕ → ℕ → ℕ}

theorem small_steps (hk : Tendsto k atTop atTop) (hv : Ends v) (hN : P1233.NearWords k q v)
    (hσ : ∀ m t a, S07.jumpEnumeration v m = some (t, a) → ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (q n).1 (q n).2 (σ m n) v t a)
    (hR : v ∈ P660.RankSet)
    (hC : ∀ N, ∀ M : ℝ, S07.jumpSize v (S48.bySize v N) < M → ∀ᶠ n in atTop, (q n).2.countP (fun a => decide (M * k n ≤ (a.child : ℝ))) ≤ N)
    {δ : ℝ} (hδ : 0 < δ) : ∃ S : Finset ℕ, (∀ m ∈ S, (S07.jumpEnumeration v m).isSome) ∧
      (∀ᶠ n in atTop, ∀ u a, (q n).2[u]? = some a → (∀ m ∈ S, σ m n ≠ u) → (a.child : ℝ) < δ * k n) ∧
      ∀ h : ℝ≥0, (h : ℝ≥0∞) < v.1 → ∀ᶠ n in atTop, ∀ u a, (q n).2[u]? = some a → stepTime (k n) u ≤ h → (∀ m ∈ S, σ m n ≠ u) →
        |(a.increment : ℝ)| < δ * k n := by
  have hen := (P142.isJumpEnumeration.2 v).1
  have hr := fun i => (P910.bySize_rank hv.2.1 hR i).1
  have hf := fun i => (P910.bySize_rank hv.2.1 hR i).2
  have hF := P1230.large_finite hv.2.1 (half_pos hδ)
  have hmem : ∀ m, m ∈ hF.toFinset ↔ (S07.jumpEnumeration v m).isSome ∧ δ / 2 ≤ S07.jumpSize v m := fun m => hF.mem_toFinset
  refine ⟨hF.toFinset, fun m hm => ((hmem m).1 hm).1, ?_, fun h hh => ?_⟩
  · set N := hF.toFinset.card with hNd
    -- the size of rank `N` is below `δ / 2`
    have h1 : S07.jumpSize v (S48.bySize v N) < δ / 2 := by
      by_contra hc
      have h2 : insert (S48.bySize v N) {m | S07.jumpSize v (S48.bySize v N) < S07.jumpSize v m} ⊆ (hF.toFinset : Set ℕ) := by
        rintro m (rfl | hm)
        · exact (hmem _).2 ⟨hr N, not_lt.1 hc⟩
        · refine (hmem _).2 ⟨?_, (not_lt.1 hc).trans (le_of_lt hm)⟩
          by_contra h0
          have := P660.jump_zero h0
          have h3 := P660.jump_pos (hr N)
          have hm : S07.jumpSize v (S48.bySize v N) < S07.jumpSize v m := hm
          linarith
      have h3 := Set.ncard_le_ncard h2 hF.toFinset.finite_toSet
      have h4 : S48.bySize v N ∉ {m | S07.jumpSize v (S48.bySize v N) < S07.jumpSize v m} := fun h => lt_irrefl (S07.jumpSize v (S48.bySize v N)) h
      rw [Set.ncard_insert_of_notMem h4
        (hF.toFinset.finite_toSet.subset ((subset_insert _ _).trans h2)), hf N, Set.ncard_coe_finset] at h3
      omega
    obtain ⟨M, hM1, hM2⟩ := exists_between h1
    have hinj : ∀ᶠ n in atTop, ∀ m ∈ hF.toFinset, ∀ m' ∈ hF.toFinset, m ≠ m' → σ m n ≠ σ m' n := by
      refine (eventually_all_finset _).2 fun m hm => (eventually_all_finset _).2 fun m' hm' => ?_
      by_cases hne : m = m'
      · exact .of_forall fun _ h => absurd hne h
      obtain ⟨⟨t, a⟩, hj⟩ := Option.isSome_iff_exists.1 ((hmem m).1 hm).1
      obtain ⟨⟨t', a'⟩, hj'⟩ := Option.isSome_iff_exists.1 ((hmem m').1 hm').1
      by_cases ht : t = t'
      · subst ht
        filter_upwards [hσ m _ _ hj 1 one_pos, hσ m' _ _ hj' 1 one_pos] with n g1 g2 _ he
        obtain ⟨s, c, e1, -, e2, -⟩ := g1
        obtain ⟨s', c', e1', -, e2', -⟩ := g2
        rw [he, e1'] at e1
        obtain rfl := Option.some.inj e1
        obtain rfl := e2.symm.trans e2'
        exact hne ((P142.isJumpEnumeration.2 v).2 _ _ _ hj hj')
      · have hd : 0 < |(t : ℝ) - t'| / 2 := by
          have : (t : ℝ) - t' ≠ 0 := sub_ne_zero.2 fun h => ht (NNReal.coe_injective h)
          positivity
        filter_upwards [hσ m _ _ hj _ hd, hσ m' _ _ hj' _ hd] with n g1 g2 _ he
        obtain ⟨s, c, -, -, -, -, e1, -⟩ := g1
        obtain ⟨s', c', -, -, -, -, e2, -⟩ := g2
        rw [he] at e1
        have := abs_sub_le (t : ℝ) (stepTime (k n) (σ m' n)) t'
        rw [abs_sub_comm (t : ℝ) (stepTime _ _)] at this
        linarith
    have hbig : ∀ᶠ n in atTop, ∀ m ∈ hF.toFinset, ∃ a, (q n).2[σ m n]? = some a ∧ M * k n ≤ (a.child : ℝ) := by
      refine (eventually_all_finset _).2 fun m hm => ?_
      obtain ⟨⟨t, a⟩, hj⟩ := Option.isSome_iff_exists.1 ((hmem m).1 hm).1
      filter_upwards [hσ m _ _ hj (δ / 2 - M) (by linarith), hk.eventually_gt_atTop 0] with n g1 g2
      obtain ⟨s, c, e1, -, -, -, -, -, e2, -⟩ := g1
      refine ⟨s, e1, ?_⟩
      have h2 := ((hmem m).1 hm).2
      rw [P660.jumpSize_eq hj] at h2
      have h3 := (abs_lt.1 e2).1
      have hk0 : (0 : ℝ) < k n := by exact_mod_cast g2
      rw [← le_div_iff₀ hk0]
      dsimp only at h2
      linarith
    filter_upwards [hinj, hbig, hC N M hM1, hk.eventually_gt_atTop 0] with n g1 g2 g3 g4 u a hu hne
    by_contra hc
    have hk0 : (0 : ℝ) < k n := by exact_mod_cast g4
    have h2 := card_count (fun a : Step => decide (M * k n ≤ (a.child : ℝ))) (q n).2 (insert u (hF.toFinset.image fun m => σ m n)) fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨a, hu, decide_eq_true ((by nlinarith : M * k n ≤ δ * k n).trans (not_lt.1 hc))⟩
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨a, h3, h4⟩ := g2 m hm
        exact ⟨a, h3, decide_eq_true h4⟩
    rw [Finset.card_insert_of_notMem (fun h => by obtain ⟨m, hm, e⟩ := Finset.mem_image.1 h; exact hne m hm e),
      Finset.card_image_of_injOn (fun m hm m' hm' e => by by_contra h; exact g1 m hm m' hm' h e)] at h2
    omega
  · let s : ℝ≥0 × S07.Side → ℕ → ℕ := fun j n => if h : ∃ m, S07.jumpEnumeration v m = some j then σ h.choose n else 0
    have hs : ∀ j, S07.IsJump v j → ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (q n).1 (q n).2 (s j n) v j.1 j.2 := by
      intro j hj ε hε
      have h := (hen j).1 hj
      simp only [s, dite_eq_left h]
      exact hσ _ _ _ h.choose_spec ε hε
    obtain ⟨H, h3, h4, -⟩ := exists_right hh univ_mem
    filter_upwards [early_large (hk.eventually_gt_atTop 1) (P1233.preterminal hN hv) hs h3 h4 (half_pos hδ), hk.eventually_gt_atTop 0] with n g1 g2 u a hu ht hne
    by_contra hc
    have hk0 : (0 : ℝ) < k n := by exact_mod_cast g2
    obtain ⟨j, hj, h5, h6⟩ := g1 u a hu ht (by nlinarith [not_lt.1 hc])
    have h := (hen j).1 hj
    simp only [s, dite_eq_left h] at h6
    exact hne h.choose ((hmem _).2 ⟨by rw [h.choose_spec]; rfl, by rw [P660.jumpSize_eq h.choose_spec]; exact h5⟩) h6

end CriticalFK.P2064
