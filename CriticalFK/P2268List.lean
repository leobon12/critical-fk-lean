import CriticalFK.P2204Shape
import CriticalFK.P2264Tap
import CriticalFK.P2263Broad
import CriticalFK.P2254End

/-! P2268, part 1, lists only. A branch between a source F and a consumer G whose common slots with a number b > 0 lie in long arcs (`AllLong`): it ends with an arc, or it is the slot 0 of the consumer (`branch`).
In the second case it ends with an arc too if the arcs of G reach the slot 0 there (`Tap`); if those of another list G' do so, an arc of G' touches (`lead_lists`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2268
open I01 P965 P1645 P1647 P2181
open P2204 (Arc num lastOf)
open P2264 (Tap Sl)
open P2263 (AllLong)

variable {P : ℕ → ℝ} {F G G' : ℕ → List (ℕ × ℕ)} {σ : Bool}

/-- Common slots with one shift at all positions strictly between α and β. -/
theorem arc_of (hF : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2) (hG : ∀ᶠ j in atTop, (G j).Pairwise fun a b => a.2 < b.2) {w : ℕ → ℤ} {α β : ℝ} (h0 : 0 ≤ α) (h1 : α < β)
    (H : ∀ α' β', α < α' → β' < β → ∀ᶠ j in atTop, ∀ n : ℕ, α' * P j ≤ n → (n : ℝ) ≤ β' * P j → ∃ b, Hit (F j) (G j) n b ∧ val σ n b = w j) : Arc P F G σ w α β := by
  refine ⟨h0, h1, fun α' β' a1 _ a3 => ?_⟩
  filter_upwards [H α' β' a1 a3, hF, hG] with j k kF kG
  refine ⟨fun n n1 n2 => ?_, fun b hb n n1 n2 hv => ?_⟩
  · obtain ⟨b, ⟨v, e1, e2⟩, e3⟩ := k n n1 n2
    refine ⟨⟨_, e1, rfl⟩, fun a ha he => ⟨_, e2, ?_, e3⟩⟩
    rw [← same_place kF e1 ha he.symm]
  · obtain ⟨b', ⟨v, e1, e2⟩, e3⟩ := k n n1 n2
    have e4 : b.2 = b' := by unfold P2181.val at e3; omega
    rw [same_place kG hb e2 e4]
    exact ⟨_, e1, rfl, rfl⟩

/-- A run of slots which ends at y, of a length of the order of the scale. -/
theorem arc_down (hP : Tendsto P atTop atTop) (hF : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2) (hG : ∀ᶠ j in atTop, (G j).Pairwise fun a b => a.2 < b.2) {w : ℕ → ℤ} {y : ℕ → ℕ} {ω δ : ℝ}
    (hy : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 ω)) (h0 : 0 < ω) (hδ : 0 < δ) (H : ∀ᶠ j in atTop, ∀ n : ℕ, (y j : ℝ) - δ * P j ≤ n → n ≤ y j → ∃ b, Hit (F j) (G j) n b ∧ val σ n b = w j) :
    ∃ α, Arc P F G σ w α ω := by
  refine ⟨max 0 (ω - δ / 2), (arc_of hF hG (le_max_left _ _) (max_lt h0 (by linarith)) fun α' β' a1 a2 => ?_)⟩
  have a1 := (max_lt_iff.1 a1).2
  filter_upwards [H, hP.eventually_gt_atTop 0, hy.eventually_const_lt a2, hy.eventually_lt_const (show ω < ω + δ / 2 by linarith)] with j k p k1 k2 n n1 n2
  rw [lt_div_iff₀ p] at k1
  rw [div_lt_iff₀ p] at k2
  refine k n ?_ (by exact_mod_cast (n2.trans k1.le))
  have := mul_lt_mul_of_pos_right a1 p
  nlinarith

/-- A run of slots which begins at y. -/
theorem arc_up (hP : Tendsto P atTop atTop) (hF : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2) (hG : ∀ᶠ j in atTop, (G j).Pairwise fun a b => a.2 < b.2) {w : ℕ → ℤ} {y : ℕ → ℕ} {ω δ : ℝ}
    (hy : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 ω)) (hδ : 0 < δ) (H : ∀ᶠ j in atTop, ∀ n : ℕ, y j ≤ n → (n : ℝ) ≤ y j + δ * P j → ∃ b, Hit (F j) (G j) n b ∧ val σ n b = w j) :
    Arc P F G σ w ω (ω + δ / 2) := by
  have h0 : 0 ≤ ω := ge_of_tendsto hy ((hP.eventually_ge_atTop 0).mono fun j hj => by positivity)
  refine arc_of hF hG h0 (by linarith) fun α' β' a1 a2 => ?_
  filter_upwards [H, hP.eventually_gt_atTop 0, hy.eventually_lt_const a1, hy.eventually_const_lt (show ω - δ / 2 < ω by linarith)] with j k p k1 k2 n n1 n2
  rw [lt_div_iff₀ p] at k2
  rw [div_lt_iff₀ p] at k1
  refine k n (by exact_mod_cast (k1.le.trans n1)) ?_
  have := mul_lt_mul_of_pos_right a2 p
  nlinarith

/-- Either a long run decides the orientation, or the number 0 is the only common number. -/
theorem turn {N : ℕ} {lo hi c : Fin N → ℕ → ℤ} {l r o : Fin N → ℝ} (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (hF : Full P F) (B : Broad P F G) :
    (∀ᶠ j in atTop, transportReversed (F j) (G j) = σ) ∨ ∀ᶠ j in atTop, ∀ d b, Hit (F j) (G j) d b → b = 0 := by
  by_cases H : ∀ i, (∀ᶠ j in atTop, c i j + sg σ * lo i j ≤ 0) ∧ ∀ᶠ j in atTop, c i j + sg σ * (hi i j - 1) ≤ 0
  · right
    filter_upwards [eventually_all.2 fun i => (H i).1, eventually_all.2 fun i => (H i).2, R.hit] with j a1 a2 a3 d b hd
    obtain ⟨i, k1, k2, k3⟩ := (a3 d b).1 hd
    have a1 := a1 i
    have a2 := a2 i
    rcases sg_cases σ with e | e <;> rw [e] at a1 a2 k3 <;> omega
  · left
    obtain ⟨i, hi'⟩ := not_forall.1 H
    have go : ∀ e : ℕ → ℤ, (∀ᶠ j in atTop, lo i j ≤ e j ∧ e j < hi i j) → (∃ φ, Tendsto (fun j => (e j : ℝ) / P j) atTop (𝓝 φ)) → (∃ᶠ j in atTop, 0 < c i j + sg σ * e j) →
        ∀ᶠ j in atTop, transportReversed (F j) (G j) = σ := by
      rintro e h1 ⟨φ, h2⟩ h3
      have e0 : ∀ᶠ j in atTop, (((e j).toNat : ℕ) : ℤ) = e j := by filter_upwards [h1, R.alive] with j a b; have := b i; omega
      have b0 : ∀ᶠ j in atTop, (((c i j + sg σ * e j).toNat : ℕ) : ℤ) = c i j + sg σ * e j := by
        filter_upwards [h1, R.nat] with j a b; exact Int.toNat_of_nonneg (b i _ a.1 a.2)
      have V := B (fun j => (e j).toNat) (fun j => (c i j + sg σ * e j).toNat) φ (o i + sg σ * φ) ((h3.and_eventually (h1.and (R.hit.and (e0.and b0)))).mono fun j ⟨a, a1, a2, a3, a4⟩ =>
          ⟨(a2 _ _).2 ⟨i, by omega, by omega, by rw [a4, a3]⟩, by omega⟩)
        (h2.congr' (e0.mono fun j hj => by
          have : (((e j).toNat : ℕ) : ℝ) = (e j : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hj
          dsimp only; rw [this])) (((R.lim_c i).add (h2.const_mul (sg σ : ℝ))).congr' (b0.mono fun j hj => by
          have : (((c i j + sg σ * e j).toNat : ℕ) : ℝ) = ((c i j + sg σ * e j : ℤ) : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hj
          dsimp only; rw [this]; push_cast; ring))
      obtain ⟨σ', o', ψ, k, -⟩ := V 1 one_pos
      exact (turned_of R hP hF k).2.2
    rcases not_and_or.1 hi' with h | h
    · exact go _ (R.alive.mono fun j hj => ⟨le_rfl, (hj i).2⟩) ⟨_, R.lim_lo i⟩ ((not_eventually.1 h).mono fun j hj => by omega)
    · refine go (fun j => hi i j - 1) (R.alive.mono fun j hj => ⟨by have := (hj i).2; omega, by omega⟩) ⟨r i, ?_⟩ ((not_eventually.1 h).mono fun j hj => by omega)
      have := (R.lim_hi i).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)
      rw [sub_zero] at this
      exact this.congr fun j => by push_cast; ring

/-- What is known of a source and of a consumer. -/
structure Pair (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) : Prop where
  runs : P2181.Runs P F G
  full : Full P F
  long : AllLong P F G
  sort : ∀ᶠ j in atTop, (G j).Pairwise fun a b => a.2 < b.2
  uniq : ∀ᶠ j in atTop, P1647.One (F j)

theorem Pair.sorted (H : Pair P F G) : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2 := by
  obtain ⟨K, -, -, σ, -, h, -⟩ := H.runs; exact h

theorem Pair.shape (H : Pair P F G) {τ : Bool} (h : ∃ K : (ℕ → ℤ) → Prop, Cls K ∧ (∀ y, K y → Tame P y) ∧ Arcs3 K (sg τ) fun j => Meet (F j) (G j)) : P2180.Shape P F G τ := by
  obtain ⟨K, C, ht, h⟩ := h
  obtain ⟨-, -, -, -, -, -, h1, -⟩ := H.runs
  refine ⟨?_, ?_, K, C, ht, h.congr (.of_forall fun j d b => ?_)⟩
  · filter_upwards [H.sorted, h1] with j a1 a2 d b b' ⟨v, e1, e2⟩ ⟨v', e3, e4⟩
    obtain rfl : v = v' := congrArg Prod.fst (same_place a1 e1 e3 rfl)
    exact a2 _ _ _ e2 e4
  · filter_upwards [H.sort, H.uniq] with j a1 a2 d d' b ⟨v, e1, e2⟩ ⟨v', e3, e4⟩
    obtain rfl : v = v' := congrArg Prod.fst (same_place a1 e2 e4 rfl)
    exact a2 _ _ _ e1 e3
  · constructor
    · rintro ⟨v, d', b', e1, e2, e3, e4⟩; exact ⟨d', b', ⟨v, e1, e2⟩, e3, e4⟩
    · rintro ⟨d', b', ⟨v, e1, e2⟩, e3, e4⟩; exact ⟨v, d', b', e1, e2, e3, e4⟩

/-- A long run to the last slot of a branch is an arc up to this slot. -/
theorem long_last (H : Pair P F G) (hP : Tendsto P atTop atTop) {y b : ℕ → ℕ} {ω : ℝ} (hy : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 ω)) (hl : ∀ᶠ j in atTop, Last (F j) (G j) σ (y j) (b j))
    (L : P2180.LongRun P F G σ y b) {w : ℕ → ℤ} (hw : ∀ᶠ j in atTop, val σ (y j) (b j) = w j) : ∃ α, Arc P F G σ w α ω := by
  obtain ⟨δ, h0, h1⟩ := L
  have h2 : ∀ᶠ j in atTop, 2 ≤ δ * P j := (hP.const_mul_atTop h0).eventually_ge_atTop 2
  have run : ∀ᶠ j in atTop, δ / 2 * P j ≤ y j ∧ ∀ n : ℕ, (y j : ℝ) - δ / 2 * P j ≤ n → n ≤ y j → ∃ b, Hit (F j) (G j) n b ∧ val σ n b = w j := by
    filter_upwards [h1, h2, hl, hw] with j ⟨lo, hi, k1, k2, k3, k4⟩ k5 k6 k7
    have k8 : hi = y j + 1 := by
      by_contra hne
      obtain ⟨f, e1, e2⟩ := k4 (y j + 1) (by omega) (by omega)
      have := k6.2 _ f e1 (by
        unfold P2181.val
        have e3 : P2180.sg σ = P2181.sg σ := rfl
        rw [e3] at e2
        push_cast at e2 ⊢
        rw [e2]; ring)
      omega
    subst k8
    push_cast at k3
    have lo0 : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
    refine ⟨by linarith, fun n n1 n2 => ?_⟩
    obtain ⟨f, e1, e2⟩ := k4 n (by have : (lo : ℝ) ≤ n := by linarith
                                   exact_mod_cast this) (by omega)
    refine ⟨f, e1, ?_⟩
    rw [← k7]
    unfold P2181.val
    have e3 : P2180.sg σ = P2181.sg σ := rfl
    rw [e2, e3]; ring
  have hω : 0 < ω := (half_pos h0).trans_le (ge_of_tendsto hy (by
    filter_upwards [run, hP.eventually_gt_atTop 0] with j a p; exact (le_div_iff₀ p).2 a.1))
  exact arc_down hP H.sorted H.sort hy hω (half_pos h0) (run.mono fun j a => a.2)

theorem Pair.lists (H : Pair P F G) (hP : Tendsto P atTop atTop) : ∃ (τ : Bool) (K : (ℕ → ℤ) → Prop) (N : ℕ) (lo hi c : Fin N → ℕ → ℤ) (l r o : Fin N → ℝ), Cls K ∧ Listed P F G τ lo hi c l r o ∧
    (∀ i, K (lo i) ∧ K (hi i) ∧ K (c i)) ∧ P2180.Shape P F G τ := by
  obtain ⟨K, C, ht, τ, hτ, h1, h2, h3⟩ := H.runs
  obtain ⟨τ, rfl⟩ : ∃ τ', sg τ' = τ := by rcases hτ with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  obtain ⟨N, lo, hi, c, l, r, o, R, hK⟩ := P2204.listed hP C ht h1 h2 h3
  exact ⟨τ, K, N, lo, hi, c, l, r, o, C, R, hK, H.shape ⟨K, C, ht, h3⟩⟩

/-- **The end of a branch**: it is the slot 0 of the consumer, or the end of an arc; every long run through the end has the orientation of the branch. -/
theorem branch (H : Pair P F G) (hP : Tendsto P atTop atTop) {k : ℕ} (hk : ∀ᶠ j in atTop, k < (transportValues (F j) (G j) σ).length) (hσ : ∀ᶠ j in atTop, transportReversed (F j) (G j) = σ)
    {ω : ℝ} (hω : Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k j) : ℝ) / P j) atTop (𝓝 ω)) :
    (∃ α, Arc P F G σ (num F G σ k) α ω) ∨ ∃ y : ℕ → ℕ, (∀ᶠ j in atTop, Last (F j) (G j) σ (y j) 0 ∧ val σ (y j) 0 = num F G σ k j) ∧ Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 ω) := by
  obtain ⟨τ, K, N, lo, hi, c, l, r, o, C, R, hK, hs⟩ := H.lists hP
  have key : ∀ᶠ j in atTop, ∃ d b, Last (F j) (G j) σ d b ∧ val σ d b = num F G σ k j ∧ lastOf (F j) (G j) σ (num F G σ k j) = d := by
    filter_upwards [hk, H.sorted] with j k1 k2
    have k3 : num F G σ k j ∈ transportValues (F j) (G j) σ := by
      rw [num, List.getElem?_eq_getElem k1]; exact List.getElem_mem k1
    obtain ⟨d, b, k4, k5⟩ := mem_values.1 k3
    have fin : ∀ d' b', Hit (F j) (G j) d' b' → d' ≤ ((F j).map Prod.snd).foldr max 0 := fun d' b' ⟨v, e1, _⟩ => by
      have : ∀ l : List ℕ, d' ∈ l → d' ≤ l.foldr max 0 := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          intro h; simp only [List.foldr_cons, le_max_iff]
          rcases List.mem_cons.1 h with rfl | h
          · exact .inl le_rfl
          · exact .inr (ih h)
      exact this _ (List.mem_map.2 ⟨_, e1, rfl⟩)
    let Q : ℕ → Prop := fun d' => ∃ b', Hit (F j) (G j) d' b' ∧ val σ d' b' = num F G σ k j
    have q1 := Nat.findGreatest_spec (P := Q) (fin d b k4) ⟨b, k4, k5.symm⟩
    obtain ⟨b', q2, q3⟩ := q1
    have q4 : Last (F j) (G j) σ (Nat.findGreatest Q (((F j).map Prod.snd).foldr max 0)) b' := ⟨q2, fun d'' b'' e1 e2 => Nat.le_findGreatest (fin _ _ e1) ⟨b'', e1, e2.trans q3⟩⟩
    exact ⟨_, b', q4, q3, by rw [← q3]; exact P2204.lastOf_eq q4⟩
  obtain ⟨y, hy⟩ := key.choice
  obtain ⟨b, hy⟩ := hy.choice
  have ly : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 ω) := hω.congr' (hy.mono fun j a => by dsimp only; rw [a.2.2])
  have zero : (∀ᶠ j in atTop, b j = 0) → ∃ y : ℕ → ℕ, (∀ᶠ j in atTop, Last (F j) (G j) σ (y j) 0 ∧ val σ (y j) 0 = num F G σ k j) ∧ Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 ω) := fun h =>
    ⟨y, by filter_upwards [h, hy] with j a1 a2; rw [a1] at a2; exact ⟨a2.1, a2.2.1⟩, ly⟩
  rcases turn R hP H.full (P2263.broad_of hP H.runs H.full H.long) with h | h
  swap
  · exact .inr (zero (by filter_upwards [h, hy] with j a1 a2; exact a1 _ _ a2.1.1))
  obtain ⟨j, e1, e2⟩ := (h.and hσ).exists
  obtain rfl : σ = τ := e2.symm.trans e1
  obtain ⟨g, hg⟩ := R.list
  have hkg : k < g.length := by obtain ⟨j, a1, a2⟩ := (hk.and hg).exists; rwa [a2, List.length_map] at a1
  obtain ⟨y', z', k1, -, k2⟩ := P2204.ends R C hK g[k]
  have e : ∀ᶠ j in atTop, y' j = y j ∧ (b j : ℤ) = c g[k] j + sg σ * y' j := by
    filter_upwards [hg, k2, hy] with j a1 a0 a4
    obtain ⟨-, -, ⟨b', a2, a3⟩, -⟩ := a0
    have a5 : num F G σ k j = c g[k] j := by simp [num, a1, hkg]
    have a6 : y' j = y j := le_antisymm (a4.1.2 _ _ a2.1 (by rw [a3, a4.2.1, a5])) (a2.2 _ _ a4.1.1 (by rw [a3, a4.2.1, a5]))
    refine ⟨a6, ?_⟩
    have := a4.2.1
    rw [a5] at this
    unfold P2181.val at this
    rw [a6]; omega
  have kb : K fun j => (b j : ℤ) := by
    refine C.congr (y := fun j => c g[k] j + sg σ * y' j) ?_ (e.mono fun j hj => hj.2.symm)
    rcases sg_cases σ with h | h <;> rw [h]
    · exact C.congr (C.add (hK g[k]).2.2 k1) (.of_forall fun j => by ring)
    · exact C.congr (C.sub (hK g[k]).2.2 k1) (.of_forall fun j => by ring)
  rcases C.le kb (C.const 0) with h0 | h0
  · exact .inr (zero (h0.mono fun j hj => by omega))
  · left
    have N0 := P2254.AllLong.noShort hP (show P2254.AllLong P F G from H.long) hs
    exact long_last H hP ly (hy.mono fun j a => a.1) (N0 y b (by filter_upwards [hy, h0] with j a1 a2; exact ⟨a1.1.1, by exact_mod_cast a2⟩)) (hy.mono fun j a => a.2.1)

/-- The run which reaches the slot 0 of the consumer. -/
theorem tap_run (hP : Tendsto P atTop atTop) (T : Tap P (Sl F G)) {y : ℕ → ℕ} (hy : ∀ᶠ j in atTop, Hit (F j) (G j) (y j) 0) :
    ∃ (τ : Bool) (δ : ℝ), 0 < δ ∧ ∀ᶠ j in atTop, ∀ b : ℕ, (b : ℝ) ≤ δ * P j → ∃ d : ℕ, (d : ℤ) = y j + sg τ * b ∧ Hit (F j) (G j) d b := by
  obtain ⟨δ, h0, h | ⟨τ, D, -, hτ, -, h⟩⟩ := T
  · obtain ⟨j, a, b, c⟩ := (h.and (hy.and (hP.eventually_ge_atTop 0))).exists
    exact (a 0 (y j) le_rfl (by push_cast; positivity) ⟨y j, 0, rfl, rfl, b⟩).elim
  · obtain ⟨τ, rfl⟩ : ∃ τ', sg τ' = τ := by rcases hτ with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    refine ⟨τ, δ, h0, ?_⟩
    filter_upwards [h, hy, hP.eventually_ge_atTop 0] with j a b c n hn
    have e : (y j : ℤ) = D j + sg τ * 0 := (a 0 (y j) le_rfl (by push_cast; positivity)).1 ⟨y j, 0, rfl, rfl, b⟩
    obtain ⟨d, b', e1, e2, e3⟩ := (a n (D j + sg τ * n) (by positivity) (by exact_mod_cast hn)).2 rfl
    obtain rfl : b' = n := by exact_mod_cast e2
    exact ⟨d, by rw [e1, e]; ring, e3⟩

/-- **Single labels.** If a branch does not end with an arc, it is the slot 0 of the consumer, and the arc of the other list G' touches it. -/
theorem lead_lists (H : Pair P F G) (hP : Tendsto P atTop atTop) {k : ℕ} (hk : ∀ᶠ j in atTop, k < (transportValues (F j) (G j) σ).length) (hσ : ∀ᶠ j in atTop, transportReversed (F j) (G j) = σ)
    {ω : ℝ} (hω : Tendsto (fun j => (lastOf (F j) (G j) σ (num F G σ k j) : ℝ) / P j) atTop (𝓝 ω)) (hn : ¬ ∃ α, Arc P F G σ (num F G σ k) α ω)
    (hG' : ∀ᶠ j in atTop, (G' j).Pairwise fun a b => a.2 < b.2) (T : Tap P (Sl F G) ∨ Tap P (Sl F G') ∧ ∀ᶠ j in atTop, ∀ d, Hit (F j) (G j) d 0 → Hit (F j) (G' j) d 0) :
    Tendsto (fun j => (num F G σ k j : ℝ) / P j) atTop (𝓝 (-((sg σ : ℝ) * ω))) ∧ ∃ (τ : Bool) (w : ℕ → ℤ) (v α β : ℝ), Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 v) ∧ Arc P F G' τ w α β ∧
      α ≤ ω ∧ ω ≤ β ∧ v + (sg τ : ℝ) * ω = 0 := by
  obtain ⟨y, h1, h2⟩ := (branch H hP hk hσ hω).resolve_left hn
  have sh : ∀ τ : Bool, Tendsto (fun j => ((-(sg τ * y j) : ℤ) : ℝ) / P j) atTop (𝓝 (-((sg τ : ℝ) * ω))) := fun τ =>
    (h2.const_mul (sg τ : ℝ)).neg.congr fun j => by push_cast; ring
  refine ⟨(sh σ).congr' (h1.mono fun j a => by dsimp only; rw [← a.2]; unfold P2181.val; push_cast; ring), ?_⟩
  rcases T with T | ⟨T, e⟩
  · exfalso
    obtain ⟨τ, δ, h0, h3⟩ := tap_run hP T (h1.mono fun j a => a.1.1)
    have L : P2180.LongRun P F G τ y fun _ => 0 := by
      refine ⟨δ, h0, ?_⟩
      filter_upwards [h3, hP.eventually_ge_atTop 0] with j a p
      have p' : 0 ≤ δ * P j := by positivity
      have f1 := Nat.floor_le p'
      have f2 := Nat.lt_floor_add_one (δ * P j)
      obtain ⟨d, d1, -⟩ := a ⌊δ * P j⌋₊ f1
      have run : ∀ e b : ℕ, (e : ℤ) = y j + sg τ * b → b ≤ ⌊δ * P j⌋₊ → ∃ f, P2180.Con (F j) (G j) e f ∧ (f : ℤ) = ((0 : ℕ) : ℤ) + P2180.sg τ * ((e : ℤ) - y j) := fun e b he hb => by
        obtain ⟨d', d2, d3⟩ := a b ((Nat.cast_le.2 hb).trans f1)
        obtain rfl : d' = e := by omega
        refine ⟨b, d3, ?_⟩
        have e3 : P2180.sg τ = P2181.sg τ := rfl
        rw [e3, he]
        rcases sg_cases τ with h | h <;> rw [h] <;> push_cast <;> ring
      rcases sg_cases τ with h | h <;> simp only [h] at d1 run
      · refine ⟨y j, y j + ⌊δ * P j⌋₊ + 1, le_rfl, by omega, by push_cast; linarith, fun e e1 e2 => run e (e - y j) (by omega) (by omega)⟩
      · refine ⟨d, y j + 1, by omega, by omega, ?_, fun e e1 e2 => run e (y j - e) (by omega) (by omega)⟩
        have : (d : ℝ) = y j + -1 * (⌊δ * P j⌋₊ : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) d1
        push_cast; linarith
    obtain ⟨τ', K, N, lo, hi, c, l, r, o, C, R, hK, hs⟩ := H.lists hP
    obtain rfl := P2254.one_way hP hs L
    have r1 : ∀ᶠ j in atTop, transportReversed (F j) (G j) = τ := by
      refine (turn R hP H.full (P2263.broad_of hP H.runs H.full H.long)).resolve_right fun h => ?_
      obtain ⟨j, a, b, c⟩ := (h.and (h3.and ((hP.const_mul_atTop h0).eventually_ge_atTop 1))).exists
      obtain ⟨d, -, d2⟩ := b 1 (by exact_mod_cast c)
      exact one_ne_zero (a _ _ d2)
    obtain ⟨j, e1, e2⟩ := (r1.and hσ).exists
    obtain rfl : σ = τ := e2.symm.trans e1
    exact hn (long_last H hP h2 (h1.mono fun j a => a.1) L (h1.mono fun j a => a.2))
  · obtain ⟨τ, δ, h0, h3⟩ := tap_run hP T (by filter_upwards [h1, e] with j a b; exact b _ a.1.1)
    have sm : ∀ᶠ j in atTop, ∀ n : ℕ, |(n : ℝ) - y j| ≤ δ * P j → 0 ≤ sg τ * ((n : ℤ) - y j) → ∃ b, Hit (F j) (G' j) n b ∧ val τ n b = -(sg τ * y j) := by
      filter_upwards [h3] with j a n n1 n2
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le n2
      have k1 : (b : ℝ) ≤ δ * P j := by
        have : (b : ℝ) = (sg τ : ℝ) * (n - y j) := by exact_mod_cast (congrArg (Int.cast (R := ℝ)) hb).symm
        rw [this]
        rw [abs_le] at n1
        rcases sg_cases τ with h | h <;> rw [h] <;> push_cast <;> linarith
      obtain ⟨d, d1, d2⟩ := a b k1
      have : (d : ℤ) = n := by
        rw [d1]; rcases sg_cases τ with h | h <;> rw [h] at hb ⊢ <;> omega
      obtain rfl : d = n := by exact_mod_cast this
      refine ⟨b, d2, ?_⟩
      unfold P2181.val
      rcases sg_cases τ with h | h <;> rw [h] at hb ⊢ <;> omega
    rcases sg_cases τ with h | h
    · refine ⟨τ, _, _, ω, ω + δ / 2, sh τ, arc_up hP H.sorted hG' h2 h0 ?_, le_rfl, by linarith, by ring⟩
      filter_upwards [sm] with j a n n1 n2
      have : (y j : ℝ) ≤ n := by exact_mod_cast n1
      exact a n (by rw [abs_le]; constructor <;> linarith) (by rw [h]; omega)
    · have hω : 0 < ω := h0.trans_le (ge_of_tendsto (h2.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP) |>.congr fun j => rfl |> fun h => h) (by
        filter_upwards [h3, hP.eventually_gt_atTop 0] with j a p
        have f1 := Nat.floor_le (show 0 ≤ δ * P j by positivity)
        have f2 := Nat.lt_floor_add_one (δ * P j)
        obtain ⟨d, d1, -⟩ := a _ f1
        rw [h] at d1
        have : (d : ℝ) = y j + -1 * (⌊δ * P j⌋₊ : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) d1
        have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        rw [← add_div, le_div_iff₀ p]; linarith) |>.trans_eq (add_zero ω))
      obtain ⟨α, hα⟩ := arc_down (σ := τ) (w := fun j => -(sg τ * y j)) hP H.sorted hG' h2 hω h0 (by
        filter_upwards [sm] with j a n n1 n2
        have : (n : ℝ) ≤ y j := by exact_mod_cast n2
        exact a n (by rw [abs_le]; constructor <;> linarith) (by rw [h]; omega))
      exact ⟨τ, _, _, α, ω, sh τ, hα, hα.2.1.le, le_rfl, by ring⟩

end CriticalFK.P2268
#print axioms CriticalFK.P2268.lead_lists
