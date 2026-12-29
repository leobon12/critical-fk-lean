import CriticalFK.P2181Trace

/-! P2181: the list of the branches, read from the runs: which values, in which order; the number of branches in the other orientation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2181
open I01 P965 P1645 P1647

variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)}

theorem mem_values {S T : List (ℕ × ℕ)} {σ : Bool} {z : ℤ} : z ∈ transportValues S T σ ↔ ∃ d c, Hit S T d c ∧ z = val σ d c := by
  unfold transportValues
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hz⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hb
    have h2 : b.1 = a.1 := of_decide_eq_true h2
    exact ⟨a.2, b.2, ⟨a.1, ha, h2 ▸ h1⟩, rfl⟩
  · rintro ⟨d, c, ⟨v, h1, h2⟩, rfl⟩
    exact ⟨_, h1, List.mem_map.2 ⟨(v, c), List.mem_filter.2 ⟨h2, by simp⟩, rfl⟩⟩

/-- Order: that of the last places. -/
theorem values_order {S T : List (ℕ × ℕ)} (hS : S.Pairwise fun a b => a.2 < b.2) (hT : One T) (σ : Bool) : (transportValues S T σ).Pairwise fun z z' =>
    ∃ d' c', Hit S T d' c' ∧ z' = val σ d' c' ∧ ∀ d c, Hit S T d c → z = val σ d c → d < d' := by
  have h := dedup_order (fun a => (T.filter (fun b => b.1 = a.1)).map fun b => (b.2 : ℤ) - (if σ then -1 else 1) * (a.2 : ℤ)) (by
    intro a z hz z' hz'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hz'
    obtain ⟨k1, k2⟩ := List.mem_filter.1 hb
    obtain ⟨k3, k4⟩ := List.mem_filter.1 hb'
    have k2 : b.1 = a.1 := of_decide_eq_true k2
    have k4 : b'.1 = a.1 := of_decide_eq_true k4
    rw [hT a.1 b.2 b'.2 (k2 ▸ k1) (k4 ▸ k3)]) S hS
  refine List.Pairwise.imp (fun {z z'} ⟨b, hb, h1, h2⟩ => ?_) h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
  obtain ⟨k1, k2⟩ := List.mem_filter.1 he
  have k2 : e.1 = b.1 := of_decide_eq_true k2
  refine ⟨b.2, e.2, ⟨b.1, hb, k2 ▸ k1⟩, rfl, fun d c ⟨v, h3, h4⟩ h5 => ?_⟩
  exact h2 (v, d) h3 (List.mem_map.2 ⟨(v, c), List.mem_filter.2 ⟨h4, by simp⟩, h5.symm⟩)

namespace Listed
variable {σ : Bool} {N : ℕ} {lo hi c : Fin N → ℕ → ℤ} {l r o : Fin N → ℝ}

theorem mem_iff (R : Listed P F G σ lo hi c l r o) : ∀ᶠ j in atTop, ∀ z, z ∈ transportValues (F j) (G j) σ ↔ ∃ i, z = c i j := by
  filter_upwards [R.alive, R.hit, R.nat] with j a1 a2 a3 z
  rw [mem_values]
  constructor
  · rintro ⟨d, b, h1, rfl⟩
    obtain ⟨i, -, -, h2⟩ := (a2 d b).1 h1
    exact ⟨i, by unfold val; omega⟩
  · rintro ⟨i, rfl⟩
    have h0 := a1 i
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h0.1
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a3 i (lo i j) le_rfl h0.2)
    refine ⟨d, b, (a2 d b).2 ⟨i, by omega, by omega, by rw [← hb, ← hd]⟩, ?_⟩
    unfold val; rw [← hb, ← hd]; ring

/-- **The branches are the constants of the same runs in the same order**, from some size on. -/
theorem list (R : Listed P F G σ lo hi c l r o) : ∃ g : List (Fin N), ∀ᶠ j in atTop, transportValues (F j) (G j) σ = g.map (c · j) := by
  let G' : ℕ → List (ℕ × ℕ) := fun j => if One (G j) then G j else []
  have hG' : ∀ j, One (G' j) := fun j => by
    simp only [G']; split_ifs with h
    · exact h
    · intro v b b' h; cases h
  have eG : ∀ᶠ j in atTop, G' j = G j := R.one.mono fun j hj => by simp only [G']; rw [ite_eq_left hj]
  let g : ℕ → ℕ × ℕ → List ℤ := fun j a => ((G' j).filter fun b => b.1 = a.1).map fun b => (b.2 : ℤ) - (if σ then -1 else 1) * (a.2 : ℤ)
  have hg : ∀ j a, ∀ z ∈ g j a, ∀ z' ∈ g j a, z = z' := by
    intro j a z hz z' hz'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hz'
    obtain ⟨k1, k2⟩ := List.mem_filter.1 hb
    obtain ⟨k3, k4⟩ := List.mem_filter.1 hb'
    have k2 : b.1 = a.1 := of_decide_eq_true k2
    have k4 : b'.1 = a.1 := of_decide_eq_true k4
    rw [hG' j a.1 b.2 b'.2 (k2 ▸ k1) (k4 ▸ k3)]
  obtain ⟨L, hL⟩ := values_fixed (S := F) (g := g) R.pat (by
    filter_upwards [R.hit, R.nat, R.alive, eG] with j a1 a2 a3 a4
    refine ⟨fun d z => ⟨?_, ?_⟩, fun i _ => (a3 i).1⟩
    · rintro ⟨⟨v, d'⟩, ha, rfl, hz⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      obtain ⟨k1, k2⟩ := List.mem_filter.1 hb
      have k2 : b.1 = v := of_decide_eq_true k2
      obtain ⟨i, q1, q2, q3⟩ := (a1 d' b.2).1 ⟨v, ha, by rw [a4] at k1; exact k2 ▸ k1⟩
      exact ⟨i, q1, q2, by rw [q3]; unfold sg; ring⟩
    · rintro ⟨i, q1, q2, rfl⟩
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a2 i d q1 q2)
      obtain ⟨v, h1, h2⟩ := (a1 d b).2 ⟨i, q1, q2, hb.symm⟩
      refine ⟨_, h1, rfl, List.mem_map.2 ⟨(v, b), List.mem_filter.2 ⟨a4 ▸ h2, by simp⟩, ?_⟩⟩
      have hb : c i j + sg σ * d = b := hb
      unfold sg at hb
      dsimp only; omega) R.sorted hg
  refine ⟨L, ?_⟩
  filter_upwards [hL, eG] with j h1 h2
  rw [← h1]; simp only [g, h2]; rfl

end Listed

/-- Along a long run the other orientation has many values, so the run decides the orientation. -/
theorem turned_of {σ σ' : Bool} {N : ℕ} {lo hi c : Fin N → ℕ → ℤ} {l r o : Fin N → ℝ} (R : Listed P F G σ lo hi c l r o) (hP : Tendsto P atTop atTop) (hF : Full P F)
    {a φ : ℝ} (h : Com P F G σ' a φ) : σ' = σ ∧ (∃ i, l i ≤ φ ∧ φ ≤ r i ∧ a = o i) ∧ ∀ᶠ j in atTop, transportReversed (F j) (G j) = σ := by
  obtain ⟨L, hL, α, β, h1, h2, h3, h4, v, hv, H⟩ := h
  have hp := hP.eventually_gt_atTop 0
  -- the places φP + k, k ≤ M, are in the window
  have win : ∀ M : ℕ, ∀ᶠ j in atTop, ∀ k ≤ M, Hit (F j) (G j) (⌈φ * P j⌉₊ + k) ((v j + sg σ' * ((⌈φ * P j⌉₊ + k : ℕ) : ℤ)).toNat) ∧ 0 ≤ v j + sg σ' * ((⌈φ * P j⌉₊ + k : ℕ) : ℤ) := by
    intro M
    have hφ : 0 < φ := h1.trans_lt h2
    filter_upwards [hp, H, hF.2, hL.eventually_const_lt h4, (hP.const_mul_atTop hφ).eventually_ge_atTop 1, (hP.const_mul_atTop (sub_pos.2 h3)).eventually_ge_atTop (M + 1 : ℝ)]
      with j a1 a2 ⟨a3, _⟩ a4 a5 a6 k hk
    have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
    have b1 : φ * P j ≤ ((⌈φ * P j⌉₊ + k : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil (φ * P j), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have b2 : ((⌈φ * P j⌉₊ + k : ℕ) : ℝ) ≤ β * P j := by push_cast; nlinarith [Nat.ceil_lt_add_one (show 0 ≤ φ * P j by linarith)]
    rw [lt_div_iff₀ a1] at a4
    obtain ⟨w, hw⟩ := a3 (⌈φ * P j⌉₊ + k) (by exact_mod_cast a5.trans b1) (by exact_mod_cast b2.trans_lt a4)
    obtain ⟨e, he, k1, k2⟩ := a2 _ hw (by nlinarith) b2
    have k2 : (e.2 : ℤ) - sg σ' * ((⌈φ * P j⌉₊ + k : ℕ) : ℤ) = v j := k2
    have k3 : v j + sg σ' * ((⌈φ * P j⌉₊ + k : ℕ) : ℤ) = e.2 := by omega
    rw [k3]
    refine ⟨⟨w, hw, ?_⟩, by positivity⟩
    rw [Int.toNat_natCast]
    have k1 : e.1 = w := k1
    rw [← k1]; exact he
  have hsg : ∀ {s s' : Bool} {x : ℤ}, x ≠ 0 → sg s * x = sg s' * x → s = s' := by
    intro s s' x hx h; cases s <;> cases s' <;> simp [sg] at h ⊢ <;> omega
  -- two of N+1 places stand in one run
  have e1 : σ' = σ := by
    obtain ⟨j, h5, h6⟩ := ((win N).and R.hit).exists
    have h7 : ∀ k : Fin (N + 1), ∃ i, (v j + sg σ' * ((⌈φ * P j⌉₊ + (k : ℕ) : ℕ) : ℤ)) = c i j + sg σ * ((⌈φ * P j⌉₊ + (k : ℕ) : ℕ) : ℤ) := fun k => by
      obtain ⟨h8, h9⟩ := h5 k (Nat.lt_succ_iff.1 k.2)
      obtain ⟨i, -, -, h10⟩ := (h6 _ _).1 h8
      exact ⟨i, by rw [Int.toNat_of_nonneg h9] at h10; exact h10⟩
    choose f hf using h7
    obtain ⟨k, k', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have h8 := hf k
    have h9 := hf k'
    rw [he] at h8
    have : ((k : ℕ) : ℤ) - (k' : ℕ) ≠ 0 := fun h => hne (Fin.ext (by omega))
    refine hsg this ?_
    push_cast at h8 h9
    linear_combination h8 - h9
  subst e1
  refine ⟨rfl, ?_, ?_⟩
  · have h5 := (win 0).mono fun j hj => hj 0 le_rfl
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ j in atTop, lo i j ≤ (⌈φ * P j⌉₊ : ℤ) ∧ (⌈φ * P j⌉₊ : ℤ) < hi i j ∧ v j = c i j := by
      have h6 : ∃ᶠ j in atTop, ∃ i, lo i j ≤ (⌈φ * P j⌉₊ : ℤ) ∧ (⌈φ * P j⌉₊ : ℤ) < hi i j ∧ v j = c i j := by
        refine ((h5.and R.hit).mono fun j ⟨⟨a1, a2⟩, a3⟩ => ?_).frequently
        obtain ⟨i, k1, k2, k3⟩ := (a3 _ _).1 a1
        rw [Int.toNat_of_nonneg a2] at k3
        exact ⟨i, by simpa using k1, by simpa using k2, by omega⟩
      by_contra h0
      exact h6 ((eventually_all.2 fun i => not_frequently.1 (not_exists.1 h0 i)).mono fun j hj ⟨i, hi⟩ => hj i hi)
    have lim : Tendsto (fun j => ((⌈φ * P j⌉₊ : ℕ) : ℝ) / P j) atTop (𝓝 φ) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => φ) (h := fun j => φ + 1 / P j) tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)) ?_ ?_
      · filter_upwards [hp] with j hj; rw [le_div_iff₀ hj]; exact Nat.le_ceil _
      · filter_upwards [hp] with j hj
        rw [div_le_iff₀ hj, add_mul, one_div, inv_mul_cancel₀ hj.ne']
        exact (Nat.ceil_lt_add_one (mul_nonneg (h1.trans h2.le) hj.le)).le
    refine ⟨i, ?_, ?_, ?_⟩
    · exact le_often (R.lim_lo i) lim ((hi.and_eventually hp).mono fun j ⟨⟨a1, _⟩, a2⟩ => div_le_div_of_nonneg_right (by exact_mod_cast a1) a2.le)
    · exact le_often lim (R.lim_hi i) ((hi.and_eventually hp).mono fun j ⟨⟨_, a1, _⟩, a2⟩ => div_le_div_of_nonneg_right (by exact_mod_cast a1.le) a2.le)
    · refine le_antisymm (le_often hv (R.lim_c i) (hi.mono fun j ⟨_, _, a⟩ => by rw [a])) (le_often (R.lim_c i) hv (hi.mono fun j ⟨_, _, a⟩ => by rw [a]))
  · -- many values in the other orientation
    filter_upwards [win N, R.mem_iff] with j h5 h6
    have h7 : (transportValues (F j) (G j) σ').length ≤ N := by
      have hs : transportValues (F j) (G j) σ' ⊆ (List.finRange N).map (c · j) := fun z hz => by
        obtain ⟨i, rfl⟩ := (h6 z).1 hz
        exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
      have := (List.subperm_of_subset (show (transportValues (F j) (G j) σ').Nodup from List.nodup_dedup _) hs).length_le
      rwa [List.length_map, List.length_finRange] at this
    have h8 : N + 1 ≤ (transportValues (F j) (G j) (!σ')).length := by
      let f : ℕ → ℤ := fun k => v j + 2 * sg σ' * ((⌈φ * P j⌉₊ + k : ℕ) : ℤ)
      have hs : (List.range (N + 1)).map f ⊆ transportValues (F j) (G j) (!σ') := fun z hz => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
        obtain ⟨h8, h9⟩ := h5 k (Nat.lt_succ_iff.1 (List.mem_range.1 hk))
        refine mem_values.2 ⟨_, _, h8, ?_⟩
        unfold val; rw [Int.toNat_of_nonneg h9]
        cases σ' <;> simp only [f, sg, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> ring
      have hn : ((List.range (N + 1)).map f).Nodup := by
        refine List.Nodup.map (fun k k' h => ?_) List.nodup_range
        cases σ' <;> simp only [f, sg, Bool.false_eq_true, ite_true, ite_false] at h <;> push_cast at h <;> omega
      have := (List.subperm_of_subset hn hs).length_le
      rwa [List.length_map, List.length_range] at this
    unfold transportReversed
    cases σ' <;> simp only [Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not] at h7 h8 ⊢ <;> omega

end CriticalFK.P2181
