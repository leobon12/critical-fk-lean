import CriticalFK.P2117Use

/-! P2117: the three kinds of numbered labels which slices create, as arcs: a rim read forwards (`straight`), a rim read backwards from its root (`turned`), new slots on the side of the step just after the jump (`outer`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2117
open I01 P965 P1649 P873 P2116
open P2115 (Settles World Ctx kid Cross Pass Below nested)
open P2116.Sweep (Clean)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

variable {W : World} {a n : W.ι → S12.Address} {t u : W.ι → ℕ} {N : W.ι → ℕ → ℤ → Prop}

/-- **Forwards.** -/
theorem straight (C : Ctx W) (ha : W.Cal a) {lo hi : W.ι → ℤ} (h1 : W.RP a lo) (h2 : W.RP a hi) (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ hi j ≤ rimLen (W.x j) (a j))
    (hN : ∀ᶠ j in W.F, ∀ v d, N j v d ↔ ∃ p : ℕ, Rim (W.x j) (a j) p v ∧ lo j ≤ p ∧ p < hi j ∧ d = p - lo j) : RimS W N a [] 1 := by
  refine ⟨.inl rfl, ha, .one ha, hN.mono fun j h v d h3 _ => let ⟨p, h4, _⟩ := (h v d).1 h3; ⟨p, h4⟩, fun j => - lo j, ?_⟩
  refine .one (V := fun j => - lo j) h1 h2 ⟨fun _ => 0, by simp, .of_forall fun j => by simp [rs]⟩ (C.rp_lt ha h1 h2) hb ?_
  filter_upwards [hN] with j h y d h3 h4
  constructor
  · rintro ⟨p, v, rfl, h5, h6⟩
    obtain ⟨q, h7, h8, h9, h10⟩ := (h v d).1 h6
    obtain rfl := rim_inj h5 h7
    exact ⟨h8, h9, by rw [h10]; ring⟩
  · rintro ⟨h5, h6, h7⟩
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h3
    obtain ⟨v, hv⟩ := rim_ex (x := W.x j) (n := a j) (p := p) (by exact_mod_cast h4)
    exact ⟨p, v, rfl, hv, (h v d).2 ⟨p, hv, h5, h6, by rw [h7]; push_cast; ring⟩⟩

/-- **Backwards**: the places from R - hi + 1 to R - lo; the place 0 stands for the place R. -/
theorem turned (C : Ctx W) (ha : W.Cal a) {L} (hL : BLine W (a :: L)) {lo hi : W.ι → ℤ} (h1 : W.RP a fun j => rimLen (W.x j) (a j) - lo j) (h2 : W.RP a fun j => rimLen (W.x j) (a j) - hi j)
    (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ hi j ≤ rimLen (W.x j) (a j))
    (hN : ∀ᶠ j in W.F, ∀ v d, N j v d ↔ ∃ p : ℕ, Rim (W.x j) (a j) p v ∧ ((1 ≤ p ∧ rimLen (W.x j) (a j) - hi j < p ∧ (p : ℤ) ≤ rimLen (W.x j) (a j) - lo j ∧ d = rimLen (W.x j) (a j) - lo j - p) ∨
      (p = 0 ∧ lo j = 0 ∧ 0 < hi j ∧ d = 0))) : RimT W N a L (-1) := by
  have M := marks_rp C ha
  have hR : W.RP a fun j => rimLen (W.x j) (a j) := C.rp_full ha
  have c1 := C.rp_const ha 1
  have c0 := C.rp_const ha 0
  have m1 := M.max (C.rp_add h2 1) c1
  have m2 := M.min (C.rp_add h1 1) hR
  have num : ∀ᶠ j in W.F, ∀ (p : ℕ) d, Rr W N a j p d ↔ (p : ℤ) < rimLen (W.x j) (a j) ∧ ((1 ≤ p ∧ rimLen (W.x j) (a j) - hi j < p ∧ (p : ℤ) ≤ rimLen (W.x j) (a j) - lo j ∧ d = rimLen (W.x j) (a j) - lo j - p) ∨
      (p = 0 ∧ lo j = 0 ∧ 0 < hi j ∧ d = 0)) := by
    filter_upwards [hN] with j h p d
    constructor
    · rintro ⟨p', v, h3, h5, h6⟩
      obtain rfl : p' = p := by exact_mod_cast h3
      obtain ⟨q, h7, h8⟩ := (h v d).1 h6
      obtain rfl := rim_inj h5 h7
      exact ⟨rim_len h5, h8⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨v, hv⟩ := rim_ex (x := W.x j) (n := a j) (p := p) (by exact_mod_cast h3)
      exact ⟨p, v, rfl, hv, (h v d).2 ⟨p, hv, h4⟩⟩
  refine ⟨.inr rfl, ha, hL, hN.mono fun j h v d h3 _ => let ⟨p, h4, _⟩ := (h v d).1 h3; ⟨p, h4⟩, fun j => rimLen (W.x j) (a j) - lo j, ?_, ?_⟩
  · refine .one (V := fun j => rimLen (W.x j) (a j) - lo j) m1 m2 ⟨fun _ => 0, by simp, .of_forall fun j => by simp [rs]⟩ (C.rp_lt ha m1 m2) (.of_forall fun j => ⟨le_max_right _ _, min_le_right _ _⟩) ?_
    filter_upwards [num] with j h y d h3 h4
    lift y to ℕ using by omega with p
    rw [h, max_le_iff, lt_min_iff]
    omega
  · have k1 : Settles W.F fun j => lo j = 0 ∧ 0 < hi j := ((C.rp_eq ha h1 hR).and (C.rp_lt ha h2 hR)).congr (.of_forall fun j => by omega)
    rcases k1 with k1 | k1
    · refine .one (lo := fun _ => 0) (hi := fun _ => 1) (V := fun j => rimLen (W.x j) (a j) - lo j + -1 * rimLen (W.x j) (a j)) c0 c1 ⟨fun _ => 0, by simp, .of_forall fun j => by simp [rs]⟩ (.inl (.of_forall fun _ => zero_lt_one)) (.of_forall fun _ => ⟨le_rfl, le_rfl⟩) ?_
      filter_upwards [num, k1, hb] with j h k1 hb y d h3 h4
      obtain rfl : y = ((0 : ℕ) : ℤ) := by push_cast; omega
      rw [h]; push_cast; simp only [false_and, true_and, false_or]; omega
    · refine .none ?_
      filter_upwards [num, k1, hb] with j h k1 hb y d h3 h4
      obtain rfl : y = ((0 : ℕ) : ℤ) := by push_cast; omega
      rw [h]; push_cast; omega

theorem low_up {x : PalmSample} {n : S12.Address} {l l' : ℕ} {σ : F14.Side} (hl : l' = l + 1) (h : sideLen x n l σ ≤ sideLen x n l' σ) : P965.low x n l l' σ = sideLen x n l σ := by
  subst hl
  refine le_antisymm (low_le le_rfl (Nat.le_succ l) σ) (le_csInf ⟨_, l, le_rfl, Nat.le_succ l, rfl⟩ ?_)
  rintro k ⟨i, h1, h2, rfl⟩
  rcases (by omega : i = l ∨ i = l + 1) with rfl | rfl
  · exact le_rfl
  · exact h

/-- **New slots of a side**, at the depths y below the active slot. -/
theorem outer (C : Ctx W) (ha : W.Rd a) (ht : W.Cut a t) (hu : W.Cut a u) (hs : ∀ᶠ j in W.F, u j = t j + 1) (out : ∀ t', W.Cut a t' → (∀ᶠ j in W.F, t' j ≤ t j) ∨ ∀ᶠ j in W.F, u j ≤ t' j) (s : F14.Side)
    {lo hi : W.ι → ℤ} (h1 : W.HP a s u fun j => len W a u s j + 2 - lo j) (h2 : W.HP a s u fun j => len W a u s j + 2 - hi j)
    (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ lo j ≤ hi j ∧ hi j + len W a t s j ≤ len W a u s j + 2 ∧ len W a t s j ≤ len W a u s j)
    (hN : ∀ᶠ j in W.F, ∀ v d, N j v d ↔ ∃ y : ℤ, 0 ≤ y ∧ Dep (W.x j) (a j) (u j) s y v ∧
      if s = .left then lo j ≤ y + 1 ∧ y + 1 < hi j ∧ d = y + 1 - lo j else lo j ≤ y ∧ y < hi j ∧ y + len W a t s j ≤ len W a u s j ∧ d = hi j - 1 - y)
    (new : ∀ᶠ j in W.F, ∀ v d, N j v d → Bd (W.x j) (a j) (u j) v ∧ ¬ Bd (W.x j) (a j) (t j) v) :
    (∃ 𝒱 e, Base W N a u 𝒱 1 e ∧ ∀ s, ∃ B₀, ∀ V ∈ 𝒱 s, V ∈ Off W [] B₀) ∧ (∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v) ∧ ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (a j) p v := by
  have H := C.alive a ha
  have b : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ l ≤ t j, ¬ Bd (W.x j) (a j) l v := by
    filter_upwards [new, H, hs] with j h1 H h2 v d h l hl h6
    exact (h1 v d h).2 (Bd.mid H hl (by omega) h6 (h1 v d h).1)
  refine ⟨?_, (new.and H).mono fun j h v d h1 => (h.1 v d h1).1.lies h.2, b.mono fun j h v d h1 p h2 => h v d h1 0 (Nat.zero_le _) (rim_bd h2)⟩
  let V : W.ι → ℤ := fun j => if s = .left then len W a u s j + 1 - lo j else hi j - 1 - len W a u s j
  let 𝒱 : F14.Side → Set (W.ι → ℤ) := fun s' => {V' | s' = s ∧ V' = V}
  have pos : ∀ s j, 0 ≤ len W a t s j := fun s j => by simp only [len]; omega
  have M := marks_hp (s := s) C ha hu
  have hL : W.HP a s u fun j => len W a u s j := C.hp_side ha hu s
  have hz : W.HP a s u fun j => len W a t s j := C.hp_congr (C.hp_low (s := s) ha ht hu (hs.mono fun j h => by omega)).2 (by
    filter_upwards [hs, hb] with j k1 k2
    rw [low_up k1 (by have := k2.2.2.2; simp only [len] at this; exact_mod_cast this)])
  refine ⟨𝒱, fun s' => if s' = s then 1 else 0, ⟨ha, hu, .inl rfl, new.mono fun j h v d h1 _ => (h v d h1).1, fun t' ht' => ?_, ⟨fun s' => by split_ifs <;> simp, s, by simp⟩, fun s' => ?_, ?_, ?_⟩,
    fun s' => ⟨V, fun V' hV => ⟨fun _ => 0, by simp, .of_forall fun j => by simp [rs, hV.2]⟩⟩⟩
  · rcases out t' ht' with o | o
    · exact .inr ((o.and b).mono fun j h v d h1 => h.2 v d h1 _ h.1)
    · exact .inl o
  · by_cases hss : s' = s
    · subst hss
      simp only [ite_true]
      -- the numbers at a height
      have num : ∀ᶠ j in W.F, ∀ y d, -1 ≤ y → y < len W a u s' j + 1 → (Rs W N a u s' j y d ↔ if s' = .left then lo j ≤ len W a u s' j - y + 1 ∧ len W a u s' j - y + 1 < hi j ∧ d = len W a u s' j - y + 1 - lo j
          else lo j ≤ len W a u s' j - y ∧ len W a u s' j - y < hi j ∧ len W a u s' j - y + len W a t s' j ≤ len W a u s' j ∧ d = hi j - 1 - (len W a u s' j - y)) := by
        filter_upwards [hN, C.state ha hu] with j h ⟨H, z, hz⟩ y d h3 h4
        constructor
        · rintro ⟨v, h5, h6⟩
          obtain ⟨y', h7, h8, h9⟩ := (h v d).1 h6
          obtain rfl := h8.uniq H h5
          exact h9
        · intro h9
          obtain ⟨v, hv⟩ : ∃ v, Dep (W.x j) (a j) (u j) s' (len W a u s' j - y) v := by
            obtain ⟨q3, q4⟩ := dep_reads s' hz
            obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = len W a u s' j - y := ⟨_, Int.toNat_of_nonneg (by omega)⟩
            have h5 : k < ((z.frame.active :: (z.frame.sideList s').reverse) ++ [z.frame.target]).length := by simp only [len] at hk h3; omega
            have := (q4 k _ (List.getElem?_eq_getElem h5) _).2 rfl
            rw [zero_add, hk] at this; exact ⟨_, this⟩
          exact ⟨v, hv, (h v d).2 ⟨_, by omega, hv, h9⟩⟩
      cases s' with
      | left =>
        have m2 := M.min (C.hp_add hL 1) h1
        refine .one (V := V) h2 m2 ⟨rfl, rfl⟩ (C.hp_lt ha hu h2 m2) (hb.mono fun j h => ⟨by have := pos .left j; omega, min_le_left _ _⟩) ?_
        filter_upwards [num, hb] with j h h0 y d h3 h4
        rw [h y d h3 h4, ite_eq_left rfl, lt_min_iff]
        simp only [V, ite_true, sg]
        omega
      | right =>
        have m1 := M.max (C.hp_add h2 (-1)) hz
        have m2 := C.hp_add h1 (-1)
        refine .one (V := V) m1 m2 ⟨rfl, rfl⟩ (C.hp_lt ha hu m1 m2) (hb.mono fun j h => ⟨le_trans (by have := pos .right j; omega) (le_max_right _ _), by omega⟩) ?_
        filter_upwards [num, hb] with j h h0 y d h3 h4
        rw [h y d h3 h4, ite_eq_right (by simp), max_le_iff]
        simp only [V, reduceCtorEq, ite_false, sg]
        omega
    · refine .none ?_
      filter_upwards [H, hN, hb, new] with j H h1 h0 h2 y d h6 h7
      rintro ⟨v, k1, k2⟩
      obtain ⟨y', k3, k4, k5⟩ := (h1 v d).1 k2
      simp only [hss, ite_false, add_zero] at h7
      have h8 : 0 ≤ len W a t s j := by simp only [len]; omega
      have h9 : y' ≤ len W a u s j := by split_ifs at k5 <;> omega
      rcases k1 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨g, q1, q2⟩
      · omega
      · rcases k4 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨g', p1, p2⟩
        · exact p2.not_t H q2
        · simp only [len] at h9; omega
        · exact p2.not_t H q2
      · rcases k4 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨g', p1, p2⟩
        · exact q2.not_a H p2
        · exact q2.not_t H p2
        · exact hss (q2.uniq H p2).1
  · rintro s' V ⟨-, h⟩ V' ⟨-, h'⟩
    exact .inl (.of_forall fun j => by rw [h, h'])
  · rintro t' - V ⟨h, -⟩ V' ⟨h', -⟩
    cases h.trans h'.symm

end CriticalFK.P2117
#print axioms CriticalFK.P2117.straight
#print axioms CriticalFK.P2117.turned
#print axioms CriticalFK.P2117.outer
