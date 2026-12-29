import CriticalFK.P2116Start
import CriticalFK.P2115Shapes

/-! P2116: the labels which a sweep creates on one side: they are one arc of this side (`source`), and every caller sees them as arcs or not at all (`seen_rd`, `seen_whole`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 P965 P1649 P873
open P2115 (Settles World Ctx kid Cross Pass Below nested ite_const)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

variable {W : World} {a n : W.ι → S12.Address} {t u : W.ι → ℕ} {s₀ : F14.Side} {N : W.ι → ℕ → ℤ → Prop}

/-- `N` numbers the labels which are created by the sweep of the caller a from t to u on the side s₀: the number is the place of the label below the active slot. -/
structure Sweep (W : World) (N : W.ι → ℕ → ℤ → Prop) (a : W.ι → S12.Address) (t u : W.ι → ℕ) (s₀ : F14.Side) : Prop where
  rd : W.Rd a
  cut : W.Cut a t
  cut' : W.Cut a u
  lt : ∀ᶠ j in W.F, t j < u j
  out : ∀ t', W.Cut a t' → (∀ᶠ j in W.F, t' j ≤ t j) ∨ ∀ᶠ j in W.F, u j ≤ t' j
  num : ∀ᶠ j in W.F, ∀ v d, N j v d ↔ (Dep (W.x j) (a j) (u j) s₀ d v ∧ d ≤ len W a u s₀ j) ∧ ¬ Bd (W.x j) (a j) (t j) v

namespace Sweep

theorem bd (C : Ctx W) (P : Sweep W N a t u s₀) : ∀ᶠ j in W.F, ∀ v d, N j v d → Bd (W.x j) (a j) (u j) v ∧ ∀ l ≤ t j, ¬ Bd (W.x j) (a j) l v := by
  filter_upwards [P.num, C.alive a P.rd, P.lt] with j h1 H h2 v d h
  obtain ⟨⟨h3, -⟩, h4⟩ := (h1 v d).1 h
  have h5 : Bd (W.x j) (a j) (u j) v := by
    rcases h3 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    · exact h.bd H
    · exact h.bd H
    · exact h.bd H
  exact ⟨h5, fun l hl h6 => h4 (Bd.mid H hl h2.le h6 h5)⟩

/-- **One arc.** -/
theorem source (C : Ctx W) (P : Sweep W N a t u s₀) : ∃ 𝒱 e, Base W N a u 𝒱 (-sg s₀) e ∧ ∀ s, ∃ B₀, ∀ V ∈ 𝒱 s, V ∈ Off W [] B₀ := by
  have H := C.alive a P.rd
  have b := P.bd C
  have st := (C.state P.rd P.cut).and (C.state P.rd P.cut')
  have hq : Settles W.F fun j => ∃ s', Top (W.x j) (a j) (t j) (u j) s' :=
    ((C.tops a P.rd t u P.cut P.cut' P.lt .left).or (C.tops a P.rd t u P.cut P.cut' P.lt .right)).congr (.of_forall fun j => by
      constructor
      · rintro ⟨s', h⟩; cases s' with
        | left => exact .inl h
        | right => exact .inr h
      · rintro (h | h); exacts [⟨_, h⟩, ⟨_, h⟩])
  obtain ⟨T, hT1, hT⟩ := ite_const hq
  have hs := C.hp_side P.rd P.cut' s₀
  have hl := (C.hp_low (s := s₀) P.rd P.cut P.cut' (P.lt.mono fun _ h => h.le)).2
  have sq : sg s₀ * sg s₀ = 1 := by rcases sg_or s₀ with h | h <;> rw [h] <;> norm_num
  let 𝒱 : F14.Side → Set (W.ι → ℤ) := fun s => {V | s = s₀ ∧ ∀ j, V j = len W a u s₀ j}
  refine ⟨𝒱, fun s => if s = s₀ then 1 else 0, ⟨P.rd, P.cut', by rcases sg_or s₀ with h | h <;> rw [h] <;> simp, b.mono fun j h v d h1 _ => (h v d h1).1, fun t' ht' => ?_, ⟨fun s => by split_ifs <;> simp, s₀, by simp⟩, fun s => ?_, ?_, ?_⟩,
    fun s => ⟨len W a u s₀, fun V hV => ⟨fun _ => 0, by simp, .of_forall fun j => by simp [rs, hV.2 j]⟩⟩⟩
  · rcases P.out t' ht' with o | o
    · exact .inr ((o.and b).mono fun j h v d h1 => (h.2 v d h1).2 _ h.1)
    · exact .inl o
  · by_cases hss : s = s₀
    · subst hss
      have hlow : ∀ᶠ j in W.F, P965.low (W.x j) (a j) (t j) (u j) s ≤ sideLen (W.x j) (a j) (u j) s := P.lt.mono fun j h => low_le h.le le_rfl s
      simp only [ite_true]
      refine .one (lo := fun j => (P965.low (W.x j) (a j) (t j) (u j) s : ℤ)) (hi := fun j => len W a u s j + (1 - T)) (V := len W a u s) hl (C.hp_add hs _) ⟨rfl, fun _ => rfl⟩
        (C.hp_lt P.rd P.cut' hl (C.hp_add hs _)) (hlow.mono fun j h => by simp only [len]; omega) ?_
      filter_upwards [H, P.num, st, P.lt, hT, hlow] with j H h1 ⟨⟨_, h2⟩, _, h2'⟩ h3 h4 h5 y d h6 h7
      have e : ∀ d, d = len W a u s j + -sg s * sg s * y ↔ d = len W a u s j - y := fun d => by rw [neg_mul, sq, neg_one_mul, sub_eq_add_neg]
      rw [e]
      constructor
      · rintro ⟨v, k1, k2⟩
        obtain ⟨⟨k3, -⟩, k4⟩ := (h1 v d).1 k2
        refine ⟨?_, ?_, k3.uniq H k1⟩
        · rcases k1 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨g, q1, q2⟩
          · simp only [len] at *; omega
          · exact absurd ((isT_iff H h2 h2').2 q2 |>.bd H) k4
          · by_contra hh; simp only [len] at q1; exact k4 ((q2.old H h3.le h2).1.2 (by omega))
        · rcases k1 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨g, q1, q2⟩
          · have : ¬ ∃ s', Top (W.x j) (a j) (t j) (u j) s' := fun ⟨s', v', k5, k6⟩ => k4 (by rw [q2.val k5]; exact k6.bd H)
            rw [ite_eq_right this] at h4; omega
          · exact absurd ((isT_iff H h2 h2').2 q2 |>.bd H) k4
          · have := q2.len; simp only [len] at *; omega
      · rintro ⟨k1, k2, rfl⟩
        by_cases hy : y < len W a u s j
        · obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
          obtain ⟨v, hv⟩ := on_exists (x := W.x j) (n := a j) (l := u j) (s := s) (g := g) (by simp only [len] at hy; omega)
          have dv : Dep (W.x j) (a j) (u j) s (len W a u s j - g) v := .inr (.inr ⟨g, by simp only [len]; ring, hv⟩)
          exact ⟨v, dv, (h1 v _).2 ⟨⟨dv, by omega⟩, fun hb => by have := (hv.old H h3.le h2).1.1 hb; omega⟩⟩
        · have hT0 : T = 0 := by omega
          obtain ⟨z, hz⟩ := h2'
          have dv : Dep (W.x j) (a j) (u j) s (len W a u s j - y) z.frame.active := .inl ⟨by omega, z, hz, rfl⟩
          have : ¬ ∃ s', Top (W.x j) (a j) (t j) (u j) s' := fun h => by rw [ite_eq_left h] at h4; omega
          refine ⟨_, dv, (h1 _ _).2 ⟨⟨dv, by omega⟩, fun hb => this ?_⟩⟩
          have hA : IsA (W.x j) (a j) (u j) z.frame.active := ⟨z, hz, rfl⟩
          exact (hA.old H h3 hb).imp fun s' h => ⟨_, hA, h⟩
    · refine .none ?_
      filter_upwards [H, P.num] with j H h1 y d h6 h7
      rintro ⟨v, k1, k2⟩
      obtain ⟨⟨k3, k3'⟩, -⟩ := (h1 v d).1 k2
      simp only [hss, ite_false, add_zero] at h7
      rcases k1 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨g, q1, q2⟩
      · omega
      · rcases k3 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨g', p1, p2⟩
        · exact p2.not_t H q2
        · simp only [len] at k3'; omega
        · exact p2.not_t H q2
      · rcases k3 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨g', p1, p2⟩
        · exact q2.not_a H p2
        · exact q2.not_t H p2
        · exact hss (q2.uniq H p2).1
  · rintro s V ⟨-, h⟩ V' ⟨-, h'⟩
    exact .inl (.of_forall fun j => by rw [h, h'])
  · rintro t' - V ⟨h, -⟩ V' ⟨h', -⟩
    cases h.trans h'.symm

/-- **At callers above, or apart**, no label is on the boundary. -/
theorem above (C : Ctx W) (P : Sweep W N a t u s₀) (B : Below W n a) : (∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (n j) p v) ∧
    (n ≠ a → ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ l, ¬ Bd (W.x j) (n j) l v) := by
  have li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v := by
    filter_upwards [P.bd C, C.alive a P.rd] with j h H v d h1 using (h v d h1).1.lies H
  have rd := P.rd
  have b := P.bd C
  clear P
  induction B with
  | refl _ => exact ⟨b.mono fun j h v d h1 p h2 => (h v d h1).2 0 (Nat.zero_le _) (rim_bd h2), fun h => absurd rfl h⟩
  | @head n s a h1 h2 h3 ih =>
    have ih := (ih li rd b).1
    have lk : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (kid n s j) v := by
      have : ∀ᶠ j in W.F, ∀ v, Lies (W.x j) (a j) v → Lies (W.x j) (kid n s j) v := (h3.darts C).mono fun j h v ⟨d, h4, h5⟩ => ⟨d, h h4, h5⟩
      filter_upwards [this, li] with j h h' v d h4 using h v (h' v d h4)
    have key : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ l, ¬ Bd (W.x j) (n j) l v := by
      rcases C.cross h1 h2 with K | ⟨t1, t2, σ, _, _, K, _⟩
      · filter_upwards [K, lk] with j k k' v d h4 l using k l v (k' v d h4)
      · filter_upwards [K, lk, ih] with j k k' k'' v d h4 l h5
        obtain ⟨q1, q2⟩ := k.lies v (k' v d h4)
        by_cases hl : l ≤ t1 j
        · obtain ⟨p, hp⟩ := (q1 l hl h5).2; exact k'' v d h4 p hp
        · exact q2 l (not_le.1 hl) h5
    exact ⟨key.mono fun j h v d h4 p h5 => h v d h4 0 (rim_bd h5), fun _ => key⟩

/-- No label at the caller n. -/
def Clean (W : World) (N : W.ι → ℕ → ℤ → Prop) (n : W.ι → S12.Address) : Prop := ∀ᶠ j in W.F, ∀ v d, N j v d → (∀ l, ¬ Bd (W.x j) (n j) l v) ∧ ∀ p, ¬ Rim (W.x j) (n j) p v

theorem cases (C : Ctx W) (Z : Free W) (P : Sweep W N a t u s₀) (hn : W.Cal n) :
    n = a ∨ Clean W N n ∨ ∃ L, RimS W N n L (-sg s₀) := by
  have ha := C.caller a P.rd
  by_cases hne : n = a
  · exact .inl hne
  refine .inr ?_
  have li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v := by
    filter_upwards [P.bd C, C.alive a P.rd] with j h H v d h1 using (h v d h1).1.lies H
  -- a label which does not lie in the disk
  have out : (∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (n j) v) → Clean W N n := fun h => by
    filter_upwards [h, C.known n hn] with j h ⟨c, hc⟩ v d h1
    refine ⟨fun l h2 => h v d h1 ?_, fun p h2 => h v d h1 h2.lies⟩
    obtain ⟨z, hz, h3⟩ := h2
    obtain ⟨e, -, he⟩ := P1312.mem_boundary.1 h3
    exact ⟨_, P872.st_sub hc l ⟨z, hz, ⟨e, rfl⟩⟩, he⟩
  rcases nested C ha hn with B | B | B
  · obtain ⟨h1, h2⟩ := P.above C B
    exact .inl ((h1.and (h2 hne)).mono fun j h v d h3 => ⟨h.2 v d h3, h.1 v d h3⟩)
  · cases B with
    | refl _ => exact absurd rfl hne
    | head h1 h2 h3 =>
      obtain ⟨𝒱, e, b1, b2⟩ := P.source C
      rcases b1.down C h2 (.inl rfl) b2 with h | h
      · exact .inl (out (none_below C h3 h))
      · rcases rim_below C Z h3 h with h | h
        · exact .inl (out h)
        · exact .inr h
  · refine .inl (out ?_)
    filter_upwards [B, li] with j h1 h2 v d h3 ⟨e, h4, h5⟩
    obtain ⟨e', h6, h7⟩ := h2 v d h3
    exact Set.disjoint_left.1 h1 h6 (P656.sideNumber_injective (h7.trans h5.symm) ▸ h4)

theorem seen_rd (C : Ctx W) (Z : Free W) (P : Sweep W N a t u s₀) (hn : W.Rd n) : Clean W N n ∨ ∃ t 𝒱 e, Base W N n t 𝒱 (-sg s₀) e := by
  rcases P.cases C Z (C.caller n hn) with rfl | h | ⟨L, h⟩
  · obtain ⟨𝒱, e, b, -⟩ := P.source C; exact .inr ⟨_, _, _, b⟩
  · exact .inl h
  · obtain ⟨𝒱, b, -⟩ := h.base C Z hn; exact .inr ⟨_, _, _, b⟩

theorem seen_whole (C : Ctx W) (Z : Free W) (P : Sweep W N a t u s₀) (hn : W.Cal n) (hr : ¬ W.Rd n) : Clean W N n ∨ ∃ L, RimS W N n L (-sg s₀) := by
  rcases P.cases C Z hn with rfl | h
  · exact absurd P.rd hr
  · exact h

end Sweep
end CriticalFK.P2116
