import CriticalFK.P2286Rims
import CriticalFK.P2117Source

/-! P2286: the sources, with offsets in the class of the caller: a sweep (`source`, `seen_sweep`), arcs of a rim (`straight`, `turned`), new slots of a side (`outer`). As in `P2116Source`, `P2117Source`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2286
open I01 P965 P1649 P2116
open P2115 (Settles World Ctx kid Cross Pass Below nested ite_const)
open P2116.Sweep (Clean)
open P2117 (above clean_out clean_apart low_up)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

variable {W : World} {J : (W.ι → S12.Address) → Set (W.ι → ℤ)} {a n : W.ι → S12.Address} {t u : W.ι → ℕ} {s₀ : F14.Side} {N : W.ι → ℕ → ℤ → Prop}

/-- **One arc.** -/
theorem source (C : Ctx W) (Q : Nums W J) (P : Sweep W N a t u s₀) : ∃ e, Base W N a u (fun _ => J a) (-sg s₀) e := by
  have L := Q.cl a (C.caller a P.rd)
  have H := C.alive a P.rd
  have b := Sweep.bd C P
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
  refine ⟨fun s => if s = s₀ then 1 else 0, ⟨P.rd, P.cut', by rcases sg_or s₀ with h | h <;> rw [h] <;> simp, b.mono fun j h v d h1 _ => (h v d h1).1, fun t' ht' => ?_, ⟨fun s => by split_ifs <;> simp, s₀, by simp⟩, fun s => ?_, fun s V hV V' hV' => L.eq hV hV', fun t' ht' V hV V' hV' =>
    L.eq (L.sub (L.add (Q.hp a _ t' _ P.rd ht' (C.hp_side P.rd ht' .left)) (Q.hp a _ t' _ P.rd ht' (C.hp_side P.rd ht' .right))) (L.unit (by rcases sg_or s₀ with h | h <;> rw [h] <;> simp) (L.sub hV hV'))) (L.const 0)⟩⟩
  · rcases P.out t' ht' with o | o
    · exact .inr ((o.and b).mono fun j h v d h1 => (h.2 v d h1).2 _ h.1)
    · exact .inl o
  · by_cases hss : s = s₀
    · subst hss
      have hlow : ∀ᶠ j in W.F, P965.low (W.x j) (a j) (t j) (u j) s ≤ sideLen (W.x j) (a j) (u j) s := P.lt.mono fun j h => low_le h.le le_rfl s
      simp only [ite_true]
      refine .one (lo := fun j => (P965.low (W.x j) (a j) (t j) (u j) s : ℤ)) (hi := fun j => len W a u s j + (1 - T)) (V := len W a u s) hl (C.hp_add hs _) (Q.hp a _ u _ P.rd P.cut' hs)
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
/-- **The labels of a sweep.** -/
theorem seen_sweep (C : Ctx W) (Q : Nums W J) (P : Sweep W N a t u s₀) : SeenK W J N (-sg s₀) := by
  obtain ⟨e, b⟩ := source C Q P
  have h := Sweep.bd C P
  exact seen_base C Q b (by filter_upwards [h, C.alive a P.rd] with j h H v d h1 using (h v d h1).1.lies H) (h.mono fun j h v d h1 p h2 => (h v d h1).2 0 (Nat.zero_le _) (rim_bd h2))

/-- **Forwards.** -/
theorem straight (C : Ctx W) (Q : Nums W J) (ha : W.Cal a) {lo hi : W.ι → ℤ} (h1 : W.RP a lo) (h2 : W.RP a hi) (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ hi j ≤ rimLen (W.x j) (a j))
    (hN : ∀ᶠ j in W.F, ∀ v d, N j v d ↔ ∃ p : ℕ, Rim (W.x j) (a j) p v ∧ lo j ≤ p ∧ p < hi j ∧ d = p - lo j) : RimK W J N a 1 := by
  obtain ⟨h3, h4, _, h5, B, h6⟩ := P2117.straight C ha h1 h2 hb hN
  have L := Q.cl a ha
  refine ⟨h3, h4, h5, arcs_told L h3 h6 (fun y hy => Q.rp a y ha hy) fun y hy _ _ => ⟨fun j => y j - lo j, L.sub (Q.rp a y ha hy) (Q.rp a lo ha h1), ?_⟩⟩
  filter_upwards [hN] with j h d' ⟨p, v, h7, h8, h9⟩
  obtain ⟨q, k1, _, _, k2⟩ := (h v d').1 h9
  obtain rfl := rim_inj h8 k1
  rw [k2, h7]

/-- **Backwards.** -/
theorem turned (C : Ctx W) (Q : Nums W J) (ha : W.Cal a) {lo hi : W.ι → ℤ} (h1 : W.RP a fun j => rimLen (W.x j) (a j) - lo j) (h2 : W.RP a fun j => rimLen (W.x j) (a j) - hi j)
    (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ hi j ≤ rimLen (W.x j) (a j))
    (hN : ∀ᶠ j in W.F, ∀ v d, N j v d ↔ ∃ p : ℕ, Rim (W.x j) (a j) p v ∧ ((1 ≤ p ∧ rimLen (W.x j) (a j) - hi j < p ∧ (p : ℤ) ≤ rimLen (W.x j) (a j) - lo j ∧ d = rimLen (W.x j) (a j) - lo j - p) ∨
      (p = 0 ∧ lo j = 0 ∧ 0 < hi j ∧ d = 0))) : RimK W J N a (-1) := by
  have H := P2117.turned C ha (.one ha) h1 h2 hb hN
  obtain ⟨B, h6, h7⟩ := H.arcs
  have L := Q.cl a ha
  have hK : {y | W.RP a y} ⊆ J a := fun y hy => Q.rp a y ha hy
  have R := C.rp_full ha
  rcases C.rp_lt ha (C.rp_const ha 0) R with lt | lt
  swap
  · exact ⟨H.dir, ha, H.old, .none (lt.mono fun j h y d h1 h2 => by omega)⟩
  refine ⟨H.dir, ha, H.old, (arcs_told L H.dir h7 hK fun y hy hr _ => ⟨fun _ => 0, L.const 0, ?_⟩).glue (arcs_told L H.dir h6 hK fun y hy hr _ => ⟨fun j => rimLen (W.x j) (a j) - lo j - y j, L.sub (hK h1) (hK hy), ?_⟩) (lt.mono fun j h => ⟨zero_le_one, h⟩)⟩
  · filter_upwards [hN, hr] with j h hr d' ⟨p, v, h7, h8, h9⟩
    obtain ⟨q, k1, k2⟩ := (h v d').1 h9
    obtain rfl := rim_inj h8 k1
    omega
  · filter_upwards [hN, hr] with j h hr d' ⟨p, v, h7, h8, h9⟩
    obtain ⟨q, k1, k2⟩ := (h v d').1 h9
    obtain rfl := rim_inj h8 k1
    omega

/-- **New slots of a side**, at the depths y below the active slot. -/
theorem outer (C : Ctx W) (Q : Nums W J) (ha : W.Rd a) (ht : W.Cut a t) (hu : W.Cut a u) (hs : ∀ᶠ j in W.F, u j = t j + 1) (out : ∀ t', W.Cut a t' → (∀ᶠ j in W.F, t' j ≤ t j) ∨ ∀ᶠ j in W.F, u j ≤ t' j) (s : F14.Side)
    {lo hi : W.ι → ℤ} (h1 : W.HP a s u fun j => len W a u s j + 2 - lo j) (h2 : W.HP a s u fun j => len W a u s j + 2 - hi j)
    (hb : ∀ᶠ j in W.F, 0 ≤ lo j ∧ lo j ≤ hi j ∧ hi j + len W a t s j ≤ len W a u s j + 2 ∧ len W a t s j ≤ len W a u s j)
    (hN : ∀ᶠ j in W.F, ∀ v d, N j v d ↔ ∃ y : ℤ, 0 ≤ y ∧ Dep (W.x j) (a j) (u j) s y v ∧
      if s = .left then lo j ≤ y + 1 ∧ y + 1 < hi j ∧ d = y + 1 - lo j else lo j ≤ y ∧ y < hi j ∧ y + len W a t s j ≤ len W a u s j ∧ d = hi j - 1 - y)
    (new : ∀ᶠ j in W.F, ∀ v d, N j v d → Bd (W.x j) (a j) (u j) v ∧ ¬ Bd (W.x j) (a j) (t j) v) :
    (∃ e, Base W N a u (fun _ => J a) 1 e) ∧ (∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v) ∧ ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (a j) p v := by
  have H := C.alive a ha
  have b : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ l ≤ t j, ¬ Bd (W.x j) (a j) l v := by
    filter_upwards [new, H, hs] with j h1 H h2 v d h l hl h6
    exact (h1 v d h).2 (Bd.mid H hl (by omega) h6 (h1 v d h).1)
  refine ⟨?_, (new.and H).mono fun j h v d h1 => (h.1 v d h1).1.lies h.2, b.mono fun j h v d h1 p h2 => h v d h1 0 (Nat.zero_le _) (rim_bd h2)⟩
  let V : W.ι → ℤ := fun j => if s = .left then len W a u s j + 1 - lo j else hi j - 1 - len W a u s j
  have pos : ∀ s j, 0 ≤ len W a t s j := fun s j => by simp only [len]; omega
  have M := marks_hp (s := s) C ha hu
  have hL : W.HP a s u fun j => len W a u s j := C.hp_side ha hu s
  have hz : W.HP a s u fun j => len W a t s j := C.hp_congr (C.hp_low (s := s) ha ht hu (hs.mono fun j h => by omega)).2 (by
    filter_upwards [hs, hb] with j k1 k2
    rw [low_up k1 (by have := k2.2.2.2; simp only [len] at this; exact_mod_cast this)])
  have L := Q.cl a (C.caller a ha)
  have jL := Q.hp a _ u _ ha hu hL
  have hV : V ∈ J a := by
    by_cases h : s = .left
    · refine L.congr (L.sub (Q.hp a _ u _ ha hu h1) (L.const 1)) (.of_forall fun j => ?_)
      simp only [V, h, ite_true]; ring
    · refine L.congr (L.sub (L.const 1) (Q.hp a _ u _ ha hu h2)) (.of_forall fun j => ?_)
      simp only [V, h, ite_false]; ring
  refine ⟨fun s' => if s' = s then 1 else 0, ⟨ha, hu, .inl rfl, new.mono fun j h v d h1 _ => (h v d h1).1, fun t' ht' => ?_, ⟨fun s' => by split_ifs <;> simp, s, by simp⟩, fun s' => ?_, fun s V hV V' hV' => L.eq hV hV', fun t' ht' V hV V' hV' =>
    L.eq (L.sub (L.add (Q.hp a _ t' _ ha ht' (C.hp_side ha ht' .left)) (Q.hp a _ t' _ ha ht' (C.hp_side ha ht' .right))) (L.unit (.inl rfl) (L.sub hV hV'))) (L.const 0)⟩⟩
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
        refine .one (V := V) h2 m2 hV (C.hp_lt ha hu h2 m2) (hb.mono fun j h => ⟨by have := pos .left j; omega, min_le_left _ _⟩) ?_
        filter_upwards [num, hb] with j h h0 y d h3 h4
        rw [h y d h3 h4, ite_eq_left rfl, lt_min_iff]
        simp only [V, ite_true, sg]
        omega
      | right =>
        have m1 := M.max (C.hp_add h2 (-1)) hz
        have m2 := C.hp_add h1 (-1)
        refine .one (V := V) m1 m2 hV (C.hp_lt ha hu m1 m2) (hb.mono fun j h => ⟨le_trans (by have := pos .right j; omega) (le_max_right _ _), by omega⟩) ?_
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
end CriticalFK.P2286
#print axioms CriticalFK.P2286.seen_sweep
#print axioms CriticalFK.P2286.straight
#print axioms CriticalFK.P2286.turned
#print axioms CriticalFK.P2286.outer
