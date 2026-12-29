import CriticalFK.P2115Mix

/-! P2115: closure of the marked places of a rim (`RP`) and of the marked heights (`HP`) in the family of both sequences. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)

variable {D : Duo} {n : Bool × ℕ → S12.Address} {τ τ' : Tick} {s : F14.Side} {q q' : Spot} {v v' y y' : Bool × ℕ → ℤ} {t u : Bool × ℕ → ℕ}

theorem known (hn : D.Cal n) : ∀ᶠ z in D.F, ∃ d, mosaicCaller (D.Z z).x (n z) = some d := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  exact of_top fun b => here hr hk b

theorem some_ev (hn : D.Cal n) : ∀ᶠ z in D.F, (mosaicCaller (D.Z z).x (n z)).isSome = true := (known hn).mono fun _ h => Option.isSome_iff_exists.2 h

theorem rim_big (hn : D.Cal n) (K : ℤ) : ∀ᶠ z in D.F, K ≤ targetAt (D.Z z).x (n z) ∧ K ≤ rimLen (D.Z z).x (n z) - targetAt (D.Z z).x (n z) := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  refine of_top fun b => ?_
  have h := ((D.E b).late.rim (here hr hk b)).2
  exact (h.1.eventually_ge_atTop K).and (h.2.eventually_ge_atTop K)

theorem alive (hn : D.Cal n) : ∀ᶠ z in D.F, Alive (D.Z z).x (n z) := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  exact of_top fun b => (D.E b).late.alive (here hr hk b)

/-! ### Rims -/

theorem rp_congr (H : D.RP n y) (e : ∀ᶠ z in D.F, y' z = y z) : D.RP n y' := by
  obtain ⟨q, c, v, h1, h2⟩ := H
  exact ⟨q, c, v, h1, (h2.and e).mono fun z h => h.2.trans h.1⟩

theorem rp_add (H : D.RP n y) (d : ℤ) : D.RP n fun z => y z + d := by
  obtain ⟨q, c, v, h1, h2⟩ := H
  exact ⟨q, c + d, v, h1, h2.mono fun z h => by change y z + d = _; rw [h]; ring⟩

theorem rp_of (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (n z) .rim (v z)) : D.RP n v := ⟨q, 0, v, h, .of_forall fun _ => (add_zero _).symm⟩

theorem rp_const (hn : D.Cal n) (d : ℤ) : D.RP n fun _ => d := ⟨.root, d, fun _ => 0, (some_ev hn).mono fun _ h => .root _ h, .of_forall fun _ => (zero_add _).symm⟩
theorem rp_full (hn : D.Cal n) : D.RP n fun z => rimLen (D.Z z).x (n z) := rp_of ((some_ev hn).mono fun _ h => .full _ h)
theorem rp_src (hn : D.Rd n) : D.RP n fun z => sourceAt (D.Z z).x (n z) := rp_of (hn.2.mono fun _ h => .source h)
theorem rp_tgt (hn : D.Rd n) : D.RP n fun z => targetAt (D.Z z).x (n z) := rp_of (hn.2.mono fun _ h => .target h)

theorem rp_lt (hn : D.Cal n) (H : D.RP n y) (H' : D.RP n y') : Settles D.F fun z => y z < y' z := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  obtain ⟨q, c, v, h1, h2⟩ := H
  obtain ⟨q', c', v', h3, h4⟩ := H'
  exact (cmp h1 h3 (c' - c)).congr ((h2.and h4).mono fun z h => by rw [h.1, h.2]; omega)

/-! ### Heights -/

/-- **A place which survives, or was there before, keeps its height.** -/
theorem At.stay (H : D.At n s τ q v) (hu : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ')
    (hl : ∀ᶠ z in D.F, v z ≤ P965.low (D.Z z).x (n z) (min (D.tick τ z) (D.tick τ' z)) (max (D.tick τ z) (D.tick τ' z)) s) : D.At n s τ' (.stay τ' q) v := by
  filter_upwards [H, hu, hl] with z ⟨h1, h2, _⟩ h3 h4
  refine ⟨.stay h3 h1 h4, h2, .inr (h4.trans ?_)⟩
  exact_mod_cast low_le (min_le_right _ _) (le_max_right _ _) s

theorem At.same (H : D.At n s τ q v) (hu : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ') (e : ∀ᶠ z in D.F, D.tick τ z = D.tick τ' z) (h0 : τ ≠ .start) : D.At n s τ' (.stay τ' q) v :=
  H.stay hu ((H.and e).mono fun z h => by
    have := h.1.2.2.resolve_left h0
    rw [← h.2, min_self, max_self, P965.low_self]; exact this)

theorem start_tick : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) .start := .of_forall fun _ => trivial

/-- The place just behind the target, on a side of the first frame. -/
theorem fall_target (hn : D.Rd n) (s : F14.Side) : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.fall s .target) (n z) (.side s .start) (rimLen (D.Z z).x (n z) - 1) := by
  filter_upwards [hn.2, rim_big hn.1 1] with z h1 h2
  have e : (-1 : ℤ) % rimLen (D.Z z).x (n z) = rimLen (D.Z z).x (n z) - 1 := by
    rw [← Int.add_emod_right (-1) (rimLen (D.Z z).x (n z)), Int.emod_eq_of_lt (by omega) (by omega)]; ring
  cases s
  · have := P2069.Reads.fall_left h1 (.target h1); rwa [show targetAt (D.Z z).x (n z) - 1 - targetAt (D.Z z).x (n z) = -1 by ring, e] at this
  · have := P2069.Reads.fall_right h1 (.target h1); rwa [show targetAt (D.Z z).x (n z) - targetAt (D.Z z).x (n z) - 1 = -1 by ring, e] at this

/-- **A height against a number.** -/
theorem read_const (hn : D.Rd n) (hτ : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ) (H : D.At n s τ q v) (d : ℤ) : Settles D.F fun z => v z < d := by
  have at0 : ∀ {q}, D.At n s .start q v → Settles D.F fun z => v z < d := fun {q} H => by
    have ht := fall_target hn s
    have hs := some_ev hn.1
    have hq : q ≠ .loose := fun e => by
      obtain ⟨z, hz, -⟩ := H.exists
      subst e; cases hz
    obtain ⟨⟨i, k, r, hr, hk, rfl⟩, he⟩ := hn
    refine settle ?_
    filter_upwards [arcs (H.mono fun _ h => h.1) ht (hs.mono fun _ h => .full _ h) (hs.mono fun _ h => .root _ h) (.inr (by simpa using hq.symm)) (d.natAbs + 1), pair H] with j R a
    have a1 := a.1.2.1; have a2 := a.2.2.1
    by_cases h1 : ∃ b, v (b,j) < d
    · obtain ⟨b, hb⟩ := h1
      have := le_abs_self d
      have := neg_abs_le d
      have := R b (by rw [abs_le]; cases b <;> push_cast <;> constructor <;> omega)
      constructor <;> intro <;> omega
    · push Not at h1
      have h2 := h1 false; have h3 := h1 true
      constructor <;> intro <;> omega
  have hL : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.low s .start τ τ) (n z) (.side s τ) (P965.low (D.Z z).x (n z) (D.tick .start z) (D.tick τ z) s) := by
    filter_upwards [hn.2, hτ] with z h1 h2 using .low h1 trivial h2 h2 (Nat.zero_le _) le_rfl
  have hl := low_big hn.1 start_tick hτ (.of_forall fun _ => Nat.zero_le _) s d
  have key : Settles D.F fun z => v z - P965.low (D.Z z).x (n z) (D.tick .start z) (D.tick τ z) s < 1 := by
    obtain ⟨⟨i, k, r, hr, hk, rfl⟩, he⟩ := hn
    exact cmp (H.mono fun _ h => h.1) hL 1
  rcases key with h | h
  · refine at0 (H.stay start_tick (h.mono fun z h => ?_))
    have e : D.tick .start z = 0 := rfl
    rw [min_comm, max_comm, min_eq_left (e ▸ Nat.zero_le _), max_eq_right (e ▸ Nat.zero_le _)]; omega
  · exact .inr ((h.and hl).mono fun z h => by omega)

/-- Two heights at one cut are read at one tick. -/
theorem common (hτ : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ) (hτ' : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ') (e : D.tick τ = D.tick τ') (H : D.At n s τ q v) (H' : D.At n s τ' q' v') :
    ∃ τ₀ p p', (∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ₀) ∧ D.tick τ₀ = D.tick τ ∧ D.At n s τ₀ p v ∧ D.At n s τ₀ p' v' := by
  by_cases h0 : τ = .start
  · by_cases h1 : τ' = .start
    · subst h0 h1; exact ⟨_, _, _, hτ, rfl, H, H'⟩
    · exact ⟨τ, _, _, hτ, rfl, H, H'.same hτ (.of_forall fun z => congrFun e.symm z) h1⟩
  · exact ⟨τ', _, _, hτ', e.symm, H.same hτ' (.of_forall fun z => congrFun e z) h0, H'⟩

theorem hp_congr (H : D.HP n s t y) (e : ∀ᶠ z in D.F, y' z = y z) : D.HP n s t y' := by
  rcases H with ⟨c, h⟩ | ⟨τ, q, c, v, h1, h2, h3, h4⟩
  · exact .inl ⟨c, (h.and e).mono fun z h => h.2.trans h.1⟩
  · exact .inr ⟨τ, q, c, v, h1, h2, h3, (h4.and e).mono fun z h => h.2.trans h.1⟩

theorem hp_add (H : D.HP n s t y) (d : ℤ) : D.HP n s t fun z => y z + d := by
  rcases H with ⟨c, h⟩ | ⟨τ, q, c, v, h1, h2, h3, h4⟩
  · exact .inl ⟨c + d, h.mono fun z h => by change y z + d = _; rw [h]⟩
  · exact .inr ⟨τ, q, c + d, v, h1, h2, h3, h4.mono fun z h => by change y z + d = _; rw [h]; ring⟩

theorem hp_lt (hn : D.Rd n) (H : D.HP n s t y) (H' : D.HP n s t y') : Settles D.F fun z => y z < y' z := by
  rcases H with ⟨c, h⟩ | ⟨τ, q, c, v, h1, h2, h3, h4⟩ <;> rcases H' with ⟨c', h'⟩ | ⟨τ', q', c', v', h1', h2', h3', h4'⟩
  · exact (Settles.const (c < c')).congr ((h.and h').mono fun z h => by rw [h.1, h.2])
  · exact (read_const hn h2' h3' (c - c' + 1)).not.congr ((h.and h4').mono fun z h => by rw [h.1, h.2]; omega)
  · exact (read_const hn h2 h3 (c' - c)).congr ((h4.and h').mono fun z h => by rw [h.1, h.2]; omega)
  · obtain ⟨τ₀, p, p', -, -, a, a'⟩ := common h2 h2' (h1.symm.trans h1') h3 h3'
    obtain ⟨⟨i, k, r, hr, hk, rfl⟩, he⟩ := hn
    exact (cmp (a.mono fun _ h => h.1) (a'.mono fun _ h => h.1) (c' - c)).congr ((h4.and h4').mono fun z h => by rw [h.1, h.2]; omega)

theorem hp_low (hn : D.Rd n) (ht : D.Cut n t) (hu : D.Cut n u) (hl : ∀ᶠ z in D.F, t z ≤ u z) (s : F14.Side) :
    D.HP n s t (fun z => P965.low (D.Z z).x (n z) (t z) (u z) s) ∧ D.HP n s u (fun z => P965.low (D.Z z).x (n z) (t z) (u z) s) := by
  obtain ⟨τ, rfl, h1⟩ := ht
  obtain ⟨τ', rfl, h2⟩ := hu
  constructor
  · refine .inr ⟨τ, .low s τ τ' τ, 0, _, rfl, h1, ?_, .of_forall fun _ => (add_zero _).symm⟩
    filter_upwards [hn.2, h1, h2, hl] with z a1 a2 a3 a4
    exact ⟨.low a1 a2 a3 a2 le_rfl a4, Int.natCast_nonneg _, .inr (by exact_mod_cast low_le le_rfl a4 s)⟩
  · refine .inr ⟨τ', .low s τ τ' τ', 0, _, rfl, h2, ?_, .of_forall fun _ => (add_zero _).symm⟩
    filter_upwards [hn.2, h1, h2, hl] with z a1 a2 a3 a4
    exact ⟨.low a1 a2 a3 a3 a4 le_rfl, Int.natCast_nonneg _, .inr (by exact_mod_cast low_le a4 le_rfl s)⟩

theorem cut_lt (hn : D.Rd n) (ht : D.Cut n t) (hu : D.Cut n u) : Settles D.F fun z => t z < u z := by
  obtain ⟨τ, rfl, h1⟩ := ht
  obtain ⟨τ', rfl, h2⟩ := hu
  exact (tick_le hn.1 h2 h1).not.congr (.of_forall fun _ => not_le.symm)

/-- The least length between two cuts, in any order. -/
theorem hp_mid (hn : D.Rd n) (ht : D.Cut n t) (hu : D.Cut n u) (s : F14.Side) : D.HP n s t (fun z => P965.low (D.Z z).x (n z) (min (t z) (u z)) (max (t z) (u z)) s) ∧
    D.HP n s u (fun z => P965.low (D.Z z).x (n z) (min (t z) (u z)) (max (t z) (u z)) s) := by
  rcases cut_lt hn hu ht with h | h
  · have := hp_low hn hu ht (h.mono fun _ h => h.le) s
    exact ⟨hp_congr this.2 (h.mono fun z h => by rw [min_eq_right h.le, max_eq_left h.le]), hp_congr this.1 (h.mono fun z h => by rw [min_eq_right h.le, max_eq_left h.le])⟩
  · have := hp_low hn ht hu (h.mono fun _ h => not_lt.1 h) s
    exact ⟨hp_congr this.1 (h.mono fun z h => by rw [min_eq_left (not_lt.1 h), max_eq_right (not_lt.1 h)]), hp_congr this.2 (h.mono fun z h => by rw [min_eq_left (not_lt.1 h), max_eq_right (not_lt.1 h)])⟩

/-- A height which is near another one differs from it by a number. -/
theorem hp_near (hn : D.Rd n) (H : D.HP n s t y) (H' : D.HP n s t y') {B : ℤ} (hB : ∀ᶠ z in D.F, |y z - y' z| ≤ B) : ∃ d, ∀ᶠ z in D.F, y z = y' z + d := by
  by_contra hne
  push Not at hne
  have key : ∀ m : ℕ, ∀ᶠ z in D.F, y' z - B + m ≤ y z := fun m => by
    induction m with
    | zero => exact hB.mono fun z h => by have := (abs_le.1 h).1; push_cast; omega
    | succ m ih =>
      rcases hp_lt hn (hp_add H' (-B + m)) H with h | h
      · exact h.mono fun z h => by push_cast; omega
      · exact absurd ((ih.and h).mono fun z h => show y z = y' z + (-B + m) by omega) (Filter.not_eventually.2 (hne _))
  obtain ⟨z, h1, h2⟩ := ((key (2 * B + 1).toNat).and hB).exists
  have := (abs_le.1 h2).2; have := (abs_nonneg _).trans h2; omega

theorem hp_stay (hn : D.Rd n) (ht : D.Cut n t) (hu : D.Cut n u) (H : D.HP n s t y)
    (hl : ∀ᶠ z in D.F, y z ≤ P965.low (D.Z z).x (n z) (min (t z) (u z)) (max (t z) (u z)) s) : D.HP n s u y := by
  obtain ⟨m1, m2⟩ := hp_mid hn ht hu s
  rcases H with ⟨c, h⟩ | ⟨τ, q, c, v, h1, h2, h3, h4⟩
  · exact .inl ⟨c, h⟩
  have Hv : D.HP n s t v := .inr ⟨τ, q, 0, v, h1, h2, h3, .of_forall fun _ => (add_zero _).symm⟩
  obtain ⟨τ', rfl, h2'⟩ := hu
  subst h1
  rcases hp_lt hn m1 Hv with h | h
  · obtain ⟨d, hd⟩ := hp_near hn Hv m1 (B := |c|) (by
      filter_upwards [h, h4, hl] with z a1 a2 a3
      rw [abs_le]; have := neg_abs_le c; have := le_abs_self c; constructor <;> omega)
    exact hp_congr (hp_add m2 (d + c)) ((hd.and h4).mono fun z h => by rw [h.2, h.1]; ring)
  · exact .inr ⟨τ', _, c, v, rfl, h2', h3.stay h2' (h.mono fun z h => not_lt.1 h), h4⟩

end CriticalFK.P2115.Duo
