import CriticalFK.P1649Ctx

/-! P1649: marked places on a rim, their heights in the first frame, and labels passed from a caller to its children. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

theorem caller_valid {x : PalmSample} {n : S12.Address} : ∀ c, mosaicCaller x n = some c → P656.CallerValid c := by
  refine P964.name_induction (C := fun n => ∀ c, mosaicCaller x n = some c → P656.CallerValid c) ?_ ?_ ?_ n
  · intro c hc
    obtain ⟨D, b, hD, rfl⟩ := P964.root_call (.inl rfl) hc
    exact P656.fresh_valid D hD b
  · intro c hc
    obtain ⟨D, b, hD, rfl⟩ := P964.root_call (.inr rfl) hc
    exact P656.fresh_valid D hD b
  · intro n s ih c hc
    obtain ⟨d, hd, e, he, rfl⟩ := P964.child_call hc
    exact P656.detached_valid he

/-- Places of the first frame: every slot of the rim is the target, the source, or at a height of a side. -/
theorem Start.place {x : PalmSample} {n : S12.Address} {R T S p v : ℕ} (F : Start x n R T S) (h : Rim x n p v) :
    (p = T ∧ IsT x n 0 v) ∨ (p = S ∧ IsA x n 0 v) ∨
    (∃ g, On x n 0 .left g v ∧ g < sideLen x n 0 .left ∧ (p < T ∧ g + p + 1 = T ∨ T < p ∧ g + p + 1 = R + T)) ∨
    ∃ g, On x n 0 .right g v ∧ g < sideLen x n 0 .right ∧ (T < p ∧ p = T + 1 + g ∨ p < T ∧ p + R = T + 1 + g) := by
  have hp := F.lt h
  obtain ⟨h1, h2, h3, h4⟩ : T < R ∧ S < R ∧ R = sideLen x n 0 .left + sideLen x n 0 .right + 2 ∧
    (S + sideLen x n 0 .left + 1 = T ∨ S + sideLen x n 0 .left + 1 = T + R) := ⟨F.hT, F.hS, F.len, F.cyc⟩
  by_cases hT : p = T
  · exact .inl ⟨hT, (F.tgt v).2 (hT ▸ h)⟩
  by_cases hS : p = S
  · exact .inr (.inl ⟨hS, (F.act v).2 (hS ▸ h)⟩)
  rcases Nat.lt_or_gt_of_ne hT with hlt | hlt
  · by_cases hL : T - 1 - p < sideLen x n 0 .left
    · refine .inr (.inr (.inl ⟨T - 1 - p, (F.left _ _).2 ⟨hL, ?_⟩, hL, .inl ⟨hlt, by omega⟩⟩))
      rw [show T + R - 1 - (T - 1 - p) = p + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]; exact h
    · have hR : p + R - T - 1 < sideLen x n 0 .right := by omega
      refine .inr (.inr (.inr ⟨p + R - T - 1, (F.right _ _).2 ⟨hR, ?_⟩, hR, .inr ⟨hlt, by omega⟩⟩))
      rw [show T + 1 + (p + R - T - 1) = p + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]; exact h
  · by_cases hL : R + T - 1 - p < sideLen x n 0 .left
    · refine .inr (.inr (.inl ⟨R + T - 1 - p, (F.left _ _).2 ⟨hL, ?_⟩, hL, .inr ⟨hlt, by omega⟩⟩))
      rw [show T + R - 1 - (R + T - 1 - p) = p by omega, Nat.mod_eq_of_lt hp]; exact h
    · have hR : p - T - 1 < sideLen x n 0 .right := by omega
      refine .inr (.inr (.inr ⟨p - T - 1, (F.right _ _).2 ⟨hR, ?_⟩, hR, .inl ⟨hlt, by omega⟩⟩))
      rw [show T + 1 + (p - T - 1) = p by omega, Nat.mod_eq_of_lt hp]; exact h

variable (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks)

/-- A marked place on the rim, up to a constant, at most a constant away from the rim. -/
def RimM (n : S12.Address) (y : ℕ → ℤ) : Prop := ∃ y0 c, Mark X P h m n none y0 ∧ (∀ᶠ j in atTop, y j = y0 j + c) ∧
  ∃ K : ℤ, ∀ᶠ j in atTop, -K ≤ y j ∧ y j ≤ rimLen (X j) n + K

variable {X P h m} {N : Set S12.Address} {n : S12.Address} {y y' : ℕ → ℤ} {t u : MosaicTime} {v v' : ℕ → ℕ}

theorem RimM.sub (C : Ctx X P h m N) (H : RimM X P h m n y) (H' : RimM X P h m n y') : Sharp fun j => y j - y' j := by
  obtain ⟨y0, c, h0, h1, -⟩ := H
  obtain ⟨y0', c', h0', h1', -⟩ := H'
  have e : ∀ᶠ j in atTop, y0 j - y0' j + (c - c') = y j - y' j := (h1.and h1').mono fun j h => by rw [h.1, h.2]; ring
  rcases C.sharp _ _ _ _ h0 h0' with ⟨a, h⟩ | h | h
  · exact .inl ⟨a + (c - c'), (h.and e).mono fun j h => by have := h.1; have := h.2; dsimp only at *; omega⟩
  · exact .inr (.inl ((tendsto_atTop_add_const_right _ (c - c') h).congr' e))
  · exact .inr (.inr ((tendsto_atBot_add_const_right _ (c - c') h).congr' e))

theorem RimM.lt (C : Ctx X P h m N) (H : RimM X P h m n y) (H' : RimM X P h m n y') : Settles fun j => y j < y' j :=
  (sharp_settles (H.sub C H') 0).congr (.of_forall fun _ => sub_neg.symm)

theorem RimM.congr (H : RimM X P h m n y) (e : ∀ᶠ j in atTop, y' j = y j) : RimM X P h m n y' := by
  obtain ⟨y0, c, h0, h1, K, h2⟩ := H
  exact ⟨y0, c, h0, (h1.and e).mono fun j h => h.2.trans h.1, K, (h2.and e).mono fun j h => by rw [h.2]; exact h.1⟩

theorem RimM.add (H : RimM X P h m n y) (d : ℤ) : RimM X P h m n fun j => y j + d := by
  obtain ⟨y0, c, h0, h1, K, h2⟩ := H
  exact ⟨y0, c + d, h0, h1.mono fun j h => by dsimp only; rw [h, add_assoc], K + |d|, h2.mono fun j h => by
    have := neg_abs_le d; have := le_abs_self d; dsimp only; constructor <;> linarith [h.1, h.2]⟩

/-- First frames at all late stages. -/
theorem Ctx.start (C : Ctx X P h m N) (hn : n ∈ N) : ∀ᶠ j in atTop, Alive (X j) n ∧ ∃ R T S, Start (X j) n R T S :=
  (C.alive n hn).mono fun _ h => ⟨h, start_of h caller_valid⟩

theorem Ctx.target (C : Ctx X P h m N) (hn : n ∈ N) : RimM X P h m n fun j => targetAt (X j) n :=
  ⟨_, 0, .target n, .of_forall fun _ => (add_zero _).symm, 0, (C.start hn).mono fun j ⟨_, R, T, S, F⟩ => by
    dsimp only; rw [F.tgt_eq, F.rim_eq]; have := F.hT; constructor <;> omega⟩

theorem Ctx.source (C : Ctx X P h m N) (hn : n ∈ N) : RimM X P h m n fun j => sourceAt (X j) n :=
  ⟨_, 0, .source n, .of_forall fun _ => (add_zero _).symm, 0, (C.start hn).mono fun j ⟨_, R, T, S, F⟩ => by
    dsimp only; rw [F.src_eq, F.rim_eq]; have := F.hS; constructor <;> omega⟩

/-- **Heights of a marked place of the rim** on the two sides of the first frame. -/
theorem RimM.fall (C : Ctx X P h m N) (hn : n ∈ N) (H : RimM X P h m n y) :
    ((∀ᶠ j in atTop, y j < targetAt (X j) n) → Hgt X P h m n .left (fun j => targetAt (X j) n - 1 - y j) ∧
      Hgt X P h m n .right (fun j => rimLen (X j) n + y j - targetAt (X j) n - 1)) ∧
    ((∀ᶠ j in atTop, targetAt (X j) n < y j) → Hgt X P h m n .left (fun j => rimLen (X j) n + targetAt (X j) n - 1 - y j) ∧
      Hgt X P h m n .right (fun j => y j - targetAt (X j) n - 1)) := by
  have hs := H.sub C (C.target hn)
  obtain ⟨y0, c, h0, h1, K, h2⟩ := H
  obtain ⟨t1, t2⟩ := C.tgt n hn
  have tR : Tendsto (fun j => rimLen (X j) n) atTop atTop :=
    tendsto_atTop_mono' _ ((t1.eventually_ge_atTop 0).mono fun j h => by linarith) t2
  have big := (t1.eventually_ge_atTop (|K| + |c| + 2)).and ((t2.eventually_ge_atTop (|K| + |c| + 2)).and (tR.eventually_ge_atTop 2))
  have hK := le_abs_self K; have hc1 := le_abs_self c; have hc2 := neg_abs_le c
  have lT : ∀ᶠ j in atTop, (targetAt (X j) n - 1 - targetAt (X j) n) % rimLen (X j) n = rimLen (X j) n - 1 := big.mono fun j h => by
    rw [show targetAt (X j) n - 1 - targetAt (X j) n = rimLen (X j) n - 1 + rimLen (X j) n * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have rT : ∀ᶠ j in atTop, (targetAt (X j) n - targetAt (X j) n - 1) % rimLen (X j) n = rimLen (X j) n - 1 := lT.mono fun j h => by
    rw [← h]; congr 1; ring
  have tb : ∀ᶠ j in atTop, -(|K| + 1) ≤ targetAt (X j) n ∧ targetAt (X j) n ≤ rimLen (X j) n + (|K| + 1) := big.mono fun j h => by have := abs_nonneg K; omega
  have yb : ∀ᶠ j in atTop, -(|K| + |c|) ≤ y0 j ∧ y0 j ≤ rimLen (X j) n + (|K| + |c|) := (h1.and h2).mono fun j h => by omega
  have mk : ∀ {s} {f : ℕ → ℤ} {g : ℕ → ℤ} (d : ℤ), Mark X P h m n (some s) g → Tendsto f atTop atTop → (∀ᶠ j in atTop, f j = g j + d) →
      Hgt X P h m n s f := fun d a b c => .inr ⟨b, _, d, a, c⟩
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · rcases hs with ⟨a, hs⟩ | hs | hs
    · refine ⟨.inl ⟨-1 - a, hs.mono fun j h => by linarith⟩, mk a (.fall_right (|K| + 1) (.target n) tb) ?_ ((rT.and hs).mono fun j h => by rw [h.1]; linarith [h.2])⟩
      exact (tendsto_atTop_add_const_right _ (a - 1) tR).congr' (hs.mono fun j h => by linarith)
    · obtain ⟨j, h3, h4⟩ := (hlt.and (hs.eventually_ge_atTop 0)).exists
      exact absurd h4 (by omega)
    · refine ⟨mk (-c) (.fall_left (|K| + |c|) h0 yb) ?_ ?_, mk c (.fall_right (|K| + |c|) h0 yb) ?_ ?_⟩
      · exact (tendsto_atTop_add_const_right _ (-1) (tendsto_neg_atBot_atTop.comp hs)).congr' (.of_forall fun j => by simp only [Function.comp]; ring)
      · filter_upwards [h1, h2, big, hs.eventually_le_atBot (-(|c| + 1))] with j a1 a2 a3 a4
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-K - 1) t2)
        exact h2.mono fun j h => by linarith [h.1]
      · filter_upwards [h1, h2, big, hs.eventually_le_atBot (-(|c| + 1))] with j a1 a2 a3 a4
        rw [show y0 j - targetAt (X j) n - 1 = rimLen (X j) n + y0 j - targetAt (X j) n - 1 + rimLen (X j) n * (-1) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · rcases hs with ⟨a, hs⟩ | hs | hs
    · refine ⟨mk (-a) (.fall_left (|K| + 1) (.target n) tb) ?_ ((lT.and hs).mono fun j h => by rw [h.1]; linarith [h.2]), .inl ⟨a - 1, hs.mono fun j h => by linarith⟩⟩
      exact (tendsto_atTop_add_const_right _ (-a - 1) tR).congr' (hs.mono fun j h => by linarith)
    · refine ⟨mk (-c) (.fall_left (|K| + |c|) h0 yb) ?_ ?_, mk c (.fall_right (|K| + |c|) h0 yb) ?_ ?_⟩
      · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-K - 1) t1)
        exact h2.mono fun j h => by linarith [h.2]
      · filter_upwards [h1, h2, big, hs.eventually_ge_atTop (|c| + 1)] with j a1 a2 a3 a4
        rw [show targetAt (X j) n - 1 - y0 j = rimLen (X j) n + targetAt (X j) n - 1 - y0 j + rimLen (X j) n * (-1) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · exact (tendsto_atTop_add_const_right _ (-1) hs).congr' (.of_forall fun j => by ring)
      · filter_upwards [h1, h2, big, hs.eventually_ge_atTop (|c| + 1)] with j a1 a2 a3 a4
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · obtain ⟨j, h3, h4⟩ := (hlt.and (hs.eventually_le_atBot 0)).exists
      exact absurd h4 (by omega)

theorem isCut_start : IsCut h n .start := .start

/-- **A label at a marked place of the rim** has a marked place in the first frame. -/
theorem RimM.home (C : Ctx X P h m N) (hn : n ∈ N) (H : RimM X P h m n y)
    (hv : ∀ᶠ j in atTop, ∃ p : ℕ, (p : ℤ) = y j ∧ Rim (X j) n p (v j)) : Home X P h m n .start v := by
  have F := C.start hn
  have lL := C.side hn (isCut_start (h := h)) .left
  rcases H.lt C (C.target hn) with h1 | h1
  · -- before the target
    obtain ⟨hL, hR⟩ := (H.fall C hn).1 h1
    by_cases hS : ∀ᶠ j in atTop, y j = sourceAt (X j) n
    · refine .inr (.inl ?_)
      filter_upwards [hS, F, hv] with j a ⟨_, R, T, S, F⟩ ⟨p, b, c⟩
      refine (F.act _).2 ?_
      rw [F.src_eq] at a; rwa [show S = p by omega]
    have hS' : ∀ᶠ j in atTop, y j ≠ sourceAt (X j) n := by
      have := ((H.lt C (C.source hn)).not.and ((C.source hn).lt C H).not).congr (q := fun j => y j = sourceAt (X j) n) (.of_forall fun j => by
        constructor <;> intro <;> omega)
      exact this.resolve_left hS
    rcases hL.lt C lL with h2 | h2
    · refine .inr (.inr (.inr ⟨.left, _, hL, ?_⟩))
      filter_upwards [hS', F, hv, h1, h2] with j a ⟨_, R, T, S, F⟩ ⟨p, b, c⟩ d e
      have hl := F.len
      rw [F.tgt_eq] at d e ⊢; rw [F.src_eq] at a
      change _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      rcases F.place c with k | k | ⟨g, k1, k2, k3⟩ | ⟨g, k1, k2, k3⟩
      · omega
      · omega
      · exact ⟨g, by omega, k1⟩
      · omega
    · refine .inr (.inr (.inr ⟨.right, _, hR, ?_⟩))
      filter_upwards [hS', F, hv, h1, h2] with j a ⟨_, R, T, S, F⟩ ⟨p, b, c⟩ d e
      have hl := F.len
      rw [F.tgt_eq] at d e ⊢; rw [F.src_eq] at a; rw [F.rim_eq]
      change ¬ _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      rcases F.place c with k | k | ⟨g, k1, k2, k3⟩ | ⟨g, k1, k2, k3⟩
      · omega
      · omega
      · omega
      · exact ⟨g, by omega, k1⟩
  rcases (C.target hn).lt C H with h2 | h2
  · -- behind the target
    obtain ⟨hL, hR⟩ := (H.fall C hn).2 h2
    by_cases hS : ∀ᶠ j in atTop, y j = sourceAt (X j) n
    · refine .inr (.inl ?_)
      filter_upwards [hS, F, hv] with j a ⟨_, R, T, S, F⟩ ⟨p, b, c⟩
      refine (F.act _).2 ?_
      rw [F.src_eq] at a; rwa [show S = p by omega]
    have hS' : ∀ᶠ j in atTop, y j ≠ sourceAt (X j) n := by
      have := ((H.lt C (C.source hn)).not.and ((C.source hn).lt C H).not).congr (q := fun j => y j = sourceAt (X j) n) (.of_forall fun j => by
        constructor <;> intro <;> omega)
      exact this.resolve_left hS
    rcases hL.lt C lL with h3 | h3
    · refine .inr (.inr (.inr ⟨.left, _, hL, ?_⟩))
      filter_upwards [hS', F, hv, h2, h3] with j a ⟨_, R, T, S, F⟩ ⟨p, b, c⟩ d e
      have hl := F.len
      rw [F.tgt_eq] at d e ⊢; rw [F.src_eq] at a; rw [F.rim_eq] at e ⊢
      change _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      rcases F.place c with k | k | ⟨g, k1, k2, k3⟩ | ⟨g, k1, k2, k3⟩
      · omega
      · omega
      · exact ⟨g, by omega, k1⟩
      · omega
    · refine .inr (.inr (.inr ⟨.right, _, hR, ?_⟩))
      filter_upwards [hS', F, hv, h2, h3] with j a ⟨_, R, T, S, F⟩ ⟨p, b, c⟩ d e
      have hl := F.len
      rw [F.tgt_eq] at d e ⊢; rw [F.src_eq] at a; rw [F.rim_eq] at e
      change ¬ _ < ((sideLen (X j) n 0 .left : ℕ) : ℤ) at e
      rcases F.place c with k | k | ⟨g, k1, k2, k3⟩ | ⟨g, k1, k2, k3⟩
      · omega
      · omega
      · omega
      · exact ⟨g, by omega, k1⟩
  · refine .inr (.inr (.inl ?_))
    filter_upwards [h1, h2, F, hv] with j a b ⟨_, R, T, S, F⟩ ⟨p, d, c⟩
    refine (F.tgt _).2 ?_
    rw [F.tgt_eq] at a b; rwa [show T = p by omega]

end CriticalFK.P1649
