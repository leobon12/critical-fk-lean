import CriticalFK.P2116Use
import CriticalFK.P2115In
import CriticalFK.P1886Good

/-! P2116: the family of both sequences is `Free`: a line of callers in the family is a line of designated bridges on each side, whose perimeters have no small relation (`P1886.line_free`), nor has the perimeter at a later cut
(`P1886.cut_free`), except if both sides have their first length again, and this agrees in both sequences by `Rigid`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 S08 P965 P873 P1514 P1649 P1995
open P2115 (Settles World Ctx kid Cross Pass One Duo)
open P2069 (Stage Tick Loc Spot)

variable {D : Duo} {n m : Bool × ℕ → S12.Address} {s : Bool × ℕ → ℕ}

theorem const_z (hn : D.Cal n) (z : Bool × ℕ) : n z = n (z.1,0) := Duo.cal_const hn z.1 z.2

/-- **One designated bridge, one sequence.** -/
theorem link (hs : D.Cal (kid m s)) {t1 t2 : Bool × ℕ → ℕ} {σ : F14.Side} (K : ∀ᶠ z in D.F, Cross D.world m s t1 t2 σ z) (hm : D.Cal m) (b : Bool) :
    P1886.Link (D.A b).p (D.A b).ω (D.A b).h (D.A b).m (m (b,0)) (kid m s (b,0)) := by
  have nam : P873.child (m (b,0)) (s (b,0)) ∈ Names (D.A b).p (D.A b).ω (D.A b).h (D.A b).m := by
    obtain ⟨i, k, r, hr, -, e⟩ := hs
    obtain ⟨u, hu⟩ := Duo.partner false b hr
    exact .inl (by rw [show P873.child (m (b,0)) (s (b,0)) = D.nm b i k from congrFun e (b,0)]; exact Duo.base0 b hu)
  have sc : ∀ j, s (b,j) = s (b,0) := fun j => by
    have h1 : P873.child (m (b,j)) (s (b,j)) = P873.child (m (b,0)) (s (b,0)) := Duo.cal_const hs b j
    exact (kids_inj h1).2
  obtain ⟨-, i, r, hi, ha, hj, hk, -⟩ := (D.E b).birth nam
  have J := P1647.jump_facts (D.E b).seen hi ha hj
  have hA : ∀ᶠ j in atTop, Alive ((D.A b).p.finite j (D.A b).ω) (m (b,0)) := J.mono fun j ⟨c, _, _, h1, h2, _⟩ => ⟨⟨c, h1⟩, h2⟩
  -- the child is born there
  have B : ∀ᶠ j in atTop, ∃ z e, BornAt ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (D.A b).h (D.A b).m (m (b,0)) (P873.child (m (b,0)) (s (b,0))) i z e := by
    filter_upwards [J, hk, hk.before] with j ⟨c, z, e, h1, h2, h3, h4, _⟩ ⟨⟨d, hd⟩, _⟩ h5
    obtain ⟨c', e', k1, k2, k3⟩ := P1647.birth_full hd
    cases h1.symm.trans k1
    have h6 := h4.2
    have h7 : requestStep ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (mosaicRequests (D.A b).h) (D.A b).m (m (b,0)) (.beforeJump i) = birthStep ((D.A b).p.finite j (D.A b).ω) (m (b,0)) (s (b,0)) := h5.1
    rw [h7, k2] at h6
    cases h6
    exact ⟨z, e, h4, c, h1, by rw [hd, k3]⟩
  -- it is no ring
  have hR : P865.isRing r = false := by
    by_contra hR
    rw [Bool.not_eq_false] at hR
    obtain ⟨σ', h1⟩ := P1647.ring_side (D.E b).seen hi ha hj hR
    obtain ⟨j, ⟨c, z, e, g1, g2, g3, g4, _⟩, h3, h4, h5, h6⟩ := ((D.up J).and ((D.up h1).and ((D.up (P1647.ring_big (D.E b).seen hi ha hj 3)).and ((D.up hk.before).and (D.ev.1 K b))))).exists
    obtain ⟨runs, h7⟩ := h3 z e g4
    have h8 := h4 z e _ _ g4 h7
    have h9 : requestStep ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (mosaicRequests (D.A b).h) (D.A b).m (m (b,0)) (.beforeJump i) = birthStep ((D.A b).p.finite j (D.A b).ω) (m (b,0)) (s (b,0)) := h5.1
    have g5 := g4.1; have g6 := g4.2
    rw [h9] at g5 g6
    obtain ⟨z', hz', -, -, -, hw⟩ := P872.step_data g1 g6
    cases g5.symm.trans hz'
    obtain ⟨-, f1, f2, -⟩ := P1647.face_eats g1 g2 g5 g6 h7 (by omega)
    have h10 := h6.size
    rw [h6.before, h6.after] at h10
    have e0 : (D.world.x (b,j)) = (D.A b).p.finite j (D.A b).ω := rfl
    rw [show m (b,j) = m (b,0) from const_z hm _, sc j, e0, sideLen_eq g5 σ, sideLen_eq hw σ] at h10
    have h11 := P1989.rim_nonneg ((D.A b).p.finite j (D.A b).ω) (kid m s (b,j))
    have h10 : ((z.frame.sideList σ).length : ℤ) = (e.after.frame.sideList σ).length + 2 + rimLen ((D.A b).p.finite j (D.A b).ω) (kid m s (b,j)) := h10
    by_cases hσ : σ = σ'
    · subst hσ; omega
    · have := f2 σ hσ; omega
  -- so it is a bridge, on one side
  have Br : ∀ᶠ j in atTop, ∀ z e, jumpAt ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (D.A b).h (D.A b).m (m (b,0)) i z e → ∃ s k, e.step = .bridge s k := by
    obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by cases r <;> first | exact ⟨_, _, rfl⟩ | (cases hj; done) | cases hR
    cases ha
    filter_upwards [(D.E b).late.legal.at hi, J] with j hv ⟨_, z, e, _, _, _, k1, _, _, k2⟩ z' e' h5
    obtain ⟨e₁, -, -, k3, -, k4, -⟩ := P1514.bridge_dart hv
    have h6 := h5.2
    have k3 : (mosaicTrace ((D.A b).p.finite j (D.A b).ω) (m (b,0)))[(P1647.pc (D.A b).p (D.A b).ω (D.A b).h (D.A b).m i (.bridge (m (b,0)) ε) j).first]? = some e₁ := k3
    rw [k2] at k3
    cases h6.symm.trans k3
    cases hs : e'.step with
    | bridge s k => exact ⟨s, k, rfl⟩
    | face s runs => exact (k4 s runs hs).elim
  obtain ⟨σ', hσ⟩ := P1647.bridge_side (D.E b).seen.set hi ha hj (by
    filter_upwards [J, Br] with j ⟨c, z, e, h1, _, _, h2, _⟩ h3
    obtain ⟨s', k, h4⟩ := h3 z e h2
    exact ⟨c, z, e, s', k, h1, h2, h4⟩) (J.mono fun j ⟨_, _, _, _, _, h, _⟩ => h)
  refine ⟨⟨i, r, hi, ha, hj, ?_⟩, i, r, σ', hi, ha, hj, ?_⟩
  · filter_upwards [B, Br] with j ⟨z, e, h1⟩ h2
    obtain ⟨s', k, h3⟩ := h2 z e h1.1
    exact ⟨z, e, s', k, h1, h3⟩
  · filter_upwards [B, hσ, hk, hk.before, hA] with j ⟨z, e, h1⟩ h2 ⟨h3, _⟩ h4 h5
    obtain ⟨k, h6⟩ := h2 z e h1.1
    obtain ⟨e', c1, -, -, c2⟩ := child_rel h5 h3
    have h7 := h1.1.2
    have h8 : requestStep ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (mosaicRequests (D.A b).h) (D.A b).m (m (b,0)) (.beforeJump i) = birthStep ((D.A b).p.finite j (D.A b).ω) (m (b,0)) (s (b,0)) := h4.1
    have h9 : requestStep ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (mosaicRequests (D.A b).h) (D.A b).m (m (b,0)) (.afterJump i) = birthStep ((D.A b).p.finite j (D.A b).ω) (m (b,0)) (s (b,0)) + 1 := h4.2
    rw [h8, c1] at h7
    cases h7
    obtain ⟨d1, d2, d3, -⟩ := c2 σ' k h6
    obtain ⟨d, hd⟩ := h3
    unfold lowAt
    rw [h8, h9, P965.low_self, P965.low_self, d2]
    have : rimLen ((D.A b).p.finite j (D.A b).ω) (kid m s (b,0)) = k := by
      have hd' : mosaicCaller ((D.A b).p.finite j (D.A b).ω) (kid m s (b,0)) = some d := hd
      rw [rimLen, hd']; exact congrArg _ (d3 d hd)
    rw [this]; push_cast [Nat.cast_sub (show k + 2 ≤ _ from d1), Nat.sub_sub]
    ring

/-- A line of the family is a line of designated bridges on each side. -/
theorem line_side {L : List (D.world.ι → S12.Address)} (h : BLine D.world L) (b : Bool) : P1886.Line (P1886.Link (D.A b).p (D.A b).ω (D.A b).h (D.A b).m) (L.map fun n => n (b,0)) ∧ ∀ n ∈ L, D.Cal n := by
  induction h with
  | one h => exact ⟨.one _, fun n hn => by rw [List.mem_singleton.1 hn]; exact h⟩
  | cons h1 h2 h3 _ _ K ih =>
    exact ⟨.cons ih.1 (link h3 K h2.1 b), fun n hn => (List.mem_cons.1 hn).elim (fun e => e ▸ h3) (ih.2 n)⟩

theorem here_cal (hn : D.Cal n) (b : Bool) : P1645.Here (D.A b).p (D.A b).ω (n (b,0)) := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn; exact Duo.here hr hk b

/-- Different callers of a line have different names. -/
theorem line_inj {L : List (D.world.ι → S12.Address)} (h : BLine D.world L) (z : Bool × ℕ) : ∀ a ∈ L, ∀ a' ∈ L, a z = a' z → a = a' := by
  induction h with
  | one _ => intro a ha a' ha' _; rw [List.mem_singleton.1 ha, List.mem_singleton.1 ha']
  | @cons m L s _ _ _ h1 h2 h3 h4 h5 K ih =>
    have hl := BLine.length (.cons h1 h2 h3 h4 h5 K) z _ _ rfl
    intro a ha a' ha' e
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 ha' with rfl | ha'
    · rfl
    · exact absurd (congrArg List.length e).symm (hl a' ha').ne
    · exact absurd (congrArg List.length e) (hl a ha).ne
    · exact ih a ha a' ha' e

/-- Coefficients on names. -/
def coef (D : Duo) (L : List (D.world.ι → S12.Address)) (g : (D.world.ι → S12.Address) → ℤ) (b : Bool) (a : S12.Address) : ℤ :=
  if h : ∃ n : D.world.ι → S12.Address, n ∈ L ∧ n (b,0) = a then g h.choose else 0

theorem coef_eq {L : List (D.world.ι → S12.Address)} (h : BLine D.world L) (g : (D.world.ι → S12.Address) → ℤ) (b : Bool) {n} (hn : n ∈ L) : coef D L g b (n (b,0)) = g n := by
  have h0 : ∃ n' : D.world.ι → S12.Address, n' ∈ L ∧ n' (b,0) = n (b,0) := ⟨n, hn, rfl⟩
  unfold coef; rw [dite_eq_left h0]
  exact congrArg g (line_inj h (b,0) _ h0.choose_spec.1 _ hn h0.choose_spec.2)

theorem coef_le {L : List (D.world.ι → S12.Address)} {g : (D.world.ι → S12.Address) → ℤ} {B : ℤ} (h0 : 0 ≤ B) (hg : ∀ a, |g a| ≤ B) (b : Bool) (a : S12.Address) : -B ≤ coef D L g b a ∧ coef D L g b a ≤ B := by
  unfold coef; split_ifs
  · exact abs_le.1 (hg _)
  · omega

theorem rs_rsum {L : List (D.world.ι → S12.Address)} (h : BLine D.world L) (g : (D.world.ι → S12.Address) → ℤ) (b : Bool) (j : ℕ) :
    rs D.world L g (b,j) = P1886.rsum ((D.A b).p.finite j (D.A b).ω) (L.map fun n => n (b,0)) (coef D L g b) := by
  unfold rs P1886.rsum
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
  have e1 := coef_eq h g b hn
  have e2 := const_z ((line_side h b).2 n hn) (b,j)
  change g n * rimLen _ (n (b,j)) = coef D L g b (n (b,0)) * rimLen _ (n (b,0))
  rw [e1, e2]; rfl

/-- The perimeter from the first frame. -/
theorem start_len (hn : D.Rd n) : ∀ᶠ z in D.F, rimLen (D.world.x z) (n z) = len D.world n (fun _ => 0) .left z + len D.world n (fun _ => 0) .right z + 2 := by
  have hn' : D.world.Rd n := hn
  filter_upwards [D.ctx.first hn'] with z ⟨_, R, T, S, F⟩
  have h1 := F.len
  change rimLen (D.world.x z) (n z) = (sideLen _ _ _ _ : ℤ) + (sideLen _ _ _ _ : ℤ) + 2
  rw [F.rim_eq, h1]; push_cast; ring

variable (G : ∀ b, P1338.Good (D.A b).p (D.A b).ω (D.A b).h (D.A b).m)
include G

/-- **Perimeters of a line are independent.** -/
theorem free_line {L} (h : BLine D.world L) {g : (D.world.ι → S12.Address) → ℤ} (hg : ∀ a, |g a| ≤ 4) : Settles D.F fun z => rs D.world L g z = 0 := by
  have key : ∀ᶠ z in D.F, rs D.world L g z = 0 ↔ ∀ n ∈ L, g n = 0 := Duo.of_top fun b => by
    have := P1886.line_free (G b) (line_side h b).1 (fun a ha => by obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha; exact here_cal ((line_side h b).2 n hn) b)
    filter_upwards [this] with j hj
    rw [rs_rsum h]
    constructor
    · intro h0 n hn
      rw [← coef_eq h g b hn]
      exact hj _ (coef_le (by norm_num) hg b) (.inl h0) _ (List.mem_map.2 ⟨n, hn, rfl⟩)
    · intro h0
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
      have e1 := coef_eq h g b hn
      change coef D L g b (n (b,0)) * _ = 0
      rw [e1, h0 n hn, zero_mul]
  exact (P2115.Settles.const _).congr key
omit G

/-- Whether a side has its first length again agrees in both sequences. -/
theorem again (hn : D.Rd n) {t : Bool × ℕ → ℕ} (ht : D.Cut n t) (s : F14.Side) : Settles D.F fun z => len D.world n t s z = len D.world n (fun _ => 0) s z := by
  obtain ⟨τ, rfl, h⟩ := ht
  obtain ⟨⟨i, k, r, hr, hk, rfl⟩, he⟩ := hn
  have a1 : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.low s τ τ τ) (D.name i k z) (.side s τ) (P965.low (D.Z z).x (D.name i k z) (D.tick τ z) (D.tick τ z) s) := by
    filter_upwards [he, h] with z h1 h2 using .low h1 h2 h2 h2 le_rfl le_rfl
  have a2 : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.low s .start τ τ) (D.name i k z) (.side s τ) (P965.low (D.Z z).x (D.name i k z) 0 (D.tick τ z) s) := by
    filter_upwards [he, h] with z h1 h2 using .low h1 trivial h2 h2 (Nat.zero_le _) le_rfl
  have a3 : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.low s .start τ .start) (D.name i k z) (.side s .start) (P965.low (D.Z z).x (D.name i k z) 0 (D.tick τ z) s) := by
    filter_upwards [he, h] with z h1 h2 using .low h1 trivial h2 trivial le_rfl (Nat.zero_le _)
  have a4 : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.low s .start .start .start) (D.name i k z) (.side s .start) (P965.low (D.Z z).x (D.name i k z) 0 0 s) := by
    filter_upwards [he] with z h1 using .low h1 trivial trivial trivial le_rfl le_rfl
  refine Duo.settle ((Duo.arcs a1 a2 a3 a4 (.inr (by simp)) 0).mono fun j R => ?_)
  simp only [P965.low_self] at R
  have e : ∀ b, len D.world (D.name i k) (D.tick τ) s (b,j) - len D.world (D.name i k) (fun _ => 0) s (b,j) = ((sideLen (D.Z (b,j)).x (D.name i k (b,j)) (D.tick τ (b,j)) s : ℕ) : ℤ) -
      (sideLen (D.Z (b,j)).x (D.name i k (b,j)) 0 s : ℕ) := fun b => rfl
  constructor
  · intro h0
    have := e false; have := e true; have := R false (by rw [abs_le]; push_cast; constructor <;> omega)
    omega
  · intro h0
    have := e false; have := e true; have := R true (by rw [abs_le]; push_cast; constructor <;> omega)
    omega

theorem far_num {a b a' b' r r' p : ℤ} (h1 : a + b + 2 + r = 0 → a = a' ∧ b = b') (h2 : p = a' + b' + 2) (h3 : r' = r + p) : a + b + 2 + r = 0 ↔ (a = a' ∧ b = b') ∧ r' = 0 :=
  ⟨fun h => ⟨h1 h, by have := h1 h; omega⟩, fun h => by omega⟩

include G
/-- **The family is free.** -/
theorem free : Free D.world where
  line L h g hg := free_line G h fun a => (hg a).trans (by norm_num)
  far n L h hn t ht g hg := by
    have hr := h.notMem
    set g' := Function.update g n (g n + 1) with hg'
    have S1 := free_line G h (g := g') fun a : D.world.ι → S12.Address => by
      by_cases ha : a = n
      · subst ha; rw [hg', Function.update_self]; exact (abs_add_le _ _).trans (by have := hg a; simp; omega)
      · rw [hg', Function.update_of_ne ha]; exact (hg a).trans (by norm_num)
    have e : ∀ z, rs D.world (n :: L) g' z = rs D.world (n :: L) g z + rimLen (D.world.x z) (n z) := fun z => by
      rw [hg', rs_cons hr, show rs D.world (n :: L) g z = g n * rimLen (D.world.x z) (n z) + rs D.world L g z from by simp [rs]]; ring
    refine (((again hn ht .left).and (again hn ht .right)).and S1).congr ?_
    have hc : ∀ᶠ z in D.F, len D.world n t .left z + len D.world n t .right z + 2 + rs D.world (n :: L) g z = 0 → len D.world n t .left z = len D.world n (fun _ => 0) .left z ∧
        len D.world n t .right z = len D.world n (fun _ => 0) .right z := by
      obtain ⟨τ, rfl, hτ⟩ := ht
      refine D.ev.2 fun b => ?_
      obtain ⟨u, h1, h2⟩ := Duo.tick_time b (a := n (b,0)) (τ := τ) (by
        have := hn.1
        obtain ⟨i, k, r, -, -, rfl⟩ := this
        exact Duo.side_tick hτ b)
      have := P1886.cut_free (G b) (line_side h b).1 (fun a ha => by obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (show a ∈ (n :: L).map fun n => n (b,0) from ha); exact here_cal ((line_side h b).2 n hn) b) h1
      filter_upwards [D.up this, D.up h2] with j h3 h4 h5
      have h6 : D.tick τ (b,j) = requestStep ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (mosaicRequests (D.A b).h) (D.A b).m (n (b,0)) u := h4
      rw [rs_rsum h] at h5
      have h7 := h3 _ (coef_le (L := n :: L) (by norm_num) (fun a => (hg a).trans (by norm_num)) b)
      unfold lowAt at h7
      rw [← h6, P965.low_self, P965.low_self] at h7
      have h8 := h7 (by
        rw [← h5]; unfold len; rw [const_z hn.1 (b,j)]; rfl)
      unfold len; rw [const_z hn.1 (b,j)]; exact h8
    filter_upwards [hc, start_len hn] with z h1 h2
    exact far_num h1 h2 (e z)

end CriticalFK.P2116
