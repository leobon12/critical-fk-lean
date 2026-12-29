import CriticalFK.P2256Eats
import CriticalFK.P2256Off

/-! P2256, part 12: a side which the active slot does not continue, in the limit: at the start with source 0 (`lone_start`), after a jump of the other side (`lone_jump`). A labelled active slot and a long arc on this side are not near each other. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P1680 (Parent)
open P2180 (Con LongRun Lim sg)
open P2255 (Soon Far dr)
open P2253 (Good)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)} {X : ℕ → List ℕ} {s s' : F14.Side}

/-- What T reads from a side, with a number that is not 0. -/
theorem Eats.ext {t : MosaicTime} (B : Eats p ω h m n s t T) : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ d b : ℕ, Con (S j) (T j) d b →
    (0 < b → Ext z.frame s (S j) ((z.frame.sideList s).length + 1 - b) d) ∧ (b = 0 → Has (S j) z.frame.active d) := by
  obtain ⟨u, -, -, hT⟩ := B
  filter_upwards [hT] with j k z hz d b ⟨v, h1, h2⟩
  rcases (k z hz v b).1 h2 with ⟨rfl, rfl⟩ | ⟨h3, h4, ⟨h5, rfl⟩ | ⟨q, h5, h6⟩⟩
  · exact ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨d, rfl, h1⟩⟩
  · exact ⟨fun _ => .inl ⟨h5, d, rfl, h1⟩, fun h => by omega⟩
  · exact ⟨fun _ => .inr ⟨q, v, d, by omega, rfl, h6, h1⟩, fun h => by omega⟩

variable (E : Gem p ω h m)
include E

omit E in
/-- The numbers of S are the distances from the end of X. -/
def Tally (S : ℕ → List (ℕ × ℕ)) (X : ℕ → List ℕ) : Prop := ∀ᶠ j in atTop, ∀ v d : ℕ, (v, d) ∈ S j → 1 ≤ d → ∃ q : ℕ, q + d = (X j).length ∧ (X j)[q]? = some v

theorem big_low (hn : Here p ω n) {s : F14.Side} {t u : MosaicTime} (W : Wn p ω h m n t u) : Soon p.scale fun j w => (w : ℤ) < lw p ω h m n s t u j := by
  obtain ⟨c, hc, h1⟩ := E.gen.pos n s t u hn W
  refine (Soon.gap E.gen.scale h1 hc.ne').mono fun j w h2 => ?_
  rwa [abs_of_nonneg (show (0:ℤ) ≤ lw p ω h m n s t u j from Int.natCast_nonneg _)] at h2

omit E in
/-- Neighbours of a long arc with numbers that are not 0, on a side at the cut t. -/
theorem run_step {t : MosaicTime} {σ : Bool} {d b : ℕ → ℕ} (hP : Tendsto p.scale atTop atTop) (B : Eats p ω h m n s t T) (hr : LongRun p.scale S T σ d b) : ∃ e f : ℕ → ℕ,
    ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → 0 < f j ∧ |(e j : ℤ) - d j| ≤ 1 ∧ (f j : ℤ) = b j + sg σ * ((e j : ℤ) - d j) ∧ Ext z.frame s (S j) ((z.frame.sideList s).length + 1 - f j) (e j) ∧
      ∃ e' f' : ℕ, 0 < f' ∧ |(e' : ℤ) - e j| = 1 ∧ (f' : ℤ) = f j + sg σ * ((e' : ℤ) - e j) ∧ Ext z.frame s (S j) ((z.frame.sideList s).length + 1 - f') e' := by
  obtain ⟨e, f, h1⟩ := LongRun.step hP hr
  refine ⟨e, f, ?_⟩
  filter_upwards [h1, B.ext (S := S)] with j ⟨k1, k2, k3, k4, e', f', k5, k6, k7, k8⟩ k9 z hz
  exact ⟨k2, k3, k4, (k9 z hz _ _ k1).1 k2, e', f', k6, k7, k8, (k9 z hz _ _ k5).1 k6⟩

/-- The numbers of F are not near the length of the rim. -/
theorem rim_wide {F : List (ℕ → ℤ)} (U : Tied p ω h m X n F) : Soon p.scale fun j w => ∀ q ∈ F, (w : ℤ) < |rimLen (p.finite j ω) n + q j| ∧ (w : ℤ) < |rimLen (p.finite j ω) n - q j| := by
  have P := E.gen.scale
  refine Soon.list (r := fun (q : ℕ → ℤ) j w => (w : ℤ) < |rimLen (p.finite j ω) n + q j| ∧ (w : ℤ) < |rimLen (p.finite j ω) n - q j|) P F fun q hq => ?_
  obtain ⟨n₁, H, k⟩ := U.old q hq
  have kN : K0 p ω h m n₁ fun j => rimLen (p.finite j ω) n := H.rim E.gen.site.ready
  have a := far_zero P (E.gen.tame _ _ (kN.add k)) (U.new q hq).1
  have b := far_zero P (E.gen.tame _ _ (kN.sub k)) (U.new q hq).2
  exact (a.and P b).mono fun j w h => h

/-- The lengths of the two sides after a jump of the side s, against the numbers of F. -/
theorem jump_wide {F : List (ℕ → ℤ)} (U : Tied p ω h m X n F) {i : ℕ} (J : Turn p ω h m n s i) (hs : s' ≠ s) : Soon p.scale fun j w => ∀ q ∈ F, ∀ a ∈ ([-1, 0, 1] : List ℤ),
    (w : ℤ) < |lw p ω h m n s (.afterJump i) (.afterJump i) j + lw p ω h m n s' (.afterJump i) (.afterJump i) j + 2 - a * rimLen (p.finite j ω) n - q j| ∧
      (w : ℤ) < |lw p ω h m n s (.afterJump i) (.afterJump i) j + lw p ω h m n s' (.afterJump i) (.afterJump i) j + 2 - a * rimLen (p.finite j ω) n + q j| := by
  have P := E.gen.scale
  refine Soon.list (r := fun (q : ℕ → ℤ) j w => ∀ a ∈ ([-1, 0, 1] : List ℤ), (w : ℤ) < |lw p ω h m n s (.afterJump i) (.afterJump i) j + lw p ω h m n s' (.afterJump i) (.afterJump i) j + 2 - a * rimLen (p.finite j ω) n - q j| ∧
      (w : ℤ) < |lw p ω h m n s (.afterJump i) (.afterJump i) j + lw p ω h m n s' (.afterJump i) (.afterJump i) j + 2 - a * rimLen (p.finite j ω) n + q j|) P F fun q hq => ?_
  refine Soon.list (r := fun (a : ℤ) j w => (w : ℤ) < |lw p ω h m n s (.afterJump i) (.afterJump i) j + lw p ω h m n s' (.afterJump i) (.afterJump i) j + 2 - a * rimLen (p.finite j ω) n - q j| ∧
      (w : ℤ) < |lw p ω h m n s (.afterJump i) (.afterJump i) j + lw p ω h m n s' (.afterJump i) (.afterJump i) j + 2 - a * rimLen (p.finite j ω) n + q j|) P _ fun a _ => ?_
  obtain ⟨n₁, H, k⟩ := U.old q hq
  have C := cls0 E.gen n
  have C₁ := cls0 E.gen n₁
  have kN : K0 p ω h m n₁ fun j => a * rimLen (p.finite j ω) n := (H.rim E.gen.site.ready).zsmul a
  have one : ∀ {A : ℕ → ℤ}, K0 p ω h m n₁ A → Soon p.scale fun j w => (w : ℤ) < |lw p ω h m n s (.afterJump i) (.afterJump i) j + 1 * lw p ω h m n s' (.afterJump i) (.afterJump i) j - A j| := fun {A} hA =>
    far_zero P (E.gen.tame n _ (C.sub (C.add (.low J.after J.after) ((Seen.low J.after J.after).zsmul 1)) (up_of H hA))) (land_free E H hA J (e := 1) (s' := s') (.one J.after) fun h => (hs h).elim)
  have a1 := one (C₁.addc (C₁.add kN k) (-2))
  have a2 := one (C₁.addc (C₁.sub kN k) (-2))
  refine (a1.and P a2).mono fun j w h => ⟨h.1.trans_eq (congrArg _ (by ring)), h.2.trans_eq (congrArg _ (by ring))⟩

/-- **The right side at the start of a caller with source 0.** -/
theorem lone_start (A : Ringed p ω h m X S n) (hX : Tally S X) (h0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) (B : Eats p ω h m n .right .start T) {σ : Bool} {d' d b : ℕ → ℕ}
    (hd : ∀ᶠ j in atTop, Con (S j) (T j) (d' j) 0) (hr : LongRun p.scale S T σ d b) (near : Lim p.scale (fun j => (b j : ℤ) - sg σ * ((d j : ℤ) - d' j)) 0 ∨ Lim p.scale (fun j => (d j : ℤ) - d' j) 0) : False := by
  have P := E.gen.scale
  have hn : Here p ω n := A.rimmed.rim.here
  obtain ⟨e, f, hs⟩ := run_step P B hr
  obtain ⟨F, U⟩ := A.tied
  have wide : Soon p.scale fun j w => ∀ q ∈ F, (w : ℤ) < |rimLen (p.finite j ω) n + q j| ∧ (w : ℤ) < |rimLen (p.finite j ω) n - q j| := rim_wide E U
  have W0 : Wn p ω h m n .start .start := .one .start
  obtain ⟨j, ⟨w, w2, hw, ⟨⟨c', g1, -, -, g2, g3⟩, g4⟩, g5⟩, k1, k2, ⟨c, z, k3, k4, k5, -, R⟩, k6, k7, k8, k9⟩ :=
    ((Soon.small P ((U.near.and P wide).and P (big_low E hn (s := .left) W0)) near).and_eventually (hd.and (hs.and ((rims A).and (h0.and (hX.and (A.one.and (B.ext (S := S))))))))).exists
  have ec := Option.some.inj (g1.symm.trans k3)
  rw [ec] at g2 g3
  obtain ⟨m0, m1, m2, m3, e', f', m4, m5, m6, m7⟩ := k2 z k5
  rw [lw_len, sideLen_eq k5] at g5
  refine start_off R k6 g2 g3 k7 (fun k d hk => k8 c k3 k d hk) w2 (sg_abs σ) ((k9 z k5 _ _ k1).2 rfl) m3 m7 m5 m6 (by omega) ?_ (near_step m1 m2 hw)
  rintro _ ⟨q, hq, rfl⟩
  exact (g4 q hq).symm

/-- **The other side after a jump** of a caller below the passage. -/
theorem lone_jump (A : Ringed p ω h m X S n) (hX : Tally S X) {i : ℕ} (J : Turn p ω h m n s i) (hl : Live p ω h m n (.afterJump i)) (hl' : Live p ω h m n (.beforeJump i)) (hs : s' ≠ s)
    (act : ∀ᶠ j in atTop, ∀ y z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some y → mosaicState (p.finite j ω) n (stp p ω h m n (.afterJump i) j) = some z →
      (z.frame.active ∈ Lb (S j) → (y.frame.sideList s)[(z.frame.sideList s).length]? = some z.frame.active))
    (B : Eats p ω h m n s' (.afterJump i) T) {σ : Bool} {d' d b : ℕ → ℕ}
    (hd : ∀ᶠ j in atTop, Con (S j) (T j) (d' j) 0) (hr : LongRun p.scale S T σ d b) (near : Lim p.scale (fun j => (b j : ℤ) - sg σ * ((d j : ℤ) - d' j)) 0 ∨ Lim p.scale (fun j => (d j : ℤ) - d' j) 0) : False := by
  have P := E.gen.scale
  have hn : Here p ω n := A.rimmed.rim.here
  obtain ⟨e, f, hs1⟩ := run_step P B hr
  have O := A.anch E
  obtain ⟨F, U⟩ := A.tied
  have W0 : Wn p ω h m n .start .start := .one .start
  have W1 : Wn p ω h m n (.afterJump i) (.afterJump i) := .one J.after
  -- the active slot at the start
  have old : ∀ᶠ j in atTop, ∀ c z0 z, mosaicCaller (p.finite j ω) n = some c → 0 < (mosaicTrace (p.finite j ω) n).length → mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z0 →
      mosaicState (p.finite j ω) n (stp p ω h m n (.afterJump i) j) = some z →
      (∀ d, Has (S j) z.frame.active d → Ext z0.frame s (S j) ((z.frame.sideList s).length + 1) d) ∧ ∀ s k d, Ext z.frame s (S j) k d → Ext z0.frame s (S j) k d := by
    filter_upwards [act, hl', O.mine.anch.old, J.next] with j k1 ⟨_, y, _, _, k2⟩ k3 k4 c z0 z r1 r2 r3 r4
    have o0 := (AtS.iff r3).1 k3
    refine ⟨fun d ⟨e, he, h1⟩ => ?_, fun s k d h1 => ((ext_later r1 r2 (Nat.zero_le _) r3 r4 o0 s k d).1 h1).1⟩
    have h2 := k1 y z k2 r4 (List.mem_map.2 ⟨_, h1, rfl⟩)
    refine ((ext_later r1 r2 (Nat.zero_le _) r3 k2 o0 s _ d).1 (.inr ?_)).1
    rw [add_sub_cancel_right, rel_nat]
    exact ⟨_, h2, e, he, h1⟩
  -- the numbers which are excluded
  have wide := jump_wide E U J hs
  have down : Soon p.scale fun j w => (w : ℤ) < |lw p ω h m n s .start .start j - lw p ω h m n s (.afterJump i) (.afterJump i) j| := by
    rcases lows_clear (s := s) E.gen hn W0 W1 with h1 | ⟨c, hc, h1⟩
    · exfalso
      obtain ⟨j, k0, k1, ⟨c, z, k3, k4, k5, -, R⟩, k6, ⟨_, z', _, _, k7⟩, k8⟩ := (h1.and (hd.and ((rims A).and (old.and (hl.and (B.ext (S := S))))))).exists
      have h2 := (k6 c z z' k3 k4 k5 k7).1 _ ((k8 z' k7 _ _ k1).2 rfl)
      obtain ⟨_, _, _, _, h3⟩ := ext_place R h2
      dsimp only at k0
      rw [lw_len, lw_len, sideLen_eq k5, sideLen_eq k7] at k0
      rw [sideLen_eq R.state] at h3
      omega
    · exact Soon.gap P h1 hc.ne'
  obtain ⟨j, ⟨w, w2, hw, ⟨⟨⟨c', g1, -, -, g2, g3⟩, g4⟩, g5⟩, g6⟩, k1, k2, ⟨c, z, k3, k4, k5, -, R⟩, k6, ⟨_, z', _, _, k0⟩, k7, k8, k9⟩ :=
    ((Soon.small P (((U.near.and P wide).and P (big_low E hn (s := s) W1)).and P down) near).and_eventually (hd.and (hs1.and ((rims A).and (old.and (hl.and (hX.and (A.one.and (B.ext (S := S)))))))))).exists
  have ec := Option.some.inj (g1.symm.trans k3)
  rw [ec] at g2 g3
  obtain ⟨m0, m1, m2, m3, e', f', m4, m5, m6, m7⟩ := k2 z' k0
  obtain ⟨o1, o2⟩ := k6 c z z' k3 k4 k5 k0
  have ha := o1 _ ((k9 z' k0 _ _ k1).2 rfl)
  simp only [lw_len, sideLen_eq k5, sideLen_eq k0] at g4 g5 g6
  obtain ⟨_, _, _, _, h3⟩ := ext_place R ha
  rw [sideLen_eq R.state] at h3
  rw [abs_of_nonneg (by omega)] at g6
  refine jump_off (L := (z'.frame.sideList s).length) (K := (z'.frame.sideList s').length) R g2 g3 k7 (fun k d hk => k8 c k3 k d hk) w2 (sg_abs σ) hs ha (o2 _ _ _ m3) (o2 _ _ _ m7) m5 m6 (by omega)
    (by rw [sideLen_eq R.state]; exact g6) ?_ (near_step m1 m2 hw)
  rintro a ha _ ⟨q, hq, rfl⟩
  exact g4 q hq a (by simpa using ha)

end CriticalFK.P2256
