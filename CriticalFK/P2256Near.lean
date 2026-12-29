import CriticalFK.P2256Step
import CriticalFK.P2255Limit

/-! P2256, part 4: the list X of one side at the end of the passage, compared with the rims and sides of the callers below (`P2253.Good`: close in X means close there; `P2255.Far`: the two distances differ by 0 or by one of finitely many numbers which are
of the order of the scale). The numbers are readings which were fixed before the caller began, and none of them is cancelled by the length of its rim. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P799 P961 P965 P1645 P872 P1647 P2254
open P1680 (Parent)
open P2253 (Good)
open P2255 (Far Soon grow)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ n' : S12.Address} {h : ℕ} {X : ℕ → List ℕ}

/-- Values of finitely many readings. -/
def offs (F : List (ℕ → ℤ)) (j : ℕ) : Set ℤ := {c | ∃ q ∈ F, c = q j}

def next (F : List (ℕ → ℤ)) (r : ℕ → ℤ) : List (ℕ → ℤ) := F.flatMap fun q => [q, fun j => q j + r j, fun j => q j - r j]

theorem offs_next (F : List (ℕ → ℤ)) (r : ℕ → ℤ) (j : ℕ) : offs (next F r) j = grow (offs F j) (r j) := by
  ext c
  simp only [offs, next, grow, mem_ofPred_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨q, h, rfl | rfl | rfl⟩, rfl⟩
    exacts [⟨_, ⟨_, h, rfl⟩, .inl rfl⟩, ⟨_, ⟨_, h, rfl⟩, .inr (.inl rfl)⟩, ⟨_, ⟨_, h, rfl⟩, .inr (.inr rfl)⟩]
  · rintro ⟨_, ⟨q, h, rfl⟩, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨q, h, .inl rfl⟩, rfl⟩, ⟨_, ⟨q, h, .inr (.inl rfl)⟩, rfl⟩, ⟨_, ⟨q, h, .inr (.inr rfl)⟩, rfl⟩]

/-- A reading which is not constant is far from 0. -/
theorem far_zero {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} (h : Tame P y) (h0 : ¬ Fixed y) : Soon P fun j w => (w : ℤ) < |y j| := by
  rcases h with h | ⟨c, hc, h⟩
  · exact (h0 h).elim
  · exact Soon.gap hP h hc

/-- **The rim of `n`**: X is old there, close labels stay close, and the distances agree up to the numbers of F. -/
structure Tied (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (X : ℕ → List ℕ) (n : S12.Address) (F : List (ℕ → ℤ)) : Prop where
  old : ∀ q ∈ F, ∃ n₁, Parent p ω h m n₁ n ∧ K0 p ω h m n₁ q
  new : ∀ q ∈ F, (¬ Fixed fun j => rimLen (p.finite j ω) n + q j) ∧ ¬ Fixed fun j => rimLen (p.finite j ω) n - q j
  near : Soon p.scale fun j w => ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ OldBoundary (X j) c.disk ∧ Far w (offs F j) (X j) c.disk.boundary ∧ Good w (X j) c.disk.boundary

/-- The same for the sides of `n` at the cut `t`. -/
structure Bound (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (X : ℕ → List ℕ) (n : S12.Address) (t : MosaicTime) (F : List (ℕ → ℤ)) : Prop where
  old : ∀ q ∈ F, (∀ᶠ j in atTop, q j = 0) ∨ ∃ n₁, Parent p ω h m n₁ n ∧ K0 p ω h m n₁ q
  near : Soon p.scale fun j w => ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ OldBoundary (X j) z.disk ∧
    ∀ s, Far w (offs F j) (X j) (z.frame.sideList s) ∧ Good w (X j) (z.frame.sideList s)

theorem Soon.ev {P : ℕ → ℝ} {q : ℕ → ℕ → Prop} (h : Soon P q) {r : ℕ → Prop} (h' : ∀ᶠ j in atTop, r j) : Soon P fun j w => q j w ∧ r j := by
  obtain ⟨δ, d, h⟩ := h
  exact ⟨δ, d, by filter_upwards [h, h'] with j a b w hw using ⟨a w hw, b⟩⟩

theorem Tied.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ ∀ d ∈ range c.disk.dart, sideNumber d ∉ X j) : Tied p ω h m X n [] := by
  refine ⟨by simp, by simp, .of (hl.mono fun j ⟨c, h1, h2, h3⟩ w => ?_)⟩
  have h4 : ∀ v ∈ X j, v ∉ c.disk.boundary := fun v hv hm => by
    obtain ⟨d, h7, h8⟩ := slot_of hm
    exact h3 d h7 (h8 ▸ hv)
  exact ⟨c, h1, h2, fun d hd => (h3 _ ⟨d, rfl⟩ hd).elim, .none h4, .none h4⟩

/-- **Later cuts.** -/
theorem Bound.move {t t' : MosaicTime} {F : List (ℕ → ℤ)} (B : Bound p ω h m X n t F) (hl : Live p ω h m n t') (hle : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n t' j) : Bound p ω h m X n t' F := by
  refine ⟨B.old, (Soon.ev B.near (hl.and hle)).mono fun j w ⟨⟨c, z, h1, h2, h3, h4, h5⟩, ⟨c', z', _, _, h6⟩, h7⟩ => ?_⟩
  exact ⟨c, z', h1, h2, h6, old_state h1 h7 h3 h6 h4, fun s => ⟨P2255.side_step h1 h2 h7 h3 h6 h4 (h5 s).1, P2253.side_step h1 h2 h7 h3 h6 h4 (h5 s).2⟩⟩

variable (E : Gem p ω h m)
include E

/-- **From the rim to the sides.** -/
theorem Tied.start {F : List (ℕ → ℤ)} (B : Tied p ω h m X n F) (hn : Here p ω n) : Bound p ω h m X n .start (next F fun j => rimLen (p.finite j ω) n) := by
  have P := E.gen.scale
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨q', h', hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨n₁, H, k⟩ := B.old q' h'
    have kN : K0 p ω h m n₁ fun j => rimLen (p.finite j ω) n := H.rim E.gen.site.ready
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    exacts [.inr ⟨n₁, H, k⟩, .inr ⟨n₁, H, k.add kN⟩, .inr ⟨n₁, H, k.sub kN⟩]
  · obtain ⟨l, hl, hlim⟩ := rim_limit E.gen.site.ready hn
    have big : ∀ s : F14.Side, Soon p.scale fun j w => (w : ℤ) < |lw p ω h m n s .start .start j| := fun s => by
      obtain ⟨c, hc, h⟩ := E.gen.pos n s .start .start hn (.one .start)
      exact Soon.gap P h hc.ne'
    have wide : Soon p.scale fun j w => ∀ q ∈ F, (w : ℤ) < |q j + rimLen (p.finite j ω) n| ∧ (w : ℤ) < |q j - rimLen (p.finite j ω) n| := Soon.list (r := fun q j w => (w : ℤ) < |q j + rimLen (p.finite j ω) n| ∧ (w : ℤ) < |q j - rimLen (p.finite j ω) n|) P F fun q hq => by
      obtain ⟨n₁, H, k⟩ := B.old q hq
      have kN : K0 p ω h m n₁ fun j => rimLen (p.finite j ω) n := H.rim E.gen.site.ready
      refine ((far_zero P (E.gen.tame _ _ (kN.add k)) (B.new q hq).1).and P (far_zero P (E.gen.tame _ _ (kN.sub k)) (B.new q hq).2)).mono fun j w ⟨a, b⟩ => ⟨by rwa [add_comm], by rwa [abs_sub_comm]⟩
    refine ((B.near.and P wide).and P ((big .left).and P (big .right))).mono ?_
    rintro j w ⟨⟨⟨c, h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩
    obtain ⟨z, R, hd⟩ := rim_of h1 h2
    have hS : OldBoundary (X j) z.disk := hd ▸ h3
    have sd : ∀ s, w < sideLen (p.finite j ω) n 0 s := fun s => by
      have e : ∀ s, lw p ω h m n s .start .start j = sideLen (p.finite j ω) n 0 s := fun s => by rw [lw_len]; rfl
      rw [e, abs_of_nonneg (Int.natCast_nonneg _)] at h7 h8
      cases s
      · exact_mod_cast h7
      · exact_mod_cast h8
    have per := R.per
    have s1 := sd .left
    have sub : ∀ (s : F14.Side), ∀ v ∈ X j, v ∈ z.frame.sideList s → v ∈ c.disk.boundary := fun s v _ hv => by
      have := P2253.side_bd (valid_state h1 h2 R.state) hv
      rwa [R.bd] at this
    refine ⟨c, z, h1, h2, R.state, hS, fun s => ⟨?_, h5.trans (P2253.rim_side R sd s) (sub s)⟩⟩
    rw [offs_next]
    refine h4.trans (P2255.rim_side R (by omega) s) (sub s) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact h6 q hq

/-- **To the rim of a bridge child.** -/
theorem Bound.child {i : ℕ} {s : F14.Side} {F : List (ℕ → ℤ)} (B : Bound p ω h m X n (.beforeJump i) F) (J : Turn p ω h m n s i) (hn' : Here p ω n') (H : Parent p ω h m n n')
    (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e) (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (e : ∀ᶠ j in atTop, rimLen (p.finite j ω) n' = lw p ω h m n s (.beforeJump i) (.beforeJump i) j - lw p ω h m n s (.afterJump i) (.afterJump i) j - 2) : Tied p ω h m X n' F := by
  have P := E.gen.scale
  have C := cls0 E.gen n
  obtain ⟨l, hl0, hlim⟩ := rim_limit E.gen.site.ready hn'
  have kN : K0 p ω h m n fun j => rimLen (p.finite j ω) n' := H.rim E.gen.site.ready
  have nof : ¬ Fixed fun j => rimLen (p.finite j ω) n' := fun ⟨c, hc⟩ => by
    have := tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (c:ℝ))).div_atTop P |>.congr' (hc.mono fun j hj => by simp only [hj]))
    exact hl0.ne' this
  refine ⟨fun q hq => ⟨n, H, ?_⟩, fun q hq => ?_, ?_⟩
  · rcases B.old q hq with h | ⟨n₁, H₁, k⟩
    · exact C.congr (C.const 0) (h.mono fun j hj => hj.symm)
    · exact up_of H₁ k
  · rcases B.old q hq with h | ⟨n₁, H₁, k⟩
    · exact ⟨fun ⟨c, hc⟩ => nof ⟨c, by filter_upwards [hc, h] with j a b; omega⟩, fun ⟨c, hc⟩ => nof ⟨c, by filter_upwards [hc, h] with j a b; omega⟩⟩
    · have C₁ := cls0 E.gen n₁
      have key := fun A (hA : K0 p ω h m n₁ A) => land_free E H₁ hA J (e := -1) (s' := s) (.one J.before) fun _ => J.moves
      constructor
      · rintro ⟨c, hc⟩
        exact key q k ⟨-c - 2, by filter_upwards [hc, e] with j a b; linarith⟩
      · rintro ⟨c, hc⟩
        exact key _ (C₁.sub (C₁.const 0) k) ⟨-c - 2, by filter_upwards [hc, e] with j a b; linarith⟩
  · refine (Soon.ev B.near (hb.and hl)).mono ?_
    rintro j w ⟨⟨c, z, h1, h2, h3, h4, h5⟩, ⟨z', e', h6, c', h7, h8⟩, h9⟩
    cases h3.symm.trans h6.1
    cases h1.symm.trans h7
    have r1 := P2255.side_child h1 h3 h6.2 h4 fun s => (h5 s).1
    have r2 := P2253.side_child h1 h3 h6.2 h4 fun s => (h5 s).2
    refine ⟨_, h8, h9, ?_⟩
    rw [P505.detachedCaller_disk]
    exact ⟨r1.1, r1.2, r2.2⟩

end CriticalFK.P2256
