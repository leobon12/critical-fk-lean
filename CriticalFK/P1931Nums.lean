import CriticalFK.P1927Nums

/-! P1931: the numbers of the helper walks of two stages with one record, in integers. Signed inner distances `k` from the
label are compared through the anchors: `k - δ₀` on the left, `k + δ₁` on the right. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- Sizes in integers: `N`, `F` near and far radius, `κ` the oscillation, `d` the offset of the helper. -/
structure Sizes (e : PassageCase) (r P : ℝ) (N F κ d Λ : ℤ) : Prop where
  eN : N = seamNear e P
  eF : F = seamFar e P
  N0 : 1000 ≤ N
  far : 20 * N ≤ F + 40
  κ0 : 0 ≤ κ
  d0 : 0 ≤ d
  κN : 5 * κ ≤ N
  dN : 10 * d ≤ N
  dκ : d ≤ κ
  Λ0 : 10 * F + N ≤ Λ
  /-- small distances lie in the near arc -/
  near : ∀ k : ℤ, k ≤ 2*N - 2 → (k:ℝ) ≤ 2 * ((e.regime.v:ℝ)*P)
  farr : ∀ k : ℤ, F - N + 2 ≤ k → ((e.regime.D:ℝ) - (e.regime.v:ℝ))*P ≤ k
  arc : ∀ k : ℤ, |k| ≤ F → |(k:ℝ)| ≤ (e.regime.D:ℝ)*P
  arc' : ∀ k : ℤ, |(k:ℝ)| ≤ (e.regime.D:ℝ)*P → |k| ≤ F
  v0 : 0 < (e.regime.v:ℝ)*P

theorem sizes_large {e : PassageCase} (he : e.regime.Valid) : ∃ L : ℝ, ∀ r P : ℝ, L ≤ P → ∀ R, Big e r P → RegularRecord e r P R →
    ∃ N F κ d Λ, Sizes e r P N F κ d Λ ∧ κ = ⌊(e.regime.v:ℝ)/5*P⌋ ∧ d = ⌊(e.regime.v:ℝ)/10*P⌋ ∧ Λ = recordBound e P + N := by
  have g5 : (0:ℝ) < e.regime.v := by exact_mod_cast he.2.2.2.2.1
  have g6 : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast he.2.2.2.2.2.1
  refine ⟨1000/(e.regime.v:ℝ), fun r P hP R hb hR => ⟨seamNear e P, seamFar e P, _, _, _, ?_, rfl, rfl, rfl⟩⟩
  have P0 := hb.P0
  rw [div_le_iff₀ g5] at hP
  have vP : (1000:ℝ) ≤ e.regime.v * P := by linarith
  have DP : 20 * ((e.regime.v:ℝ) * P) < e.regime.D * P := by nlinarith
  have f1 := Int.floor_le ((e.regime.v : ℝ)/5*P)
  have f2 := Int.floor_le ((e.regime.v : ℝ)/10*P)
  have f3 : (e.regime.v:ℝ)*P ≤ (seamNear e P : ℝ) := Nat.le_ceil _
  have f4 : (seamNear e P : ℝ) < (e.regime.v:ℝ)*P + 1 := Nat.ceil_lt_add_one (by linarith)
  have f5 : (seamFar e P : ℝ) ≤ (e.regime.D:ℝ)*P := Nat.floor_le (by linarith)
  have f6 : (e.regime.D:ℝ)*P < (seamFar e P : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbd := bound_ge hb hR
  refine ⟨rfl, rfl, ?_, ?_, Int.floor_nonneg.2 (by positivity), Int.floor_nonneg.2 (by positivity), ?_, ?_,
    Int.floor_le_floor (by nlinarith), by linarith,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, by linarith⟩
  · have : ((1000 : ℤ) : ℝ) ≤ ((seamNear e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((20 * (seamNear e P : ℤ) : ℤ) : ℝ) ≤ (((seamFar e P : ℤ) + 40 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((5 * ⌊(e.regime.v:ℝ)/5*P⌋ : ℤ) : ℝ) ≤ ((seamNear e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((10 * ⌊(e.regime.v:ℝ)/10*P⌋ : ℤ) : ℝ) ≤ ((seamNear e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((k : ℤ) : ℝ) ≤ ((2 * (seamNear e P : ℤ) - 2 : ℤ) : ℝ) := by exact_mod_cast hk
    push_cast at this; linarith
  · have : (((seamFar e P : ℤ) - seamNear e P + 2 : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by exact_mod_cast hk
    push_cast at this; linarith
  · have : ((|k| : ℤ) : ℝ) ≤ ((seamFar e P : ℤ) : ℝ) := by exact_mod_cast hk
    push_cast at this; linarith
  · have : |k| < (seamFar e P : ℤ) + 1 := by
      have : ((|k| : ℤ) : ℝ) < (((seamFar e P : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- One helper walk. -/
structure HOne (W : Stage M) (e : PassageCase) (r P : ℝ) (N F κ d Λ : ℤ) : Prop where
  one : 1 ≤ helperInner e r
  le : helperInner e r ≤ helperOuterCut e r
  long : helperOuterCut e r ≤ W.run.steps.length
  off : |W.offset| ≤ d
  h0 : W.run.height 0 = 0
  f0 : W.run.floor 0 = -((W.poly.filling.1 : ℤ) - 1)
  osc : ∀ x ≤ helperInner e r, |W.run.height x| ≤ κ ∧ |W.run.floor x - W.run.floor 0| ≤ κ
  wide : 2 * Λ < W.poly.filling.1
  sep : W.run.floor (helperInner e r) + Λ ≤ W.run.height (helperInner e r) - Λ

theorem hone {W : Stage M} {e : PassageCase} {r P : ℝ} {N F κ d Λ : ℤ} (he : e.regime.Valid) (hb : Big e r P) (hs : Sizes e r P N F κ d Λ)
    (hκ : κ = ⌊(e.regime.v:ℝ)/5*P⌋) (hd : d = ⌊(e.regime.v:ℝ)/10*P⌋) (hΛ : Λ = recordBound e P + N) (ok : W.Ok e r P) :
    HOne W e r P N F κ d Λ := by
  have h0 : W.run.height 0 = 0 := by simp [SegmentTrace.height, SegmentTrace.path]
  have p0 : W.run.path 0 1 = 0 := by simp [SegmentTrace.path]
  have f0 : W.run.floor 0 = -((W.poly.filling.1 : ℤ) - 1) := by
    unfold SegmentTrace.floor; rw [ok.polyPerimeter]; simp [p0]
  have g8 : 2 * (e.regime.D:ℝ) < e.regime.separation := by
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := he; exact_mod_cast h8
  have wid : ∀ u ≤ helperOuterCut e r, 2 * Λ < W.run.height u - W.run.floor u := fun u hu => by
    have h1 := ok.polyWidth u hu
    have h2 : (seamFar e P : ℝ) ≤ (e.regime.D:ℝ)*P := by simpa using hs.arc F (by rw [abs_of_nonneg (by linarith [hs.N0, hs.far])]) |>.trans' (by rw [hs.eF]; simp)
    have h3 := mul_lt_mul_of_pos_right g8 hb.P0
    have h4 : (2 * Λ : ℤ) ≤ 2 * recordBound e P + 2 * F := by have := hs.N0; have := hs.far; omega
    have h5 : ((2 * Λ : ℤ) : ℝ) ≤ ((2 * recordBound e P + 2 * F : ℤ) : ℝ) := by exact_mod_cast h4
    have h6 : ((2 * Λ : ℤ) : ℝ) < ((W.run.height u - W.run.floor u : ℤ) : ℝ) := by
      rw [hs.eF] at h5; push_cast at h5 h1 ⊢; linarith
    exact_mod_cast h6
  have w0 := wid 0 (Nat.zero_le _)
  have w1 := wid _ hb.helper2
  have hc : ∀ {x a}, x ≤ helperInner e r → |W.run.path x a| ≤ κ := fun {x a} hx => by
    rw [hκ, Int.le_floor]; push_cast; exact (ok.polyCentral x a hx).le
  refine ⟨hb.helper, hb.helper2, ok.long, ?_, h0, f0, fun x hx => ⟨hc hx, ?_⟩, by omega, by omega⟩
  · rw [hd, Int.le_floor]; push_cast; exact ok.offset.le
  · have := hc (a := 1) hx
    have e1 : W.run.floor x - W.run.floor 0 = -W.run.path x 1 := by unfold SegmentTrace.floor; simp only [Nat.cast_zero, p0]; ring
    rw [e1, abs_neg]; exact this

/-- The anchors of a stage. -/
structure Anch (W : Stage M) (e : PassageCase) (P : ℝ) (δ₀ δ₁ : ℤ) : Prop where
  pos : 0 < δ₀ ∧ 0 < δ₁
  slot₀ : W.trace.apertureSlot W.step (W.label e + if e.kind = .positive then (seamNear e P : ℤ) else -(seamNear e P : ℤ)) =
    some (((W.slot : ℤ) + δ₀) % (W.used.filling.1 : ℤ)).toNat
  slot₁ : W.trace.apertureSlot W.step (W.label e - if e.kind = .positive then (seamNear e P : ℤ) else -(seamNear e P : ℤ)) =
    some (((W.slot : ℤ) - δ₁) % (W.used.filling.1 : ℤ)).toNat

/-- Two helper walks with one record. -/
structure HTwo (W : Stage M) (W' : Stage M') (e : PassageCase) (r P : ℝ) (N Λ : ℤ) (δ₀ δ₁ δ₀' δ₁' : ℤ) : Prop where
  steps : ∀ k < helperOuterCut e r - helperInner e r, W'.run.steps[helperInner e r + k]? = W.run.steps[helperInner e r + k]?
  lab : ∀ i ≤ helperOuterCut e r - helperInner e r,
    W'.run.height (helperInner e r + i) - W'.run.height (helperInner e r) = W.run.height (helperInner e r + i) - W.run.height (helperInner e r) ∧
    W'.run.floor (helperInner e r + i) - W'.run.floor (helperInner e r) = W.run.floor (helperInner e r + i) - W.run.floor (helperInner e r) ∧
    W.run.height (helperInner e r) - Λ ≤ W.run.height (helperInner e r + i) ∧ W.run.floor (helperInner e r + i) ≤ W.run.floor (helperInner e r) + Λ
  left : W'.run.height (helperInner e r) + W'.offset + δ₀' = W.run.height (helperInner e r) + W.offset + δ₀
  right : W'.run.floor (helperInner e r) + W'.poly.filling.1 + W'.offset - δ₁' = W.run.floor (helperInner e r) + W.poly.filling.1 + W.offset - δ₁
  small₀ : 200 * |W.run.height (helperInner e r) + W.offset + δ₀ - N| ≤ N
  small₁ : 200 * |W.run.floor (helperInner e r) + W.poly.filling.1 - 1 + W.offset - δ₁ + N| ≤ N

theorem htwo {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord} {N F κ d Λ : ℤ} (hh : e.hasHelper = true)
    (hs : Sizes e r P N F κ d Λ) (hΛ : Λ = recordBound e P + N) (tw : Twins W W' e r P R) :
    ∃ δ₀ δ₁ δ₀' δ₁', Anch W e P δ₀ δ₁ ∧ Anch W' e P δ₀' δ₁' ∧ HTwo W W' e r P N Λ δ₀ δ₁ δ₀' δ₁' := by
  obtain ⟨δ₀, δ₁, a1, a2, a3, a4, a5, a6⟩ := tw.reads.anchors
  obtain ⟨δ₀', δ₁', b1, b2, b3, b4, b5, b6⟩ := tw.reads'.anchors
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12⟩ := tw.regular
  rw [ite_eq_left hh] at h12
  obtain ⟨B, hB, -, hl, c1, c2⟩ := h12
  have eB : B = W.run.block (helperInner e r) (helperOuterCut e r - helperInner e r) (helperInner e r) := Option.some.inj (hB.symm.trans tw.reads.helper)
  have eB' : B = W'.run.block (helperInner e r) (helperOuterCut e r - helperInner e r) (helperInner e r) := Option.some.inj (hB.symm.trans tw.reads'.helper)
  have plain_inj : Function.Injective plainMove := fun x y h => Prod.ext (congrArg S20.RetainedMove.step h) (congrArg S20.RetainedMove.filling h)
  have fl : ∀ (T : SegmentTrace) (u : ℕ), T.floor u = -T.path u 1 - ((T.perimeter : ℤ) - 1) := fun _ _ => rfl
  have hg : ∀ (T : SegmentTrace) (u : ℕ), T.height u = T.path u 0 := fun _ _ => rfl
  have q := tw.ok.polyPerimeter
  have q' := tw.ok'.polyPerimeter
  have ms : ∀ i ≤ helperOuterCut e r - helperInner e r, ∀ a, movesSum (B.moves.take i) a = W.run.path (helperInner e r + i : ℕ) a - W.run.path (helperInner e r : ℕ) a := fun i hi a => by
    rw [eB]; exact P580.movesSum_take W.run hi _ a
  have ms' : ∀ i ≤ helperOuterCut e r - helperInner e r, ∀ a, movesSum (B.moves.take i) a = W'.run.path (helperInner e r + i : ℕ) a - W'.run.path (helperInner e r : ℕ) a := fun i hi a => by
    rw [eB']; exact P580.movesSum_take W'.run hi _ a
  have sm : ∀ a, 200 * |R.helperOffsets a - N| ≤ N := fun a => by
    have h1 := c1 a
    have f3 : (e.regime.v:ℝ)*P ≤ (seamNear e P : ℝ) := Nat.le_ceil _
    have h2 : ((200 * |R.helperOffsets a - N| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      rw [hs.eN]; push_cast; linarith
    exact_mod_cast h2
  have bd : ∀ a, ∀ i ≤ helperOuterCut e r - helperInner e r, -Λ ≤ movesSum (B.moves.take i) a := fun a i hi => by
    have h1 := (abs_lt.1 ((c2 a).1 i (by omega))).1
    have h2 : (e.bound:ℝ) * P ≤ (recordBound e P : ℝ) := Nat.le_ceil _
    have h3 : ((-(recordBound e P : ℤ) : ℤ) : ℝ) < ((R.helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ) := by
      push_cast at h1 ⊢; linarith
    have h4 : -(recordBound e P : ℤ) < R.helperOffsets a - seamNear e P + movesSum (B.moves.take i) a := by exact_mod_cast h3
    have h5 := sm a
    rw [← hs.eN] at h4
    have := abs_le.1 (le_refl |R.helperOffsets a - N|)
    have := hs.N0
    omega
  have s0 := sm 0
  have s1 := sm 1
  have := hs.N0
  refine ⟨δ₀, δ₁, δ₀', δ₁', ⟨⟨a1.1, a2.1⟩, a3, a4⟩, ⟨⟨b1.1, b2.1⟩, b3, b4⟩, fun k hk => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg (fun B => B.moves[k]?) (eB.symm.trans eB')
    simp only [SegmentTrace.block, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop] at h1
    exact (Option.map_injective plain_inj h1).symm
  · have h0 := ms i hi 0
    have h1 := ms i hi 1
    have h0' := ms' i hi 0
    have h1' := ms' i hi 1
    have g0 := bd 0 i hi
    have g1 := bd 1 i hi
    simp only [fl, hg]
    omega
  · rw [hg, hg]; omega
  · rw [fl, fl, q, q']; omega
  · rw [hg]; rw [a5] at s0
    rwa [show W.run.path (helperInner e r : ℕ) 0 + W.offset + δ₀ - N = W.run.path (helperInner e r : ℕ) 0 + (W.offset + δ₀) - N by ring]
  · rw [fl, q, ← abs_neg]; rw [a6] at s1
    rwa [show -(-W.run.path (helperInner e r : ℕ) 1 - ((W.poly.filling.1 : ℤ) - 1) + W.poly.filling.1 - 1 + W.offset - δ₁ + N) =
      W.run.path (helperInner e r : ℕ) 1 + (δ₁ - W.offset) - N by ring]

end CriticalFK.P1931
