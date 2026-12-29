import CriticalFK.P2256Chain
import CriticalFK.P2222

/-! P2256, part 13: the side which the active slot continues after a jump (`P2180.Lead`), read from the finite maps: the side k of the birth is the one whose length the jump changes (`lead_jump`). A mark comes after the start (`mark_pos`), and the step after a jump is no end of a passage (`end_not_after`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P799 P961 P965 P1153 P1374 P1645 P872 P1647 P1680 P2254
open P1644 (len num lim_before lim_after sw)
open P2177 (Site)
open P2036 (nd)

/-- The side of the list l. -/
def sd (l : ℕ) : F14.Side := if l = 0 then .left else .right

theorem num_sd (k : Fin 2) : num (sd k) = k := by fin_cases k <;> rfl

theorem sd_inj {k k' : ℕ} (hk : k < 2) (hk' : k' < 2) (h : sd k = sd k') : k = k' := by interval_cases k <;> interval_cases k' <;> simp_all [sd]

variable {Ω : Type} [MeasurableSpace Ω]

section sample
variable {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} (E : Gem p ω h m)
include E

theorem mark_pos {lo hi : ℚ} {k : ℕ} (ht : IsCut h n (.mark lo hi k)) : ∀ᶠ j in atTop, stp p ω h m n .start j < stp p ω h m n (.mark lo hi k) j := by
  have hvt := valid_cut E ht
  have h0 : 0 < mosaicTime m (.mark lo hi k) := by
    obtain ⟨j, hj⟩ := hvt.exists
    obtain ⟨b1, b2, b3, -⟩ := hj.1
    exact b1.trans_lt b3
  filter_upwards [(T_atTop E.gen.scale).eventually_ge_atTop (1 / mosaicTime m (.mark lo hi k))] with j hj
  rw [div_le_iff₀ h0] at hj
  change 0 < ⌊_⌋₊
  exact Nat.floor_pos.2 hj

/-- **The step after a jump is no end of a passage.** -/
theorem end_not_after (hn : Here p ω n) {u : MosaicTime} (hu : IsCut h n u) (hu' : Late u) {i : ℕ} (hb : IsCut h n (.beforeJump i)) (ha : IsCut h n (.afterJump i))
    (next : ∀ᶠ j in atTop, stp p ω h m n (.afterJump i) j = stp p ω h m n (.beforeJump i) j + 1) (h : ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n (.afterJump i) j) : False := by
  have g := E.set3.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, A⟩ := spot E hv hf hn hu
  obtain ⟨I, y, D⟩ := spot E hv hf hn hb
  have e : ∀ᶠ j in atTop, f j = I j + 1 := by filter_upwards [A.eq, D.eq, next, h] with j a b c d; omega
  have t1 := A.cut.fin.tendsto g hv
  have t2 := (D.cut.fin.tendsto g hv).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
  rw [add_zero] at t2
  obtain rfl : x = y := NNReal.coe_injective (tendsto_nhds_unique t1 (t2.congr' (e.mono fun j hj => by dsimp only; rw [hj]; push_cast; ring)))
  have h0 := D.jump i rfl
  obtain ⟨j, h1, h2⟩ := ((At.same g hv (A.late hu' h0) (D.late trivial h0)).and e).exists
  omega

/-- **A jump changes the length of one side only.** -/
theorem one_side {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) :
    ∀ᶠ j in atTop, ∃ s, ∀ s', s' ≠ s → lw p ω h m n s' (.beforeJump i) (.beforeJump i) j = lw p ω h m n s' (.afterJump i) (.afterJump i) j := by
  filter_upwards [jump_facts E.gen.env hr ha hj, ring_big E.gen.env hr ha hj 2] with j ⟨c, z, e, h1, h2, h3, h4, _⟩ h5
  obtain ⟨-, -, -, -, -, h9⟩ := step_data h1 h4.2
  have e1 : ∀ s, lw p ω h m n s (.beforeJump i) (.beforeJump i) j = (z.frame.sideList s).length := fun s => by rw [lw_len, sideLen_eq h4.1]
  have e2 : ∀ s, lw p ω h m n s (.afterJump i) (.afterJump i) j = (e.after.frame.sideList s).length := fun s => by rw [lw_len, stp, after_eq h3, sideLen_eq h9]
  simp only [e1, e2]
  cases hs : e.step with
  | face s runs => exact ⟨s, fun s' hs' => by rw [(face_eats h1 h2 h4.1 h4.2 hs (h5 z e s runs h4 hs)).2.2.1 s' hs']⟩
  | bridge s k => exact ⟨s, fun s' hs' => by rw [(bridge_eats h1 h2 h4.1 h4.2 hs).2.2.1 s' hs']⟩
end sample

variable {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {A a : S12.Address} {h : ℕ}

/-- **The side of the birth is the side which the jump changes.** -/
theorem lead_jump (S : Site y ω u) (E : Gem y.primary ω h u) (hl : P1311.Legal y.primary ω u h) (hn : Here y.primary ω A) {i₀ : ℕ} {r₀ : MosaicRequest} (hr₀ : (mosaicRequests h)[i₀]? = some r₀) (ha₀ : r₀.address = A)
    (hb : P1995.TreeName (surfaceInput y ω) A a) {j i : ℕ} (H : P1548.ReadsJump (surfaceInput y ω) (mosaicRequests h) u.2 A a j i) :
    ∃ k₀ < 2, (∀ ℓ, (∃ (k : Fin 2) (τ : ℝ≥0), P598.BornAt (surfaceInput y ω) a i k τ ∧ ℓ = k.val) ↔ ℓ = k₀) ∧ Turn y.primary ω h u A (sd k₀) j ∧
      (∃ r, (mosaicRequests h)[j]? = some r ∧ r.address = A ∧ r.isJump = true) ∧
      ∀ᶠ j' in atTop, ∀ s', s' ≠ sd k₀ → lw y.primary ω h u A s' (.beforeJump j) (.beforeJump j) j' = lw y.primary ω h u A s' (.afterJump j) (.afterJump j) j' := by
  have g := E.set3.ready.base
  have hf : P873.Follows y.primary ω A a := ha₀ ▸ P2135.follows_of S.fit hl hr₀ (ha₀.symm ▸ hb)
  obtain ⟨r, f, ε, hr, ha, hj, -⟩ := id H
  have hj' : r.isJump = true := by cases r <;> first | rfl | cases hj
  obtain ⟨i', k₁, τ₁, J⟩ := P2135.jump_request S.fit hl hr (ha.symm ▸ hb) hj
  rw [ha] at J
  have b₁ := P2177.jump_only (P2135.tree_fine S.fit) J H
  obtain ⟨-, I, hI, hd, -⟩ := P2136.jump_step S.fit hf J
  have hv := S.node a
  have T := typ_of E.gen.env.set
  have one := one_side E hr ha hj'
  -- every birth of i moves its side
  have key : ∀ (k : Fin 2) (τ : ℝ≥0), P598.BornAt (surfaceInput y ω) a i k τ → ∀ᶠ j' in atTop, lw y.primary ω h u A (sd k) (.beforeJump j) (.beforeJump j) j' ≠ lw y.primary ω h u A (sd k) (.afterJump j) (.afterJump j) j' := by
    intro k τ hk
    obtain rfl := P2136.once S.fit b₁ hk
    have h0 := ((P2066.facts_of S.fit).jump_of hk).1
    obtain ⟨p, c, h1, h2, h3, h4, h5, h6⟩ := hk
    cases Option.some.inj (((P2066.facts_of S.fit).node_at a).symm.trans h1)
    have nb : (𝓝[<] τ₁).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h4⟩
    have tI := at_tendsto g hv hI
    have tI' := tI.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at tI'
    have l1 := lim_before g hv h5 h0 hI le_rfl tI (.of_forall fun _ => le_rfl) k
    have l2 := lim_after g hv h5 h0 hI le_rfl (i := fun j => I j + 1) (tI'.congr fun j => by push_cast; ring) (.of_forall fun _ => Nat.lt_succ_self _) k
    have hne : Function.leftLim (sw (nd (surfaceInput y ω) a) k) τ₁ ≠ sw (nd (surfaceInput y ω) a) k τ₁ := by
      have e : Function.leftLim (sw (nd (surfaceInput y ω) a) k) τ₁ = P598.sideOf (nd (surfaceInput y ω) a) k τ₁ + if c.2.1 = true then -P598.perimOf c else P598.perimOf c :=
        tendsto_nhds_unique (P1311.cd_left (path (nd (surfaceInput y ω) a)) k τ₁) h6
      have e' : sw (nd (surfaceInput y ω) a) k τ₁ = P598.sideOf (nd (surfaceInput y ω) a) k τ₁ := rfl
      rw [e, e']
      split_ifs <;> intro h <;> linarith
    have fr : ∀ᶠ j' in atTop, len y.primary ω a j' (I j') k ≠ len y.primary ω a j' (I j' + 1) k := not_frequently.1 fun h => hne (lim_eq l1 l2 h)
    have cut := IsCut.after (h := h) hr ha hj'
    filter_upwards [fr, hd, hn, hf, jump_facts E.gen.env hr ha hj'] with j' q1 q2 ⟨c', q3⟩ q4 ⟨c'', z, e, r1, r2, r3, r4, _⟩
    obtain ⟨-, -, -, -, -, r5⟩ := step_data r1 r4.2
    have e1 : stp y.primary ω h u A (.beforeJump j) j' = I j' := by simp [stp, requestStep, q2]
    have e2 : stp y.primary ω h u A (.afterJump j) j' = I j' + 1 := by simp [stp, requestStep, q2]
    have r6 : requestStep (y.primary.finite j' ω) (y.primary.scale j') (mosaicRequests h) u A (.beforeJump j) = I j' := e1
    have b2 := P1374.state_length (by rw [r5]; rfl)
    rw [r6] at b2
    rw [lw_len, lw_len, e1, e2, P1644.sideLen_eq q3 q4 (by omega) (sd k), P1644.sideLen_eq q3 q4 b2 (sd k), num_sd]
    exact_mod_cast q1
  have same : ∀ᶠ j' in atTop, ∀ s', s' ≠ sd k₁ → lw y.primary ω h u A s' (.beforeJump j) (.beforeJump j) j' = lw y.primary ω h u A s' (.afterJump j) (.afterJump j) j' := by
    filter_upwards [one, key _ _ b₁] with j' ⟨s, q1⟩ q2 s' hs'
    have : s = sd k₁ := by by_contra h; exact q2 (q1 _ (Ne.symm h))
    exact q1 s' (this ▸ hs')
  refine ⟨k₁, k₁.isLt, fun ℓ => ⟨?_, fun h => ⟨k₁, τ₁, b₁, h⟩⟩, turn_of E hr ha hj' (key _ _ b₁), ⟨r, hr, ha, hj'⟩, same⟩
  rintro ⟨k, τ, hk, rfl⟩
  obtain ⟨j', q1, q2⟩ := ((key _ _ hk).and same).exists
  by_contra h
  exact q1 (q2 _ fun e => h (sd_inj k.isLt k₁.isLt e))

/-- The source of a caller which is not fresh is 0; of a fresh one it is not. -/
theorem source_zero (S : Site y ω u) (hf : P873.Follows y.primary ω A a) (hn : Here y.primary ω A) (h0 : P598.sourceOf (nd (surfaceInput y ω) a) = 0) : ∀ᶠ j in atTop, sourceAt (y.primary.finite j ω) A = 0 := by
  filter_upwards [P2222.fresh_iff S hf, hn] with j h1 ⟨c, h2⟩
  have h3 : c.fresh = false := by
    by_contra h
    exact h1.1 (by rw [h2]; simpa using h) h0
  simp [sourceAt, h2, P1345.source_old A h2 h3]

end CriticalFK.P2256
