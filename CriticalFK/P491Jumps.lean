import CriticalFK.P491Cells
import CriticalFK.P144Radii
import CriticalFK.P156Jumps
import CriticalFK.P165Walk

/-! Finite selection of the jumps used by one level. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

lemma piece_spec {S : StepData} (hS : StepGeometry S) {m : ℕ} {c : S05.PinchDisk S05.D}
    (hc : S.piece m = some c) :
    ∃ j, S07.jumpEnumeration S.path m = some j ∧ c.time = j.1 ∧ c.side = S07.toBool j.2 ∧
      c.perimeter = |S07.sideJump S.path j.2 j.1| := by
  have hM : S07.MatchedJumps S.branch := hS.2.2.2.2.2.2.1
  unfold StepData.piece at hc
  cases hj : S07.jumpEnumeration S.path m with
  | none => simp [hj] at hc
  | some j =>
    rw [hj] at hc
    simp only [S07.jumpComponent] at hc
    split_ifs at hc with h
    obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec h
    obtain rfl : c' = c := Option.some.inj (h1.symm.trans hc)
    obtain ⟨a, h4, -, h5, -⟩ := hM.1 _ _ h1
    have ha : a = j.2 := by
      rw [h3] at h4
      revert h4
      cases a <;> cases j.2 <;> simp [S07.toBool]
    exact ⟨j, rfl, h2, h3, by rw [h5, ha, h2]; rfl⟩

lemma big_jumps_finite (v : S07.CornerPath) (H : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {j : ℝ≥0 × S07.Side | 0 < j.1 ∧ j.1 ≤ H ∧ ε ≤ |S07.sideJump v j.2 j.1|}.Finite := by
  have : Finite S07.Side := Finite.of_injective S07.toBool (by
    intro a b h; cases a <;> cases b <;> simp_all [S07.toBool])
  refine ((P156.bigTimes_finite v.2 H hε).prod (Set.finite_univ (α := S07.Side))).subset ?_
  rintro ⟨t, a⟩ ⟨h1, h2, h3⟩
  refine ⟨⟨h1, h2, h3.trans ?_⟩, mem_univ _⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h1⟩
  have h4 := v.2.2.tendsto_nhdsLT_leftLim t
  have h5 : S07.sideLeft v a t = S07.coordinate a (Function.leftLim v.2.val t) := by
    refine leftLim_eq_of_tendsto (((?_ : Continuous (S07.coordinate a)).tendsto _).comp h4)
    cases a
    · exact continuous_fst
    · exact continuous_snd
  rw [S07.sideJump, h5, dist_comm]
  exact P165.side_le_dist a _ _

lemma large_pieces_finite {S : StepData} (hS : StepGeometry S) {ε : ℝ} (hε : 0 < ε) :
    {j | ∃ c, S.piece j = some c ∧ ε ≤ c.perimeter}.Finite := by
  let f := fun n => (S07.jumpEnumeration S.path n).getD (0, S07.Side.left)
  apply Set.Finite.of_injOn (f := f) (t :=
    {j : ℝ≥0 × S07.Side | 0 < j.1 ∧ j.1 ≤ S.path.1.toNNReal ∧ ε ≤ |S07.sideJump S.path j.2 j.1|})
  · rintro n ⟨c, hc, hεc⟩
    obtain ⟨j, hj, _, _, hp⟩ := piece_spec hS hc
    have hJ := ((P142.isJumpEnumeration.2 S.path).1 j).2 ⟨n, hj⟩
    have htime : j.1 ≤ S.path.1.toNNReal :=
      ((P142.lt_life hS.2.2.1.1).1 hJ.2.1).le
    simpa [f, hj] using And.intro hJ.1 (And.intro htime (hp ▸ hεc))
  · rintro n ⟨c, hc, _⟩ m ⟨c', hc', _⟩ he
    obtain ⟨j, hj, _⟩ := piece_spec hS hc
    obtain ⟨j', hj', _⟩ := piece_spec hS hc'
    have h : j = j' := by simpa [f, hj, hj'] using he
    subst j'
    exact (P142.isJumpEnumeration.2 S.path).2 n m j hj hj'
  · exact big_jumps_finite S.path _ hε

lemma run_step_piece {D : S08.Filling} {E : Piece D} {b : S08.SideLengths}
    {w : List F14.Step} {l : List (Piece D)} (h : Run D E b w l)
    {i : ℕ} {s : F14.Step} (hi : w[i]? = some s) :
    ∃ P, l[i]? = some P ∧ P.filling.1 = s.child := by
  induction h generalizing i with
  | stop => simp at hi
  | step E b c a w l C E' h1 h2 h3 h4 h5 ih =>
    cases i with
    | zero =>
      have ha : a = s := by simpa using hi
      subst s
      exact ⟨E.under C, rfl, h3⟩
    | succ i => exact ih (by simpa using hi)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma level_piece_ratio (hL : Level T ω L) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : T.piece ω j = some c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step j n]? = some P ∧ 0 < P.filling.1 ∧
      |(P.filling.1 : ℝ) / L.size n - c.perimeter| < ε := by
  obtain ⟨v, hv, ht, ha, hp⟩ := piece_spec hL.2.2.2.1 hc
  have hcpos := piece_perimeter_pos hL.2.2.2.1 hc
  filter_upwards [hL.2.2.2.2.2.1 j c hc (min ε (c.perimeter / 2)) (lt_min hε (half_pos hcpos))]
    with n ⟨a, hb, s, b, hs, _, _, _, _, _, hd, _⟩
  have hae : a = v.2 := by rw [ha] at hb; revert hb; cases a <;> cases v.2 <;> simp [S07.toBool]
  obtain ⟨P, hP, hPs⟩ := run_step_piece (hL.2.1 n).2.2.1 hs
  rw [← hPs, hae, ht, ← hp] at hd
  refine ⟨P, hP, ?_, hd.trans_le (min_le_left _ _)⟩
  have hr : 0 < (P.filling.1 : ℝ) / L.size n := by
    have hh := (abs_lt.1 (hd.trans_le (min_le_right _ _))).1
    linarith
  exact Nat.cast_pos.1 ((div_pos_iff.mp hr).resolve_right (by
    rintro ⟨h, _⟩; exact (not_lt_of_ge (Nat.cast_nonneg _)) h)).1

lemma level_steps_distinct (hL : Level T ω L) {j k : ℕ}
    {c c' : S05.PinchDisk S05.D} (hc : T.piece ω j = some c) (hc' : T.piece ω k = some c')
    (hne : j ≠ k) : ∀ᶠ n in atTop, L.step j n ≠ L.step k n := by
  obtain ⟨v, hv, ht, _, _⟩ := piece_spec hL.2.2.2.1 hc
  obtain ⟨v', hv', ht', _, _⟩ := piece_spec hL.2.2.2.1 hc'
  have htime : c.time ≠ c'.time := by
    rw [ht, ht']
    exact P144.enumeration_times_ne hL.2.2.2.1.2.2.1.1 hv hv' hne
  have hpos : 0 < |(c.time : ℝ) - c'.time| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast htime))
  filter_upwards [hL.2.2.2.2.2.1 j c hc _ (half_pos hpos),
    hL.2.2.2.2.2.1 k c' hc' _ (half_pos hpos)] with n
    ⟨_, _, _, _, _, _, _, _, h1, _⟩ ⟨_, _, _, _, _, _, _, _, h2, _⟩ he
  rw [he] at h1
  have hd := abs_sub_le (c.time : ℝ) (S08.stepTime (L.size n) (L.step k n)) c'.time
  rw [abs_sub_comm] at h1
  linarith

end CriticalFK.P491
