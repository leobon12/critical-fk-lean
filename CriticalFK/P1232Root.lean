import CriticalFK.P1232Pair
import CriticalFK.P162Sanity

/-! P1232: the numbers of the root list converge. A free entry is given by the rich record; a kept entry is computed from the child. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

/-- The split at the start of the path. -/
theorem split_near {ε : ℝ} {k : ℕ} {b : SideLengths} {q : List F14.Step} {v : S07.CornerPath} (h : PathNearLate ε k b q v) :
    |(b.left : ℝ) / k - S07.sidePath v .left 0| < ε := by
  obtain ⟨⟨t, -, -, -, l, h1, -⟩, -⟩ := h
  have h2 := (h1 0 zero_le).2
  have h3 : l 0 = 0 := l.map_bot
  rw [h3] at h2
  unfold sequencePath at h2
  rw [P162.reference_start] at h2
  exact (le_max_left _ _).trans_lt h2

/-- The limit slot of a kept entry. -/
theorem kept_limit {v : S07.CornerPath} {R : Rim} {j : ℝ≥0 × S07.Side} (h1 : R.origin = P660.pinch v j) (h2 : R.rate = 1 / |S07.sideJump v j.2 j.1|)
    (h3 : S07.sideJump v j.2 j.1 ≠ 0) (m : ℝ) : m = P660.pinch v j + R.own m * |S07.sideJump v j.2 j.1| := by
  have := abs_pos.2 h3
  unfold Rim.own
  rw [h1, h2]
  field_simp
  ring

theorem mul_near {u v P s δ : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (h1 : |u - v| < δ) (h2 : |P - s| < δ) (hs : 0 ≤ s) :
    |u * P - v * s| ≤ δ * (s + 1) := by
  have e : u * P - v * s = u * (P - s) + (u - v) * s := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hs]
  have h3 : u * |P - s| ≤ 1 * δ := mul_le_mul hu.2.le h2.le (abs_nonneg _) zero_le_one
  have h4 : |u - v| * s ≤ δ * s := mul_le_mul_of_nonneg_right h1.le hs
  linarith

theorem Pack.mirror {w : Window} {x : FanInput} {a : Tapes} {i : ℕ} {J : JoinedDisk x.1.1 x.1.2} {ev : PeelEvent (ST1.representative J.sample.1)}
    {J' : JoinedDisk (kidIn w x a i).1.1 (kidIn w x a i).1.2} {φ : ℕ → ℕ} (h : Pack w x a i J ev J' φ) :
    Function.Injective φ ∧ ev.child.boundary = J'.interior.boundary.map φ ∧ ∀ b f,
      descendCaller (seeded J' (kidIn w x a i).2) (startCaller J' (kidIn w x a i).2 (kidWin w x i)) b = some f → 0 < f.disk.filling.1 →
      ∃ e, descendCaller (seeded J x.2) (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev) b = some e ∧
        Mirror (seeded J x.2) (seeded J' (kidIn w x a i).2) φ b e f := by
  obtain ⟨h1, h2⟩ := mirror_of h.seed (by rw [P910.detached_disk, start_disk]; exact h.source)
  refine ⟨h1, ?_, h2⟩
  have hpos : 0 < (kidIn w x a i).1.1 := by rw [h.fill]; exact h.pos
  obtain ⟨e, he, hM⟩ := h2 [] _ rfl (by rw [start_disk]; exact hpos)
  obtain rfl := Option.some.inj he
  have := hM.rim
  rwa [P910.detached_disk, start_disk] at this

theorem idx_map {φ : ℕ → ℕ} (hφ : Function.Injective φ) (l : List ℕ) (t : ℕ) : (l.map φ).idxOf (φ t) = l.idxOf t := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, hφ.eq_iff, ih]

/-- **The numbers of the root list converge.** -/
theorem Setup.root_target (h : Setup Φ M d X w z A ν) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J, joinedDisk (X n).1.2 = some J → |targetSeed (X n).2 J.interior.key j - Φ.marks z [] (j + 1)| < ε := by
  rcases board_limit (h.plain []) h.inj j with ⟨h1, h2, -⟩ | ⟨i, -, h2⟩
  · filter_upwards [h.root.board j, h.root.free j h1 ε hε, h.root.fit] with n hn h3 hf J hJ
    rw [h2] at h3
    have h4 : (board (w n) (X n) j).1 = 0 := by
      rcases hn with ⟨-, h4⟩ | ⟨i', h4, -⟩
      · exact h4
      · rw [h1] at h4; omega
    rcases board_finite hJ (by have := hf.1; omega) (w n) j with ⟨-, h5, -⟩ | ⟨i', h5, -⟩
    · rw [← h5]; exact h3
    · omega
  · obtain ⟨hb, hin⟩ := (h2 i).2 rfl
    obtain ⟨j0, hj0, -, horig, hrate, -, -⟩ := kid_shape hb
    obtain ⟨j1, hj1, -, hne, hsize⟩ := h.jump i
    obtain rfl := Option.some.inj (hj0.symm.trans hj1)
    obtain ⟨r, hr, hown, hpair⟩ := h.pair hb hin
    have hs := h.size_pos i
    rw [hsize] at hs
    have hlim := kept_limit horig hrate hne (Φ.marks z [] (j + 1))
    rw [hown] at hlim
    set s := |S07.sideJump (Φ.path z []) j0.2 j0.1| with hsdef
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, δ * (s + 5) < ε := ⟨ε / (s + 6), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
    have hinv : Tendsto (fun n => 4 / ((X n).1.1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp h.root.size
    filter_upwards [hpair, h.pack i, h.kid_target i r hδ, h.root.step i δ hδ, h.root.path δ hδ, hinv.eventually_lt_const hδ]
      with n h3 ⟨J, ev, J', φ, hP⟩ h4 h5 h6 h7 J0 hJ0
    obtain rfl := Option.some.inj (hP.cap.symm.trans hJ0)
    obtain ⟨t', a1, a2, a3, a4⟩ := h3 J ev J' φ hP
    obtain ⟨b1, b2, -⟩ := hP.mirror
    have hD : 0 < (X n).1.1 := by have := hP.per; omega
    have hpos : 0 < (kidIn (w n) (X n) (A n) i).1.1 := by rw [hP.fill]; exact hP.pos
    have hslot : slot ev.child.filling.1 (targetSeed (kidIn (w n) (X n) (A n) i).2 J'.interior.key r) = ev.child.boundary.idxOf (φ t') := by
      obtain ⟨t, c1, c2, c3⟩ := start_entry J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i) hpos r
      obtain rfl := Option.some.inj (a1.symm.trans c1)
      have c4 : (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)).sourceIndex = 0 := by
        have := hP.fresh_eq
        rw [a4] at this
        cases hw : kidWin (w n) (X n) i with
        | none => rw [hw] at this; exact absurd this (by simp)
        | some q => rfl
      rw [c4, List.rotate_zero] at c3
      rw [b2, idx_map b1, c3]
      have := congrArg Sigma.fst hP.fill
      rw [← this]
    obtain ⟨j2, hj2, s0, c0, d1, d2, d3, -, -, -, d4, d5, -⟩ := h5.2.2.2.2
    obtain rfl := Option.some.inj (hj0.symm.trans hj2)
    have hz := h5.2.1
    rw [hsize, ← hP.size] at hz
    have hsp := split_near h6
    rw [rich_eq hP.cap] at d1 d2 hsp
    obtain ⟨e1, e2⟩ := kept_value (X n).2 hD hP.step a2 a4 a3 (((h.good n).1).2 _) (hP.unit r) hslot
      (by rw [rich_eq hP.cap]; exact d1) (by rw [rich_eq hP.cap]; exact d2)
    have hmul := mul_near (hP.unit r) (h4 J' hP.cap') hz hs.le
    rw [abs_lt] at hz hsp d5
    rw [abs_le] at hmul
    have hneg : S07.sideJump (Φ.path z []) j0.2 j0.1 ≤ 0 := by
      obtain ⟨j3, hj3, h8, -⟩ := kid_shape hb
      obtain rfl := Option.some.inj (hj0.symm.trans hj3)
      exact h8
    have hexp : δ * (s + 5) = δ * (s + 1) + 4 * δ := by ring
    obtain ⟨t0, a0⟩ := j0
    dsimp only at *
    generalize u_def : targetSeed (kidIn (w n) (X n) (A n) i).2 J'.interior.key r = u' at *
    cases hside : s0.side with
    | left =>
      rw [hside] at d3 d5
      obtain rfl : a0 = .left := d3.symm
      have e3 := abs_le.1 (e1 hside)
      have e4 : P660.pinch (Φ.path z []) (t0, .left) = S07.sidePath (Φ.path z []) .left 0 - S07.sideLeft (Φ.path z []) .left t0 := rfl
      change -δ < (c0.left : ℝ) / _ - _ ∧ (c0.left : ℝ) / _ - _ < δ at d5
      rw [hlim, e4, abs_lt]
      constructor <;> linarith [e3.1, e3.2, hsp.1, hsp.2, d5.1, d5.2, hmul.1, hmul.2]
    | right =>
      rw [hside] at d3 d5
      obtain rfl : a0 = .right := d3.symm
      have e3 := abs_le.1 (e2 hside)
      have e4 : P660.pinch (Φ.path z []) (t0, .right) = S07.sidePath (Φ.path z []) .left 0 + S07.sidePath (Φ.path z []) .right t0 := rfl
      have e5 : S07.sidePath (Φ.path z []) .right t0 = S07.sideLeft (Φ.path z []) .right t0 - s := by
        rw [hsdef, abs_of_nonpos hneg]; unfold S07.sideJump; ring
      change -δ < (c0.right : ℝ) / _ - _ ∧ (c0.right : ℝ) / _ - _ < δ at d5
      rw [hlim, e4, e5, abs_lt]
      constructor <;> linarith [e3.1, e3.2, hsp.1, hsp.2, d5.1, d5.2, hmul.1, hmul.2, hz.1, hz.2]

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.root_target
