import CriticalFK.P1159Stable
import CriticalFK.P1153Jump
import CriticalFK.P1153Match
import CriticalFK.I01DefsChartCuts

/-! P1159: jumps of the path of a word of moves; a jump of a given size is seen in the limit of paths. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

/-- **A jump of size g is there from some size on, or absent from some size on.** -/
theorem jump_settles {W : ℕ → S12.SidePath} {w : S12.SidePath} (h : Tendsto W atTop (𝓝 w)) {g : ℝ} (hg : 0 < g)
    {q : ℕ → Prop} (K : ℝ≥0) (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, q j → ∃ θ ≤ K, abs (|G (W j) θ| - g) ≤ ε)
    (hB : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ θ, abs (|G (W j) θ| - g) ≤ ε → q j) : Settles q := by
  have near := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h
  by_cases hs : ∃ σ, |G w σ| = g
  · obtain ⟨σ, hs⟩ := hs
    obtain ⟨ε, he, hB⟩ := hB
    left
    filter_upwards [hB, near (ε / 4) (by positivity) σ] with j h1 ⟨l, _, h2⟩
    refine h1 (l σ) ?_
    rw [← hs]
    exact (abs_abs_sub_abs_le _ _).trans ((jump_near (by positivity) h2 le_rfl).trans (by linarith))
  · right
    push Not at hs
    have hfin := finite_big w (K + 1) (half_pos hg)
    obtain ⟨δ, hd, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ hfin.toFinset, δ ≤ abs (|G w σ| - g) := by
      generalize hfin.toFinset = F
      induction F using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert a F ha ih =>
        obtain ⟨δ, hd, hδ⟩ := ih
        refine ⟨min δ (abs (|G w a| - g)), lt_min hd (abs_pos.2 (sub_ne_zero.2 (hs a))), fun σ hσ => ?_⟩
        rcases Finset.mem_insert.1 hσ with rfl | hσ
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hδ σ hσ)
    set ε : ℝ := min (min (δ / 6) (g / 12)) 1 with hε
    have he : 0 < ε := by positivity
    have e1 : ε ≤ δ / 6 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : ε ≤ g / 12 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : ε ≤ 1 := min_le_right _ _
    filter_upwards [hA ε he, near ε he (K + 1)] with j h1 ⟨l, h2, h3⟩ hq
    obtain ⟨θ, h4, h5⟩ := h1 hq
    obtain ⟨σ, rfl⟩ := l.surjective θ
    have h6 : σ ≤ K + 1 := by
      have h7 := (abs_le.1 (h2 σ)).1
      have h8 : (l σ : ℝ) ≤ K := by exact_mod_cast h4
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have h7 : abs (|G w σ| - g) ≤ 5 * ε := by
      have h8 := (abs_abs_sub_abs_le _ _).trans (jump_near he.le h3 h6)
      rw [abs_le] at h5 h8 ⊢
      constructor <;> linarith [h5.1, h5.2, h8.1, h8.2]
    have h8 := hδ σ (hfin.mem_toFinset.2 ⟨h6, by linarith [(abs_le.1 h7).1]⟩)
    linarith

/-- Sum of the first n moves. -/
def moved (w : List RawMove) (n : ℕ) : ℝ := ((w.take n).map fun z => (z.2 : ℝ)).sum

theorem moved_succ (w : List RawMove) (n : ℕ) : moved w (n + 1) = moved w n + (((w[n]?).map fun z => (z.2 : ℝ)).getD 0) := by
  unfold moved
  rw [List.take_add_one]
  cases w[n]? <;> simp

theorem split_sum : ∀ w : List RawMove, (w.map fun z => (z.2 : ℝ)).sum =
    (((w.map fun z => if z.1 = .left then z.2 else 0).sum : ℤ) : ℝ) + ((w.map fun z => if z.1 = .right then z.2 else 0).sum : ℤ)
  | [] => by simp
  | (s, z) :: w => by
    simp only [List.map_cons, List.sum_cons, split_sum w]
    cases s <;> simp <;> ring

theorem word_tot {P : ℝ} (hP : 1 < P) (w : List RawMove) (t : ℝ≥0) :
    tot (stepWordPath P w) t = moved w ⌊t / P163.clockMesh P⌋₊ / P := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  have h1 : stepWordPath P w t = WithLp.toLp 2 ![
      ((((w.take ⌊t / P163.clockMesh P⌋₊).map (fun z => if z.1 = .left then z.2 else 0)).sum : ℤ) : ℝ) / P,
      ((((w.take ⌊t / P163.clockMesh P⌋₊).map (fun z => if z.1 = .right then z.2 else 0)).sum : ℤ) : ℝ) / P] := by
    unfold stepWordPath GMCTilings.stepPath
    rw [dite_eq_left h]
    rfl
  unfold tot moved
  rw [h1, split_sum]
  simp [add_div]

/-- The jumps of the path of a word. -/
theorem word_jump {P : ℝ} (hP : 1 < P) (w : List RawMove) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ n : ℕ, (G (stepWordPath P w) θ = moved w ⌊θ / P163.clockMesh P⌋₊ / P - moved w n / P) ∧
      (n : ℝ≥0) < θ / P163.clockMesh P ∧ θ / P163.clockMesh P ≤ n + 1 := by
  have hm := P163.clockMesh_pos hP
  set m := P163.clockMesh P
  have : (𝓝[<] θ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hθ⟩
  obtain ⟨n, hn⟩ : ∃ n, ⌈θ / m⌉₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (div_pos hθ hm)).ne'
  have h1 : (n : ℝ≥0) < θ / m := (Nat.lt_ceil (n := n) (a := θ / m)).mp (by omega)
  have h2 : θ / m ≤ (n : ℝ≥0) + 1 := by
    have := Nat.le_ceil (θ / m)
    rw [hn] at this
    exact_mod_cast this
  refine ⟨n, ?_, h1, h2⟩
  have hleft : Function.leftLim (tot (stepWordPath P w)) θ = moved w n / P := by
    refine tendsto_nhds_unique (tot_left _ θ) (tendsto_const_nhds.congr' ?_)
    have h3 : (n : ℝ≥0) * m < θ := (lt_div_iff₀ hm).mp h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3), self_mem_nhdsWithin] with u hu hlt
    rw [word_tot hP]
    congr 2
    symm
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨(le_div_iff₀ hm).mpr (le_of_lt hu), ((div_lt_div_iff_of_pos_right hm).mpr hlt).trans_le h2⟩
  unfold G
  rw [hleft, word_tot hP]

/-- Every jump of the path is a move of the word. -/
theorem jump_move {P : ℝ} (hP : 1 < P) (w : List RawMove) {θ : ℝ≥0} (h : G (stepWordPath P w) θ ≠ 0) :
    ∃ (n : ℕ) (z : RawMove), w[n]? = some z ∧ G (stepWordPath P w) θ = (z.2 : ℝ) / P := by
  have hθ : 0 < θ := pos_iff_ne_zero.2 (by rintro rfl; exact h (G_zero _))
  obtain ⟨n, h1, h2, h3⟩ := word_jump hP w hθ
  rcases h3.eq_or_lt with h4 | h4
  · have h5 : ⌊θ / P163.clockMesh P⌋₊ = n + 1 := by rw [h4]; exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (n + 1)
    rw [h5, moved_succ] at h1
    cases h6 : w[n]? with
    | none => exact absurd (by rw [h1, h6]; simp) h
    | some z => exact ⟨n, z, h6, by rw [h1, h6]; simp; ring⟩
  · have h5 : ⌊θ / P163.clockMesh P⌋₊ = n := (Nat.floor_eq_iff zero_le).2 ⟨h2.le, h4⟩
    exact absurd (by rw [h1, h5, sub_self]) h

/-- Every move of the word is a jump of the path. -/
theorem move_jump {P : ℝ} (hP : 1 < P) (w : List RawMove) {n : ℕ} {z : RawMove} (h : w[n]? = some z) :
    G (stepWordPath P w) (((n + 1 : ℕ) : ℝ≥0) * P163.clockMesh P) = (z.2 : ℝ) / P := by
  have hm := P163.clockMesh_pos hP
  obtain ⟨k, h1, h2, h3⟩ := word_jump hP w (θ := ((n + 1 : ℕ) : ℝ≥0) * P163.clockMesh P) (by positivity)
  rw [mul_div_cancel_right₀ _ hm.ne'] at h1 h2 h3
  have h4 : k = n := by
    have h5 : k < n + 1 := by exact_mod_cast h2
    have h6 : n + 1 ≤ k + 1 := by exact_mod_cast h3
    omega
  subst h4
  rw [Nat.floor_natCast, moved_succ, h] at h1
  rw [h1]; simp; ring

theorem increment_change (e : F14.Step) : ((forgetStep e).2 : ℝ) = change e := by
  cases e <;> simp [forgetStep, F14.Step.increment, change] <;> ring_nf

end CriticalFK.P1159
#print axioms CriticalFK.P1159.move_jump
#print axioms CriticalFK.P1159.jump_move
#print axioms CriticalFK.P1159.jump_settles
#print axioms CriticalFK.P1159.increment_change
