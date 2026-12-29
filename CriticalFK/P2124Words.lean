import CriticalFK.P1159Words

/-! P2124: words of moves whose paths converge to a path w: from some place on, the moves of the word correspond to times of w. Large moves
are the jumps of w; the height after a move, before it and the lowest height before it converge. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open I01 S08 P1153 P1159

/-- One side of a path. -/
def sideV (w : S12.SidePath) : F14.Side → ℝ≥0 → ℝ
  | .left, t => w t 0
  | .right, t => w t 1

/-- The lowest height before t. -/
def valley (w : S12.SidePath) (s : F14.Side) (t : ℝ≥0) : ℝ := sInf (sideV w s '' {u | u < t})

/-- Change of the side s in the first n moves. -/
def val (W : List RawMove) (n : ℕ) (s : F14.Side) : ℤ := ((W.take n).map fun z => if z.1 = s then z.2 else 0).sum

def deep (W : List RawMove) (n : ℕ) (s : F14.Side) : ℤ := (Finset.range (n + 1)).inf' ⟨0, by simp⟩ fun i => val W i s

theorem sideV_dist (u v : S12.SidePath) (s : F14.Side) (a b : ℝ≥0) : |sideV u s a - sideV v s b| ≤ dist (u a) (v b) := by
  cases s
  · change |u a 0 - v b 0| ≤ _
    rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u a - v b) 0
  · change |u a 1 - v b 1| ≤ _
    rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u a - v b) 1

theorem sideV_left (w : S12.SidePath) (s : F14.Side) (t : ℝ≥0) : Tendsto (sideV w s) (𝓝[<] t) (𝓝 (Function.leftLim (sideV w s) t)) := by
  refine tendsto_leftLim_of_tendsto ?_
  obtain ⟨l, hl⟩ := w.cadlag.tendsto_nhdsLT t
  cases s
  · have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0) := by fun_prop
    exact ⟨_, (h0.tendsto l).comp hl⟩
  · have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 1) := by fun_prop
    exact ⟨_, (h0.tendsto l).comp hl⟩

theorem word_side {P : ℝ} (hP : 1 < P) (W : List RawMove) (s : F14.Side) (t : ℝ≥0) :
    sideV (stepWordPath P W) s t = (val W ⌊t / P163.clockMesh P⌋₊ s : ℝ) / P := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  have h1 : stepWordPath P W t = WithLp.toLp 2 ![
      ((((W.take ⌊t / P163.clockMesh P⌋₊).map (fun z => if z.1 = .left then z.2 else 0)).sum : ℤ) : ℝ) / P,
      ((((W.take ⌊t / P163.clockMesh P⌋₊).map (fun z => if z.1 = .right then z.2 else 0)).sum : ℤ) : ℝ) / P] := by
    unfold stepWordPath GMCTilings.stepPath
    rw [dite_eq_left h]
    rfl
  cases s <;> simp [sideV, val, h1]

theorem val_succ (W : List RawMove) (n : ℕ) (s : F14.Side) {z} (h : W[n]? = some z) : val W (n + 1) s = val W n s + if z.1 = s then z.2 else 0 := by
  unfold val; rw [List.take_add_one, h]; simp

/-- **The moves of a word and the times of the limit path.** -/
theorem matching {W : ℕ → List RawMove} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {w : S12.SidePath}
    (h : Tendsto (fun j => stepWordPath (P j) (W j)) atTop (𝓝 w)) {K : ℝ≥0} (hK : ∀ᶠ j in atTop, ((W j).length : ℝ≥0) * P163.clockMesh (P j) ≤ K)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ τ : ℕ → ℝ≥0, Function.Injective τ ∧ (∀ n < (W j).length, 0 < τ n ∧ τ n ≤ K + 1) ∧
      (∀ n z, (W j)[n]? = some z → |(z.2 : ℝ) / P j - G w (τ n)| ≤ ε) ∧
      (∀ t ≤ K + 1, ε < |G w t| → ∃ n < (W j).length, τ n = t) ∧
      ∀ n < (W j).length, ∀ s, |(val (W j) (n + 1) s : ℝ) / P j - sideV w s (τ n)| ≤ ε ∧
        |(val (W j) n s : ℝ) / P j - Function.leftLim (sideV w s) (τ n)| ≤ ε ∧ |(deep (W j) n s : ℝ) / P j - valley w s (τ n)| ≤ ε := by
  have near := GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h
  set δ : ℝ := min (ε / 8) 1 with hδ
  have hδ0 : 0 < δ := by positivity
  have d1 : δ ≤ ε / 8 := min_le_left _ _
  have d2 : δ ≤ 1 := min_le_right _ _
  filter_upwards [near δ hδ0 (K + 1), hK, hP.eventually_gt_atTop 1] with j ⟨l, l1, l2⟩ hK hP
  set X := stepWordPath (P j) (W j) with hX
  set μ := P163.clockMesh (P j) with hμ
  have hm : 0 < μ := P163.clockMesh_pos hP
  have hP0 : 0 < P j := by linarith
  let τ : ℕ → ℝ≥0 := fun n => l.symm (((n + 1 : ℕ) : ℝ≥0) * μ)
  have lτ : ∀ n, l (τ n) = ((n + 1 : ℕ) : ℝ≥0) * μ := fun n => l.apply_symm_apply _
  have hdom : ∀ n < (W j).length, 0 < τ n ∧ τ n ≤ K + 1 := fun n hn => by
    constructor
    · rw [← l.lt_iff_lt, lτ, show l 0 = 0 from l.map_bot]
      positivity
    · have h1 := (abs_le.1 (l1 (τ n))).1
      rw [lτ] at h1
      have h2 : ((n + 1 : ℕ) : ℝ≥0) * μ ≤ K := le_trans (by gcongr; exact hn) hK
      have h2' : ((((n + 1 : ℕ) : ℝ≥0) * μ : ℝ≥0) : ℝ) ≤ K := by exact_mod_cast h2
      rw [← NNReal.coe_le_coe]; push_cast at h1 h2' ⊢; linarith
  -- heights before the move
  have cell : ∀ n u, u < τ n → ⌊l u / μ⌋₊ ≤ n := fun n u hu => by
    have h1 : l u < ((n + 1 : ℕ) : ℝ≥0) * μ := by rw [← lτ]; exact l.strictMono hu
    have h2 := (Nat.floor_lt zero_le).2 ((div_lt_iff₀ hm).2 h1)
    omega
  have hside : ∀ t ≤ K + 1, ∀ s, |(val (W j) ⌊l t / μ⌋₊ s : ℝ) / P j - sideV w s t| ≤ δ := fun t ht s => by
    rw [← word_side hP]; exact (sideV_dist _ _ _ _ _).trans (l2 t ht)
  refine ⟨τ, fun a b hab => ?_, hdom, fun n z hz => ?_, fun t ht hg => ?_, fun n hn s => ⟨?_, ?_, ?_⟩⟩
  · have := l.symm.injective hab
    have := mul_right_cancel₀ hm.ne' this
    have : a + 1 = b + 1 := by exact_mod_cast this
    omega
  · have hn := (List.getElem?_eq_some_iff.1 hz).1
    have h1 := jump_near hδ0.le l2 (hdom n hn).2
    rw [lτ, move_jump hP _ hz] at h1
    linarith
  · have h1 := jump_near hδ0.le l2 ht
    have h0 : G X (l t) ≠ 0 := fun h0 => by
      rw [h0, zero_sub, abs_neg] at h1; linarith
    have hpos : 0 < l t := pos_iff_ne_zero.2 fun h2 => h0 (by rw [h2, G_zero])
    obtain ⟨n, n1, n2, n3⟩ := word_jump hP (W j) hpos
    have e1 : l t / μ = n + 1 := by
      rcases n3.eq_or_lt with h4 | h4
      · exact h4
      · have h5 : ⌊l t / μ⌋₊ = n := (Nat.floor_eq_iff zero_le).2 ⟨n2.le, h4⟩
        exact absurd (by rw [n1, h5, sub_self]) h0
    refine ⟨n, not_le.1 fun hn => h0 ?_, ?_⟩
    · have h5 : ⌊l t / μ⌋₊ = n + 1 := by rw [e1]; exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (n + 1)
      rw [n1, h5, moved_succ, List.getElem?_eq_none hn]; simp
    · change l.symm _ = t
      rw [l.symm_apply_eq, eq_comm]
      rw [div_eq_iff hm.ne'] at e1
      push_cast; exact e1
  · have := hside (τ n) (hdom n hn).2 s
    rw [lτ, mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast] at this
    linarith
  · have : (𝓝[<] (τ n)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, (hdom n hn).1⟩
    refine (le_of_tendsto ((tendsto_const_nhds (x := (val (W j) n s : ℝ) / P j)).sub (sideV_left w s (τ n))).abs (b := δ) ?_).trans (by linarith)
    have h3 : l.symm ((n : ℝ≥0) * μ) < τ n := l.symm.strictMono (by gcongr; try omega)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3), self_mem_nhdsWithin] with u hu hlt
    have h4 : ⌊l u / μ⌋₊ = n := by
      refine le_antisymm (cell n u hlt) ?_
      rw [Nat.le_floor_iff zero_le, le_div_iff₀ hm, ← l.symm.le_iff_le, l.symm_apply_apply]
      exact le_of_lt hu
    have := hside u ((le_of_lt hlt).trans (hdom n hn).2) s
    rwa [h4] at this
  · have low : ∀ u < τ n, (deep (W j) n s : ℝ) / P j - δ ≤ sideV w s u := fun u hu => by
      have h1 := hside u ((le_of_lt hu).trans (hdom n hn).2) s
      have h2 : deep (W j) n s ≤ val (W j) ⌊l u / μ⌋₊ s := Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le (cell n u hu)))
      have h3 : (deep (W j) n s : ℝ) / P j ≤ (val (W j) ⌊l u / μ⌋₊ s : ℝ) / P j := by gcongr
      linarith [(abs_le.1 h1).2]
    have hne : (sideV w s '' {u | u < τ n}).Nonempty := Set.Nonempty.image _ (s := {u | u < τ n}) ⟨0, (hdom n hn).1⟩
    have h1 : (deep (W j) n s : ℝ) / P j - δ ≤ valley w s (τ n) := le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact low u hu)
    obtain ⟨i, i1, i2⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (n + 1)) ⟨0, by simp⟩ fun i => val (W j) i s
    have hi : i < n + 1 := Finset.mem_range.1 i1
    have h3 : l.symm ((i : ℝ≥0) * μ) < τ n := l.symm.strictMono (by gcongr)
    have h4 : valley w s (τ n) ≤ (deep (W j) n s : ℝ) / P j + δ := by
      refine (csInf_le ⟨_, by rintro _ ⟨u, hu, rfl⟩; exact low u hu⟩ (mem_image_of_mem (sideV w s) (show l.symm ((i : ℝ≥0) * μ) ∈ {u | u < τ n} from h3))).trans ?_
      have h5 := hside _ ((le_of_lt h3).trans (hdom n hn).2) s
      rw [l.apply_symm_apply, mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast] at h5
      have h6 : deep (W j) n s = val (W j) i s := i2
      rw [h6]
      linarith [(abs_le.1 h5).1]
    rw [abs_le]; constructor <;> linarith

end CriticalFK.P2124
