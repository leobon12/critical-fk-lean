import CriticalFK.P661J1

/-! P1153: jumps of the total side length of a càdlàg path, and J1 closeness. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08

/-- Sum of the two sides. -/
def tot (x : S12.SidePath) (t : ℝ≥0) : ℝ := x t 0 + x t 1

/-- Signed jump of the sum of the sides. -/
def G (x : S12.SidePath) (t : ℝ≥0) : ℝ := tot x t - Function.leftLim (tot x) t

theorem tot_dist (u v : EuclideanSpace ℝ (Fin 2)) : |(u 0 + u 1) - (v 0 + v 1)| ≤ 2 * dist u v := by
  have h0 : |u 0 - v 0| ≤ dist u v := by
    rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u - v) 0
  have h1 : |u 1 - v 1| ≤ dist u v := by
    rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u - v) 1
  have := abs_add_le (u 0 - v 0) (u 1 - v 1)
  rw [show u 0 + u 1 - (v 0 + v 1) = (u 0 - v 0) + (u 1 - v 1) by ring]
  linarith

theorem tot_left (x : S12.SidePath) (t : ℝ≥0) :
    Tendsto (tot x) (𝓝[<] t) (𝓝 (Function.leftLim (tot x) t)) := by
  refine tendsto_leftLim_of_tendsto ?_
  obtain ⟨l, hl⟩ := x.cadlag.tendsto_nhdsLT t
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  exact ⟨_, (h0.tendsto l).comp hl⟩

theorem G_zero (x : S12.SidePath) : G x 0 = 0 := by
  unfold G
  rw [leftLim_eq_of_isBot (fun _ => zero_le), sub_self]

/-- Only finitely many large jumps up to a time. -/
theorem finite_big (x : S12.SidePath) (K : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    {τ | τ ≤ K ∧ η ≤ |G x τ|}.Finite := by
  obtain ⟨F, hF⟩ := x.exists_partition K (show 0 < η / 4 by positivity)
  refine F.finite_toSet.subset fun τ hτ => ?_
  by_contra hn
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.mpr ?_
    rintro rfl
    have := hτ.2
    rw [G_zero, abs_zero] at this
    linarith
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
  have hev : ∀ᶠ u in 𝓝[<] τ, ∀ f ∈ F, (f ≤ u ↔ f ≤ τ) := by
    refine (eventually_all_finset F).mpr fun f hf => ?_
    have hne : f ≠ τ := fun h => hn (h ▸ hf)
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu
      exact ⟨fun _ => h.le, fun _ => le_of_lt hu⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ⟨fun h' => absurd (h'.trans_lt hu) (not_lt.mpr h.le), fun h' => absurd h (not_lt.mpr h')⟩
  have hle : |tot x τ - Function.leftLim (tot x) τ| ≤ η / 2 := by
    have hlim := ((tendsto_const_nhds (x := tot x τ)).sub (tot_left x τ)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [hev, self_mem_nhdsWithin] with u hu hlt
    have h1 := hF u τ ((le_of_lt hlt).trans hτ.1) hτ.1 hu
    have h2 := tot_dist (x τ) (x u)
    rw [dist_comm] at h2
    exact h2.trans (by linarith)
  have := hτ.2
  unfold G at this
  linarith

/-- J1 closeness carries jumps to jumps. -/
theorem jump_near {x z : S12.SidePath} {l : ℝ≥0 ≃o ℝ≥0} {K : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t ≤ K, dist (z (l t)) (x t) ≤ ε) {τ : ℝ≥0} (hτ : τ ≤ K) :
    |G z (l τ) - G x τ| ≤ 4 * ε := by
  rcases eq_or_ne τ 0 with rfl | h0
  · have : l 0 = 0 := l.map_bot
    rw [this, G_zero, G_zero]; simpa using hε
  have hτ0 : 0 < τ := pos_iff_ne_zero.mpr h0
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
  have hl : Tendsto l (𝓝[<] τ) (𝓝[<] (l τ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(l.continuous.tendsto τ).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu => l.strictMono hu⟩
  have h1 : |Function.leftLim (tot z) (l τ) - Function.leftLim (tot x) τ| ≤ 2 * ε := by
    refine le_of_tendsto (((tot_left z (l τ)).comp hl).sub (tot_left x τ)).abs ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (tot_dist _ _).trans (by linarith [h u ((le_of_lt hu).trans hτ)])
  have h2 : |tot z (l τ) - tot x τ| ≤ 2 * ε := (tot_dist _ _).trans (by linarith [h τ hτ])
  unfold G
  rw [show tot z (l τ) - Function.leftLim (tot z) (l τ) - (tot x τ - Function.leftLim (tot x) τ) =
    (tot z (l τ) - tot x τ) - (Function.leftLim (tot z) (l τ) - Function.leftLim (tot x) τ) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Total length after `i` steps, in the unit `P`. -/
def sum (P : ℝ) (c : ℕ → SideLengths) (i : ℕ) : ℝ := (((c i).left : ℝ) + (c i).right) / P

theorem tot_sides {P : ℝ} (hP : 1 < P) (c : ℕ → SideLengths) (t : ℝ≥0) :
    tot (P661.sidesPath P c) t = sum P c ⌊t / P163.clockMesh P⌋₊ := by
  unfold tot sum
  rw [P661.sidesPath_apply hP]
  simp [add_div]

/-- Every positive time is in one cell of the clock; the jump there. -/
theorem sides_jump {P : ℝ} (hP : 1 < P) (c : ℕ → SideLengths) {θ : ℝ≥0} (hθ : 0 < θ) :
    (∃ i : ℕ, (θ : ℝ) = (i + 1) / F05.peelingTime P ∧
      G (P661.sidesPath P c) θ = sum P c (i + 1) - sum P c i) ∨
    ((∀ i : ℕ, (θ : ℝ) ≠ (i + 1) / F05.peelingTime P) ∧ G (P661.sidesPath P c) θ = 0) := by
  have hm := P163.clockMesh_pos hP
  have hT := P163.clock_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  set m := P163.clockMesh P
  have : (𝓝[<] θ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hθ⟩
  obtain ⟨n, hn⟩ : ∃ n, ⌈θ / m⌉₊ = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (div_pos hθ hm)).ne'
  have h1 : (n : ℝ≥0) < θ / m := by
    have := Nat.lt_ceil (n := n) (a := θ / m)
    exact this.mp (by omega)
  have h2 : θ / m ≤ (n : ℝ≥0) + 1 := by
    have := Nat.le_ceil (θ / m)
    rw [hn] at this
    exact_mod_cast this
  have hleft : Function.leftLim (tot (P661.sidesPath P c)) θ = sum P c n := by
    refine tendsto_nhds_unique (tot_left _ θ) ?_
    refine tendsto_const_nhds.congr' ?_
    have h3 : (n : ℝ≥0) * m < θ := (lt_div_iff₀ hm).mp h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3), self_mem_nhdsWithin] with u hu hlt
    rw [tot_sides hP]
    congr 1
    symm
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨(le_div_iff₀ hm).mpr (le_of_lt hu),
      ((div_lt_div_iff_of_pos_right hm).mpr hlt).trans_le h2⟩
  have hdiv : ((θ / m : ℝ≥0) : ℝ) = θ * F05.peelingTime P := by
    rw [NNReal.coe_div, hmT]; field_simp
  rcases h2.eq_or_lt with h | h
  · left
    refine ⟨n, ?_, ?_⟩
    · have : (θ : ℝ) * F05.peelingTime P = n + 1 := by rw [← hdiv, h]; push_cast; ring
      rw [eq_div_iff hT.ne', this]
    · unfold G
      rw [hleft, tot_sides hP]
      congr 2
      change ⌊θ / m⌋₊ = n + 1
      rw [h]; exact_mod_cast Nat.floor_natCast (n + 1)
  · right
    constructor
    · intro i hi
      have h4 : (θ : ℝ) * F05.peelingTime P = i + 1 := by rw [hi]; field_simp
      rw [← hdiv] at h4
      have h5 : θ / m = (i : ℝ≥0) + 1 := by exact_mod_cast h4
      rw [h5] at h h1
      have h6 : i < n := by exact_mod_cast (add_lt_add_iff_right 1).mp h
      have h7 : n < i + 1 := by exact_mod_cast h1
      omega
    · unfold G
      rw [hleft, tot_sides hP, sub_eq_zero]
      congr 1
      exact (Nat.floor_eq_iff zero_le).mpr ⟨h1.le, h⟩

end CriticalFK.P1153
