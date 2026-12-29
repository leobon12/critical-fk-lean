import CriticalFK.P1694Time

/-! P1694: side lengths along a sequence of steps whose times converge. The limit is the value of the limit path or its left limit; which of the
two is seen from the step of the jump. A path of a tree has no jump which keeps the total length. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Side lengths in the unit P. -/
def vec (P : ℝ) (s : SideLengths) : E2 := WithLp.toLp 2 ![(s.left : ℝ) / P, (s.right : ℝ) / P]

theorem vec_zero (P : ℝ) (s : SideLengths) : vec P s 0 = s.left / P := rfl
theorem vec_one (P : ℝ) (s : SideLengths) : vec P s 1 = s.right / P := rfl

theorem path_state {P : ℝ} (hP : 1 < P) (c : ℕ → SideLengths) (n : ℕ) : P661.sidesPath P c (n * P163.clockMesh P) = vec P (c n) := by
  have hm := P163.clockMesh_pos hP
  rw [P661.sidesPath_apply hP, mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast]; rfl

theorem mesh_real {P : ℝ} (hP : 1 < P) (n : ℕ) : ((n * P163.clockMesh P : ℝ≥0) : ℝ) = n / F05.peelingTime P := by
  have hm : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by have := P163.clock_pos hP; positivity)
  rw [NNReal.coe_mul, hm, NNReal.coe_natCast, mul_one_div]

theorem one_side {b b' : SideLengths} {e : F14.Step} (h : lengthStep b e = some b') : b'.left = b.left ∨ b'.right = b.right := by
  cases e with
  | bridge s j =>
    simp only [lengthStep] at h
    split_ifs at h
    cases h
    cases s <;> simp [SideLengths.set]
  | face s runs =>
    simp only [lengthStep] at h
    split_ifs at h
    cases h
    cases s <;> simp [SideLengths.set]

/-- A step changes one side only. -/
theorem step_one {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (n : ℕ) :
    (P661.callerSides x d (n + 1)).left = (P661.callerSides x d n).left ∨ (P661.callerSides x d (n + 1)).right = (P661.callerSides x d n).right := by
  rcases Nat.lt_or_ge n (callerTrace x d).length with h | h
  · exact one_side (sides_step x d (List.getElem?_eq_getElem h))
  · rw [sides_end x d h]; exact Or.inl rfl

theorem left_tendsto (X : S12.SidePath) (θ : ℝ≥0) : Tendsto (fun s => X s) (𝓝[<] θ) (𝓝 (Function.leftLim (fun s => X s) θ)) :=
  tendsto_leftLim_of_tendsto (X.cadlag.tendsto_nhdsLT θ)

theorem left_coord (X : S12.SidePath) {θ : ℝ≥0} (h : 0 < θ) (i : Fin 2) :
    Function.leftLim (fun s => X s i) θ = Function.leftLim (fun s => X s) θ i := by
  have : (𝓝[<] θ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
  have h1 : Continuous fun u : E2 => u i := by fun_prop
  exact leftLim_eq_of_tendsto ((h1.tendsto _).comp (left_tendsto X θ))

theorem left_tot (X : S12.SidePath) {θ : ℝ≥0} (h : 0 < θ) :
    Function.leftLim (tot X) θ = Function.leftLim (fun s => X s) θ 0 + Function.leftLim (fun s => X s) θ 1 := by
  have : (𝓝[<] θ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
  have h1 : Continuous fun u : E2 => u 0 + u 1 := by fun_prop
  exact leftLim_eq_of_tendsto ((h1.tendsto _).comp (left_tendsto X θ))

/-- Values of a path near θ. -/
theorem path_near (X : S12.SidePath) (θ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ≥0, |(s : ℝ) - θ| < r →
    (s < θ → dist (X s) (Function.leftLim (fun s => X s) θ) < ε) ∧ (θ ≤ s → dist (X s) (X θ) < ε) := by
  have h1 : ∀ᶠ s in 𝓝[<] θ, dist (X s) (Function.leftLim (fun s => X s) θ) < ε := (Metric.tendsto_nhds.1 (left_tendsto X θ)) ε hε
  have h2 : ∀ᶠ s in 𝓝[≥] θ, dist (X s) (X θ) < ε := by
    have h3 : ContinuousWithinAt (fun s => X s) (Ici θ) θ := continuousWithinAt_Ioi_iff_Ici.1 (X.cadlag.isRightContinuous θ)
    exact Metric.tendsto_nhds.1 h3 ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 h2
  obtain ⟨r1, k1, k2⟩ := h1
  obtain ⟨r2, k3, k4⟩ := h2
  refine ⟨min r1 r2, lt_min k1 k3, fun s hs => ⟨fun h => k2 ?_ h, fun h => k4 ?_ h⟩⟩
  · rw [NNReal.dist_eq]; exact hs.trans_le (min_le_left _ _)
  · rw [NNReal.dist_eq]; exact hs.trans_le (min_le_right _ _)

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {a : S12.Address} {v : S12.PrimaryNode}

/-- States near the time θ, sorted by a monotone time of the limit path. -/
theorem state_near (g : P1374.Base (seqData P x t H) ()) (hv : t a = .inr v) (θ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) a = some d → ∃ σ : ℕ → ℝ≥0, Monotone σ ∧ σ 0 = 0 ∧
      (∀ n : ℕ, |(σ n : ℝ) - n / F05.peelingTime (P j)| ≤ η) ∧ ∀ n : ℕ, |(n : ℝ) / F05.peelingTime (P j) - θ| < ρ →
        (σ n < θ → dist (vec (P j) (P661.callerSides (x j).2.1 d n)) (Function.leftLim (fun s => path v s) θ) ≤ ε) ∧
          (θ ≤ σ n → dist (vec (P j) (P661.callerSides (x j).2.1 d n)) (path v θ) ≤ ε) := by
  obtain ⟨r, hr, hX⟩ := path_near (path v) θ (half_pos hε)
  obtain ⟨-, -, h⟩ := node_parts (p := seqData P x t H) (ω := ()) g.scale hv (g.node a) (g.life a v hv)
  refine ⟨r / 2, by positivity, fun η hη => ?_⟩
  have hδ : 0 < min (ε / 2) (min (r / 8) η) := by positivity
  filter_upwards [h _ hδ (θ + r.toNNReal), (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 1] with j hj hP d hd
  obtain ⟨l, l1, l2⟩ := hj d hd
  set M := P163.clockMesh (P j)
  have l3 : ∀ n : ℕ, |(l.symm (n * M) : ℝ) - n / F05.peelingTime (P j)| ≤ min (r / 8) η := fun n => by
    have h1 := (l1 (l.symm (n * M))).trans (min_le_right _ _)
    rw [l.apply_symm_apply, mesh_real hP, abs_sub_comm] at h1
    exact h1
  refine ⟨fun n => l.symm (n * M), fun n n' hn => l.symm.monotone (by gcongr), ?_, fun n => (l3 n).trans (min_le_right _ _), fun n hn => ?_⟩
  · change l.symm (((0 : ℕ) : ℝ≥0) * M) = 0
    rw [Nat.cast_zero, zero_mul]; exact l.symm.map_bot
  · have h1 := abs_le.1 ((l3 n).trans (min_le_left _ _))
    have h2 := abs_lt.1 hn
    have h3 : |(l.symm (n * M) : ℝ) - θ| < r := by rw [abs_lt]; constructor <;> linarith
    have h4 : l.symm (n * M) ≤ θ + r.toNNReal := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hr.le]; linarith [(abs_lt.1 h3).2]
    have h5 := (l2 _ h4).trans (min_le_left _ _)
    rw [l.apply_symm_apply] at h5
    have h5 : dist (P661.sidesPath (P j) (P661.callerSides (x j).2.1 d) (n * M)) (path v (l.symm (n * M))) ≤ ε / 2 := h5
    rw [path_state hP] at h5
    exact ⟨fun h => (dist_triangle _ _ _).trans (by linarith [(hX _ h3).1 h]), fun h => (dist_triangle _ _ _).trans (by linarith [(hX _ h3).2 h])⟩

theorem coord_dist (u w : E2) (i : Fin 2) : |u i - w i| ≤ dist u w := by
  rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u - w) i

/-- **A path of the tree does not jump where its total length does not jump.** -/
theorem no_hidden (g : P1374.Base (seqData P x t H) ()) (hv : t a = .inr v) {θ : ℝ≥0} (h0 : G (path v) θ = 0) :
    Function.leftLim (fun s => path v s) θ = path v θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · exact leftLim_eq_of_isBot fun _ => zero_le
  have hθ : 0 < θ := pos_iff_ne_zero.2 hθ
  set b := Function.leftLim (fun s => path v s) θ with hb
  set u := path v θ with hu
  have hsum : u 0 + u 1 = b 0 + b 1 := by
    unfold G at h0
    rw [left_tot _ hθ] at h0
    have : tot (path v) θ = u 0 + u 1 := rfl
    linarith
  by_contra hne
  have hD : u 0 ≠ b 0 := fun h => hne (by
    ext i
    fin_cases i
    · exact h.symm
    · change b 1 = u 1; linarith)
  have hD : 0 < |u 0 - b 0| := abs_pos.2 (sub_ne_zero.2 hD)
  obtain ⟨ρ, hρ, h⟩ := state_near g hv θ (show 0 < |u 0 - b 0| / 4 by positivity)
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  obtain ⟨j, h1, ⟨d, hd⟩, h2⟩ := ((h _ (show 0 < ρ / 4 by positivity)).and ((P1374.call_ev g (a := a) (v := v) hv).and (hT.eventually_gt_atTop (4 / ρ)))).exists
  have hT0 : 0 < F05.peelingTime (P j) := (by positivity : 0 < 4 / ρ).trans h2
  have hT1 : 1 / F05.peelingTime (P j) < ρ / 4 := by
    rw [div_lt_iff₀ hT0]; rw [div_lt_iff₀ hρ] at h2; linarith
  obtain ⟨σ, hm, hz, h3, h4⟩ := h1 d hd
  have hex : ∃ n, θ ≤ σ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((θ + ρ) * F05.peelingTime (P j))
    refine ⟨n, ?_⟩
    rw [← lt_div_iff₀ hT0] at hn
    exact NNReal.coe_le_coe.1 (by linarith [(abs_le.1 (h3 n)).1])
  set n := Nat.find hex with hn
  have hn1 : θ ≤ σ n := Nat.find_spec hex
  obtain ⟨q, hq⟩ : ∃ q, n = q + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h, hz] at hn1; exact absurd hn1 (not_le.2 hθ)
  have hn2 : σ q < θ := not_le.1 (Nat.find_min hex (by omega))
  rw [hq] at hn1
  have e1 : ((q + 1 : ℕ) : ℝ) / F05.peelingTime (P j) = q / F05.peelingTime (P j) + 1 / F05.peelingTime (P j) := by push_cast; ring
  have hn1' : (θ : ℝ) ≤ σ (q + 1) := NNReal.coe_le_coe.2 hn1
  have hn2' : (σ q : ℝ) < θ := NNReal.coe_lt_coe.2 hn2
  have k1 := abs_le.1 (h3 q)
  have k2 := abs_le.1 (h3 (q + 1))
  have k3 := (h4 q (by rw [abs_lt]; constructor <;> linarith)).1 hn2
  have k4 := (h4 (q + 1) (by rw [abs_lt]; constructor <;> linarith)).2 hn1
  have k5 := fun i => (coord_dist _ _ i).trans k3
  have k6 := fun i => (coord_dist _ _ i).trans k4
  have hD1 : |u 1 - b 1| = |u 0 - b 0| := by rw [show u 1 - b 1 = -(u 0 - b 0) by linarith, abs_neg]
  have key : ∀ i, vec (P j) (P661.callerSides (x j).2.1 d (q + 1)) i = vec (P j) (P661.callerSides (x j).2.1 d q) i → |u i - b i| = |u 0 - b 0| → False := by
    intro i h5 h6
    have h7 := k5 i
    have h8 := k6 i
    rw [h5] at h8
    have : |u i - b i| ≤ |u 0 - b 0| / 4 + |u 0 - b 0| / 4 := by
      rw [show u i - b i = (vec (P j) (P661.callerSides (x j).2.1 d q) i - b i) - (vec (P j) (P661.callerSides (x j).2.1 d q) i - u i) by ring]
      exact (abs_sub _ _).trans (add_le_add h7 h8)
    linarith
  rcases step_one (x j).2.1 d q with h5 | h5
  · exact key 0 (by rw [vec_zero, vec_zero, h5]) rfl
  · exact key 1 (by rw [vec_one, vec_one, h5]) hD1

/-- **States before and after the step of a jump.** -/
theorem jump_state (g : P1374.Base (seqData P x t H) ()) (hv : t a = .inr v) {θ : ℝ≥0} (h0 : G (path v) θ ≠ 0) {I : ℕ → ℕ}
    (hA : P1374.At (seqData P x t H) () a v I θ) (hI : ∀ᶠ j in atTop, ∃ e, (requestTrace (x j) a)[I j]? = some e) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) a = some d → ∀ n : ℕ, |(n : ℝ) / F05.peelingTime (P j) - θ| < ρ →
        (n ≤ I j → dist (vec (P j) (P661.callerSides (x j).2.1 d n)) (Function.leftLim (fun s => path v s) θ) ≤ ε) ∧
          (I j < n → dist (vec (P j) (P661.callerSides (x j).2.1 d n)) (path v θ) ≤ ε) := by
  have hg : 0 < |G (path v) θ| := abs_pos.2 h0
  obtain ⟨ρ, hρ, h⟩ := state_near g hv θ (show 0 < min ε (|G (path v) θ| / 32) by positivity)
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  have h4 : ∀ᶠ j in atTop, 4 / P j < |G (path v) θ| / 16 :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop g.scale).eventually_lt_const (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h _ (show 0 < ρ / 4 by positivity), hT.eventually_gt_atTop (4 / ρ), hA.near g hv (show 0 < ρ / 4 by positivity), hA.size g hv (show 0 < |G (path v) θ| / 8 by positivity),
    g.ring a (|G (path v) θ| / 16) (by positivity), h4, hI, (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0] with j h1 h2 h3 h5 h6 h7 ⟨ev, hev⟩ hP d hd
  have hT0 : 0 < F05.peelingTime (P j) := (by positivity : 0 < 4 / ρ).trans h2
  have hT1 : 1 / F05.peelingTime (P j) < ρ / 4 := by
    rw [div_lt_iff₀ hT0]; rw [div_lt_iff₀ hρ] at h2; linarith
  obtain ⟨σ, hm, -, -, h8⟩ := h1 d hd
  have h3 : |(I j : ℝ) / F05.peelingTime (P j) - θ| ≤ ρ / 4 := h3
  have h5 : abs ((stepSize ev.step : ℝ) / P j - |G (path v) θ|) ≤ |G (path v) θ| / 8 := h5 ev hev
  have htr : requestTrace (x j) a = callerTrace (x j).2.1 d := by simp [requestTrace, hd]
  have hev' : (callerTrace (x j).2.1 d)[I j]? = some ev := htr ▸ hev
  have h9 := (step_size (x j).2.1 d hP hev' (h6 ev (List.mem_of_getElem? hev)) (by positivity) rfl).1
  set D := P1153.sum (P j) (P661.callerSides (x j).2.1 d) (I j + 1) - P1153.sum (P j) (P661.callerSides (x j).2.1 d) (I j) with hD
  have hbig : |G (path v) θ| / 2 < |D| := by
    have := abs_le.1 h5; have := abs_le.1 h9; linarith
  have e1 : ((I j + 1 : ℕ) : ℝ) / F05.peelingTime (P j) = I j / F05.peelingTime (P j) + 1 / F05.peelingTime (P j) := by push_cast; ring
  have r1 := h8 (I j) (by linarith)
  have hp1 : 0 < 1 / F05.peelingTime (P j) := by positivity
  have r2 := h8 (I j + 1) (by have := abs_le.1 h3; rw [abs_lt, e1]; constructor <;> linarith)
  have hsum : ∀ n, P1153.sum (P j) (P661.callerSides (x j).2.1 d) n = vec (P j) (P661.callerSides (x j).2.1 d n) 0 + vec (P j) (P661.callerSides (x j).2.1 d n) 1 :=
    fun n => by unfold P1153.sum; rw [vec_zero, vec_one, add_div]
  have hclose : ∀ w : E2, dist (vec (P j) (P661.callerSides (x j).2.1 d (I j))) w ≤ min ε (|G (path v) θ| / 32) →
      dist (vec (P j) (P661.callerSides (x j).2.1 d (I j + 1))) w ≤ min ε (|G (path v) θ| / 32) → False := by
    intro w w1 w2
    have w3 := tot_dist (vec (P j) (P661.callerSides (x j).2.1 d (I j + 1))) (vec (P j) (P661.callerSides (x j).2.1 d (I j)))
    rw [← hsum, ← hsum] at w3
    have w4 := dist_triangle_right (vec (P j) (P661.callerSides (x j).2.1 d (I j + 1))) (vec (P j) (P661.callerSides (x j).2.1 d (I j))) w
    have := min_le_right ε (|G (path v) θ| / 32)
    linarith
  have s1 : σ (I j) < θ := by
    by_contra h
    have h := not_lt.1 h
    exact hclose _ (r1.2 h) (r2.2 (h.trans (hm (Nat.le_succ _))))
  have s2 : θ ≤ σ (I j + 1) := by
    by_contra h
    exact hclose _ (r1.1 s1) (r2.1 (not_le.1 h))
  refine fun n hn => ⟨fun h => ((h8 n hn).1 ((hm h).trans_lt s1)).trans (min_le_left _ _), fun h => ((h8 n hn).2 (s2.trans (hm h))).trans (min_le_left _ _)⟩

/-- States near a time without a jump. -/
theorem quiet_state (g : P1374.Base (seqData P x t H) ()) (hv : t a = .inr v) {θ : ℝ≥0} (h0 : G (path v) θ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) a = some d → ∀ n : ℕ, |(n : ℝ) / F05.peelingTime (P j) - θ| < ρ →
        dist (vec (P j) (P661.callerSides (x j).2.1 d n)) (path v θ) ≤ ε := by
  obtain ⟨ρ, hρ, h⟩ := state_near g hv θ hε
  refine ⟨ρ, hρ, (h 1 one_pos).mono fun j hj d hd n hn => ?_⟩
  obtain ⟨σ, -, -, -, h1⟩ := hj d hd
  rcases lt_or_ge (σ n) θ with h2 | h2
  · rw [← no_hidden g hv h0]; exact (h1 n hn).1 h2
  · exact (h1 n hn).2 h2

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.jump_state
#print axioms CriticalFK.P1694.quiet_state
