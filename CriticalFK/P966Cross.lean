import CriticalFK.P966Cut
import CriticalFK.P1311
import CriticalFK.P1374
import CriticalFK.P1117Final

/-! P966: one step moves one side only, so a limit path has no jump at a time where its total length has none; the word
of a sweep gives the increments of the two sides. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P966
open S08 I01 P1153

theorem length_step {b c : SideLengths} {e : F14.Step} (h : lengthStep b e = some c) :
    c.left = b.left ∨ c.right = b.right := by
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

theorem sides_axis {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (i : ℕ) :
    (P661.callerSides x c (i + 1)).left = (P661.callerSides x c i).left ∨
      (P661.callerSides x c (i + 1)).right = (P661.callerSides x c i).right := by
  rcases lt_or_ge i (callerTrace x c).length with h | h
  · exact length_step (sides_step x c (List.getElem?_eq_getElem h))
  · rw [sides_end x c h]; exact .inl rfl

/-- Close below any time a caller path differs in at most one coordinate. -/
theorem path_axis {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) {P : ℝ} (hP : 1 < P)
    {θ : ℝ≥0} (hθ : 0 < θ) : ∀ᶠ u in 𝓝[<] θ, ∃ s : Fin 2, callerPath x c P u s = callerPath x c P θ s := by
  have hm := P163.clockMesh_pos hP
  set m := P163.clockMesh P
  obtain ⟨n, hn⟩ : ∃ n, ⌈θ / m⌉₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (div_pos hθ hm)).ne'
  have h1 : (n : ℝ≥0) < θ / m := (Nat.lt_ceil (n := n) (a := θ / m)).mp (by omega)
  have h2 : θ / m ≤ (n : ℝ≥0) + 1 := by
    have := Nat.le_ceil (θ / m); rw [hn] at this; exact_mod_cast this
  have h3 : ∀ᶠ u in 𝓝[<] θ, (n : ℝ≥0) < u / m :=
    ((continuous_id.div_const m).continuousAt.eventually_const_lt h1).filter_mono nhdsWithin_le_nhds
  filter_upwards [h3, self_mem_nhdsWithin] with u hu hu'
  have h4 : u / m < θ / m := div_lt_div_of_pos_right hu' hm
  have h5 : ⌊u / m⌋₊ = n := (Nat.floor_eq_iff zero_le).2 ⟨hu.le, h4.trans_le h2⟩
  have h6 : ⌊θ / m⌋₊ = n ∨ ⌊θ / m⌋₊ = n + 1 := by
    rcases h2.lt_or_eq with h | h
    · exact .inl ((Nat.floor_eq_iff zero_le).2 ⟨h1.le, h⟩)
    · right; rw [h]; exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (n + 1)
  rw [P661.callerPath_eq, P661.sidesPath_apply hP, P661.sidesPath_apply hP]
  change ∃ s : Fin 2, (WithLp.toLp 2 ![((P661.callerSides x c ⌊u / m⌋₊).left : ℝ) / P,
    ((P661.callerSides x c ⌊u / m⌋₊).right : ℝ) / P] : EuclideanSpace ℝ (Fin 2)) s =
    (WithLp.toLp 2 ![((P661.callerSides x c ⌊θ / m⌋₊).left : ℝ) / P,
      ((P661.callerSides x c ⌊θ / m⌋₊).right : ℝ) / P] : EuclideanSpace ℝ (Fin 2)) s
  rw [h5]
  rcases h6 with h | h <;> rw [h]
  · exact ⟨0, rfl⟩
  · rcases sides_axis x c n with h7 | h7
    · exact ⟨0, by simp [h7]⟩
    · exact ⟨1, by simp [h7]⟩

theorem coord_dist (u v : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) : |u s - v s| ≤ dist u v := by
  rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u - v) s

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- **No jump of the total length, no jump of the path.** -/
theorem continuous_of_flat (g : P1374.Base p ω) (hv : (p.limit ω).tree a = .inr v) {t : ℝ≥0}
    (h0 : G (path v) t = 0) : ContinuousAt (fun r => path v r) t := by
  have hright : ContinuousWithinAt (fun r => path v r) (Ioi t) t := (path v).cadlag.1 t
  suffices H : lft (path v) t = path v t by
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, hright⟩
    have := lft_tendsto (path v) t
    rwa [H] at this
  rcases eq_or_ne t 0 with rfl | ht
  · exact leftLim_eq_of_isBot fun _ => zero_le
  have ht : 0 < t := pos_iff_ne_zero.2 ht
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hsum : lft (path v) t 0 + lft (path v) t 1 = path v t 0 + path v t 1 := by
    have h1 : Tendsto (tot (path v)) (𝓝[<] t) (𝓝 (lft (path v) t 0 + lft (path v) t 1)) :=
      ((show Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) by fun_prop).tendsto _).comp
        (lft_tendsto (path v) t)
    have h2 := tendsto_nhds_unique h1 (tot_left (path v) t)
    rw [h2]
    have h3 : tot (path v) t - Function.leftLim (tot (path v)) t = 0 := h0
    change _ = tot (path v) t
    linarith
  -- one of the two coordinates does not jump
  have key : ∀ δ : ℝ, 0 < δ → ∃ s : Fin 2, |lft (path v) t s - path v t s| ≤ 3 * δ := by
    intro δ hδ
    obtain ⟨h1, -, h3⟩ := node_parts g.scale hv (g.node a) (g.life a v hv)
    obtain ⟨j, ⟨c, hc⟩, h3, hP⟩ := (h1.and ((h3 δ hδ t).and (g.scale.eventually_gt_atTop 1))).exists
    obtain ⟨l, -, l2⟩ := h3 c hc
    have hlt : 0 < l t := by
      have := l.strictMono ht
      rwa [show l 0 = 0 from l.map_bot] at this
    have hl : Tendsto l (𝓝[<] t) (𝓝[<] (l t)) := tendsto_nhdsWithin_iff.2
      ⟨l.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with u hu using l.strictMono hu⟩
    obtain ⟨u, ⟨s, hs⟩, h4, h5⟩ := ((hl.eventually (path_axis (p.finite j ω).2.1 c hP hlt)).and
      (((lft_tendsto (path v) t).eventually (Metric.closedBall_mem_nhds _ hδ)).and self_mem_nhdsWithin)).exists
    refine ⟨s, ?_⟩
    have b1 := (coord_dist _ _ s).trans (l2 u (le_of_lt h5))
    have b2 := (coord_dist _ _ s).trans (l2 t le_rfl)
    have b3 := (coord_dist _ _ s).trans h4
    rw [hs] at b1
    rw [abs_le] at b1 b2 b3 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have hz : ∃ s : Fin 2, lft (path v) t s = path v t s := by
    by_contra hn
    push Not at hn
    have p0 := abs_pos.2 (sub_ne_zero.2 (hn 0))
    have p1 := abs_pos.2 (sub_ne_zero.2 (hn 1))
    obtain ⟨s, hs⟩ := key (min |lft (path v) t 0 - path v t 0| |lft (path v) t 1 - path v t 1| / 6) (by positivity)
    have q0 := min_le_left |lft (path v) t 0 - path v t 0| |lft (path v) t 1 - path v t 1|
    have q1 := min_le_right |lft (path v) t 0 - path v t 0| |lft (path v) t 1 - path v t 1|
    fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one] at hs <;> linarith
  ext s
  obtain ⟨s', hs'⟩ := hz
  fin_cases s' <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one] at hs' ⊢ <;> linarith

/-! ### Words -/

theorem endpoint_append (w : List RawMove) (z : RawMove) :
    I01.wordEndpoint (w ++ [z]) = wordEndpoint w + I01.wordEndpoint [z] := by
  simp [I01.wordEndpoint]

/-- The word between two steps of a caller gives the increments of its sides. -/
theorem word_sides {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (f : ℕ) :
    ∀ n, f + n ≤ (callerTrace x c).length →
      I01.wordEndpoint ((((callerTrace x c).drop f).take n).map fun e => forgetStep e.step) =
        (((P661.callerSides x c (f + n)).left : ℤ) - (P661.callerSides x c f).left,
          ((P661.callerSides x c (f + n)).right : ℤ) - (P661.callerSides x c f).right)
  | 0, _ => by simp [I01.wordEndpoint]
  | n + 1, h => by
    have hlt : f + n < (callerTrace x c).length := by omega
    have he : (callerTrace x c)[f + n]? = some (callerTrace x c)[f + n] := List.getElem?_eq_getElem hlt
    rw [List.take_add_one, List.getElem?_drop, he, Option.toList_some, List.map_append, List.map_singleton,
      endpoint_append, word_sides x c f n (by omega), ← P1117.step_change (sides_step x c he)]
    ext <;> simp [add_assoc]

theorem stepWordPath_apply {P : ℝ} (hP : 1 < P) (w : List RawMove) (u : ℝ≥0) : stepWordPath P w u =
    WithLp.toLp 2 ![((I01.wordEndpoint (w.take ⌊u / P163.clockMesh P⌋₊)).1 : ℝ) / P,
      ((I01.wordEndpoint (w.take ⌊u / P163.clockMesh P⌋₊)).2 : ℝ) / P] := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  unfold stepWordPath GMCTilings.stepPath
  rw [dite_eq_left h]
  rfl

/-- The path of a sweep is a piece of the path of its caller. -/
theorem word_cut {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) {P : ℝ} (hP : 1 < P)
    {f h : ℕ} (hfh : f ≤ h) (hh : h ≤ (callerTrace x c).length) (u : ℝ≥0) :
    stepWordPath P ((((callerTrace x c).drop f).take (h - f)).map fun e => forgetStep e.step) u =
      callerPath x c P (min (f * P163.clockMesh P + u) (h * P163.clockMesh P)) -
        callerPath x c P (f * P163.clockMesh P) := by
  have hm := P163.clockMesh_pos hP
  have e1 : ⌊(f * P163.clockMesh P) / P163.clockMesh P⌋₊ = f := by
    rw [mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast]
  have e2 : ⌊min (f * P163.clockMesh P + u) (h * P163.clockMesh P) / P163.clockMesh P⌋₊ =
      f + min ⌊u / P163.clockMesh P⌋₊ (h - f) := by
    have h1 : min (f * P163.clockMesh P + u) (h * P163.clockMesh P) / P163.clockMesh P =
        min (f + u / P163.clockMesh P) h := by
      rw [← min_div_div_right hm.le, add_div, mul_div_cancel_right₀ _ hm.ne', mul_div_cancel_right₀ _ hm.ne']
    have fl : ⌊(f : ℝ≥0) + u / P163.clockMesh P⌋₊ = f + ⌊u / P163.clockMesh P⌋₊ := by
      rw [add_comm, Nat.floor_add_natCast zero_le, add_comm]
    rw [h1]
    rcases le_total (f + u / P163.clockMesh P) h with h2 | h2
    · rw [min_eq_left h2, fl]
      have := Nat.floor_mono h2
      rw [fl, Nat.floor_natCast] at this
      omega
    · rw [min_eq_right h2, Nat.floor_natCast]
      have := Nat.floor_mono h2
      rw [fl, Nat.floor_natCast] at this
      omega
  rw [stepWordPath_apply hP, ← List.map_take, List.take_take, word_sides x c f _ (by omega), P661.callerPath_eq,
    P661.sidesPath_apply hP, P661.sidesPath_apply hP, e1, e2]
  ext s
  fin_cases s <;> simp [sub_div]

end CriticalFK.P966
