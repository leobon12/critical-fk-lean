import CriticalFK.P1644Corner
import CriticalFK.P1160Step
import CriticalFK.P1311Times

/-! P1644: the side lengths of a caller at the steps near one time of the limit: before the jump they are near the left limit,
after it near the value. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1644
open I01 S08 P1153 P1374 P143

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- One side length of the primary caller `a` after `i` steps. -/
abbrev len (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (j i : ℕ) (s : Fin 2) : ℕ := P1311.sd (P1311.fs (p.finite j ω) a i) s

/-- One side of the limit path. -/
abbrev sw (v : S12.PrimaryNode) (s : Fin 2) : ℝ≥0 → ℝ := (side (path v) s).val

theorem G_eq (v : S12.PrimaryNode) (t : ℝ≥0) :
    G (path v) t = (sw v 0 t - Function.leftLim (sw v 0) t) + (sw v 1 t - Function.leftLim (sw v 1) t) := by
  have h : Function.leftLim (tot (path v)) t = Function.leftLim (sw v 0) t + Function.leftLim (sw v 1) t := by
    rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | h0
    · rw [leftLim_zero, leftLim_zero, leftLim_zero]; rfl
    · have := leftNeBot h0
      exact leftLim_eq_of_tendsto ((P1311.cd_left (path v) 0 t).add (P1311.cd_left (path v) 1 t))
  unfold G
  rw [h]
  change (sw v 0 t + sw v 1 t) - _ = _
  ring

theorem jump_some {t : ℝ≥0} (h : G (path v) t ≠ 0) : ∃ i, J (sw v i) t := by
  by_contra hn
  push Not at hn
  have h0 := hn 0
  have h1 := hn 1
  unfold J at h0 h1
  push Not at h0 h1
  rw [G_eq, h0, h1] at h
  simp at h

theorem flat (hF : Fine (side (path v), life v)) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < life v) (h : G (path v) t = 0) (s : Fin 2) :
    Function.leftLim (sw v s) t = sw v s t := by
  by_contra hs
  obtain ⟨s', hs'⟩ : ∃ s' : Fin 2, s ≠ s' := ⟨s + 1, by fin_cases s <;> decide⟩
  refine hF t t 0 ht ⟨s, s', hs', .inl ⟨hs, fun h' => hs ?_⟩⟩
  rw [G_eq] at h
  change Function.leftLim (sw v s') t = sw v s' t at h'
  fin_cases s <;> fin_cases s' <;> simp only [Fin.zero_eta, Fin.mk_one, ne_eq, not_true_eq_false] at hs' h' ⊢ <;> linarith

/-- Close steps and a close path, by one change of time which matches the jumps. -/
theorem change (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∀ᶠ j in atTop, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ δ) ∧
      (∀ t ≤ top v, ∀ s, |(len p ω a j ⌊T p j * l t⌋₊ s : ℝ) / p.scale j - sw v s t| ≤ δ) ∧
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) (10 * δ) (P1311.Link (p.finite j ω) a (p.scale j) (top v) l) := by
  have hP := g.scale
  obtain ⟨h1, h2, h3⟩ := node_parts hP hv (g.node a) (g.life a v hv)
  have h4 : ∀ᶠ j in atTop, 4 / p.scale j < 5 * δ :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop hP).eventually_lt_const (by positivity)
  have h5 : ∀ᶠ j in atTop, 1 / T p j ≤ δ :=
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop hP)).eventually_lt_const hδ).mono fun _ h => h.le
  filter_upwards [h1, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 by linarith),
    h3 δ hδ (top v), h4, h5, g.ring a δ hδ, hP.eventually_gt_atTop 1] with j ⟨c, hc⟩ h2 h3 h4 h5 h6 h7
  obtain ⟨l, l1, l2⟩ := h3 c hc
  refine ⟨l, l1, fun t ht s => ?_, P1311.matched_link hc h7 hδ (by linarith) l1 h5 l2 ?_ h6⟩
  · have h8 := (P1311.cd_dist _ _ s).trans (l2 t ht)
    have h9 : callerPath (p.finite j ω).2.1 c (p.scale j) (l t) s =
        (P1311.sd (P661.callerSides (p.finite j ω).2.1 c ⌊T p j * l t⌋₊) s : ℝ) / p.scale j := by
      rw [P661.callerPath_eq, ← P1311.mesh_floor h7]
      exact P1311.sides_cd h7 _ s _
    rw [h9] at h8
    rw [len, P1311.fs_some hc]
    exact h8
  · rw [top, Real.coe_toNNReal _ (by positivity)]
    linarith

/-- Both sides of the path near one time. -/
theorem path_near (v : S12.PrimaryNode) (θ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ≥0, |(u : ℝ) - θ| < η → ∀ s,
    (u < θ → |sw v s u - Function.leftLim (sw v s) θ| ≤ ε) ∧ (θ ≤ u → |sw v s u - sw v s θ| ≤ ε) := by
  have h1 : ∀ s, ∀ᶠ u in 𝓝 θ, u < θ → |sw v s u - Function.leftLim (sw v s) θ| ≤ ε := fun s => by
    have := (P1311.cd_left (path v) s θ).eventually (Metric.closedBall_mem_nhds _ hε)
    exact eventually_nhdsWithin_iff.1 this
  have h2 : ∀ s, ∀ᶠ u in 𝓝 θ, θ ≤ u → |sw v s u - sw v s θ| ≤ ε := fun s => by
    have hc : ContinuousWithinAt (sw v s) (Ici θ) θ := continuousWithinAt_Ioi_iff_Ici.1 ((side (path v) s).property.1 θ)
    exact eventually_nhdsWithin_iff.1 (hc.eventually (Metric.closedBall_mem_nhds _ hε))
  have h3 := (eventually_all.2 h1).and (eventually_all.2 h2)
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  exact ⟨η, hη, fun u hu s => ⟨(h4 (by rwa [NNReal.dist_eq])).1 s, (h4 (by rwa [NNReal.dist_eq])).2 s⟩⟩

theorem lt_top {θ : ℝ≥0} (hl : life v ≠ ⊤) (h : (θ : ℝ≥0∞) < life v) : (θ : ℝ) + 2 < top v := by
  rw [top, Real.coe_toNNReal _ (by positivity)]
  have : (θ : ℝ) < (life v).toReal := by
    rw [← ENNReal.coe_toReal]; exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hl).2 h
  linarith

/-- **Steps near one time.** `y` separates the steps before the jump from those after it. -/
theorem split_raw (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) {I : ℕ → ℕ}
    (hI : G (path v) θ ≠ 0 → At p ω a v I θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∃ y : ℝ, (G (path v) θ ≠ 0 → y = (I j + 1) / T p j) ∧
      ∀ i : ℕ, |(i : ℝ) / T p j - θ| ≤ δ → ∀ s,
        ((i : ℝ) / T p j < y → |(len p ω a j i s : ℝ) / p.scale j - Function.leftLim (sw v s) θ| ≤ ε) ∧
        (y ≤ (i : ℝ) / T p j → |(len p ω a j i s : ℝ) / p.scale j - sw v s θ| ≤ ε) := by
  obtain ⟨η, hη, hN⟩ := path_near v θ (half_pos hε)
  obtain ⟨ε₀, h0, hA⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ᶠ j in atTop, ∀ R, G (path v) θ ≠ 0 →
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε R → R (I j) θ := by
    by_cases h : G (path v) θ = 0
    · exact ⟨1, one_pos, fun ε _ => Eventually.of_forall fun j R h' => absurd h h'⟩
    · obtain ⟨ε₀, h0, h1⟩ := hI h
      exact ⟨ε₀, h0, fun ε hε => (h1 ε hε).mono fun j h2 R _ M => h2 R M⟩
  obtain ⟨δ, hδ, d1, d2, d3, d4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ ε / 2 ∧ 2 * δ < η ∧ 10 * δ ≤ ε₀ := by
    refine ⟨min (1/2) (min (ε/2) (min (η/3) (ε₀/10))), by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (1/2) (min (ε/2) (min (η/3) (ε₀/10)))).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    · have := (min_le_right (1/2) (min (ε/2) (min (η/3) (ε₀/10)))).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hlt := lt_top (g.life a v hv) hθ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [change g hv hδ d1, hA _ d4, (T_atTop g.scale).eventually_gt_atTop 0] with j ⟨l, l1, l2, M⟩ hA hT
  refine ⟨l θ, fun h => (hA _ h M).2.2, fun i hi s => ?_⟩
  let z : ℝ≥0 := ⟨(i : ℝ) / T p j, by positivity⟩
  have hz : (z : ℝ) = i / T p j := rfl
  have e : l (l.symm z) = z := l.apply_symm_apply z
  have h1 := l1 (l.symm z)
  rw [e, hz] at h1
  have h2 : |((l.symm z : ℝ≥0) : ℝ) - θ| ≤ 2 * δ := by
    have a1 := abs_le.1 h1; have a2 := abs_le.1 hi
    rw [abs_le]; constructor <;> linarith
  have h3 : l.symm z ≤ top v := by
    rw [← NNReal.coe_le_coe]; have := abs_le.1 h2; linarith
  have h4 := l2 _ h3 s
  have h5 : ⌊T p j * (l (l.symm z) : ℝ)⌋₊ = i := by
    rw [e, hz, mul_div_cancel₀ _ hT.ne', Nat.floor_natCast]
  rw [h5] at h4
  have h6 := hN _ (h2.trans_lt d3) s
  have b1 := abs_le.1 h4
  constructor
  · intro h7
    have h8 : l.symm z < θ := by
      rw [← l.lt_iff_lt, e, ← NNReal.coe_lt_coe]; exact h7
    have b2 := abs_le.1 (h6.1 h8)
    rw [abs_le]; constructor <;> linarith
  · intro h7
    have h8 : θ ≤ l.symm z := by
      rw [← l.le_iff_le, e, ← NNReal.coe_le_coe]; exact h7
    have b2 := abs_le.1 (h6.2 h8)
    rw [abs_le]; constructor <;> linarith

/-- Values along steps which converge to a time without a jump. -/
theorem lim_flat (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v)
    (h0 : G (path v) θ = 0) {F : Filter ℕ} (hl : F ≤ atTop) {i : ℕ → ℕ} (hi : Tendsto (fun j => (i j : ℝ) / T p j) F (𝓝 θ)) (s : Fin 2) :
    Tendsto (fun j => (len p ω a j (i j) s : ℝ) / p.scale j) F (𝓝 (sw v s θ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := split_raw g hv hθ (I := fun _ => 0) (fun h => absurd h0 h) (half_pos hε)
  filter_upwards [hl h1, hi.eventually (Metric.closedBall_mem_nhds _ hδ)] with j ⟨y, _, h2⟩ h3
  have h4 := h2 (i j) h3 s
  rw [flat hF hθ h0 s] at h4
  rw [Real.dist_eq]
  rcases lt_or_ge ((i j : ℝ) / T p j) y with h | h
  · exact (h4.1 h).trans_lt (by linarith)
  · exact (h4.2 h).trans_lt (by linarith)

/-- Values along steps up to the jump step. -/
theorem lim_before (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v)
    (h0 : G (path v) θ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I θ) {F : Filter ℕ} (hl : F ≤ atTop) {i : ℕ → ℕ}
    (hi : Tendsto (fun j => (i j : ℝ) / T p j) F (𝓝 θ)) (hb : ∀ᶠ j in F, i j ≤ I j) (s : Fin 2) :
    Tendsto (fun j => (len p ω a j (i j) s : ℝ) / p.scale j) F (𝓝 (Function.leftLim (sw v s) θ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := split_raw g hv hθ (fun _ => hI) (half_pos hε)
  filter_upwards [hl h1, hi.eventually (Metric.closedBall_mem_nhds _ hδ), hb, hl ((T_atTop g.scale).eventually_gt_atTop 0)]
    with j ⟨y, h5, h2⟩ h3 h6 hT
  rw [Real.dist_eq]
  refine ((h2 (i j) h3 s).1 ?_).trans_lt (by linarith)
  rw [h5 h0]
  exact div_lt_div_of_pos_right (by have : (i j : ℝ) ≤ I j := by exact_mod_cast h6
                                    linarith) hT

/-- Values along steps after the jump step. -/
theorem lim_after (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v)
    (h0 : G (path v) θ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I θ) {F : Filter ℕ} (hl : F ≤ atTop) {i : ℕ → ℕ}
    (hi : Tendsto (fun j => (i j : ℝ) / T p j) F (𝓝 θ)) (hb : ∀ᶠ j in F, I j < i j) (s : Fin 2) :
    Tendsto (fun j => (len p ω a j (i j) s : ℝ) / p.scale j) F (𝓝 (sw v s θ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := split_raw g hv hθ (fun _ => hI) (half_pos hε)
  filter_upwards [hl h1, hi.eventually (Metric.closedBall_mem_nhds _ hδ), hb, hl ((T_atTop g.scale).eventually_gt_atTop 0)]
    with j ⟨y, h5, h2⟩ h3 h6 hT
  rw [Real.dist_eq]
  refine ((h2 (i j) h3 s).2 ?_).trans_lt (by linarith)
  rw [h5 h0]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h6) hT.le

/-- One step changes only one side. -/
theorem one_side (x : PalmSample) (a : S12.Address) (i : ℕ) {s s' : Fin 2} (h : s ≠ s') :
    P1311.sd (P1311.fs x a i) s = P1311.sd (P1311.fs x a (i + 1)) s ∨ P1311.sd (P1311.fs x a i) s' = P1311.sd (P1311.fs x a (i + 1)) s' := by
  cases hc : finiteCaller x a with
  | none => left; simp [P1311.fs, hc]
  | some c =>
    rw [P1311.fs_some hc, P1311.fs_some hc]
    rcases Nat.lt_or_ge i (callerTrace x.2.1 c).length with hi | hi
    · have h1 := sides_step x.2.1 c (List.getElem?_eq_getElem hi)
      revert h1
      generalize P661.callerSides x.2.1 c i = b
      generalize P661.callerSides x.2.1 c (i + 1) = b'
      generalize ((callerTrace x.2.1 c)[i]).step = e
      intro h1
      rcases e with ⟨t, k⟩ | ⟨t, r⟩ <;> simp only [lengthStep] at h1 <;> split_ifs at h1 <;> cases h1 <;> cases t <;>
        fin_cases s <;> fin_cases s' <;> simp_all [P1311.sd, SideLengths.set]
    · left; rw [sides_end _ _ hi]

/-- **The jump step does not touch the side which does not jump.** -/
theorem still (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v)
    (h0 : G (path v) θ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I θ) {s s' : Fin 2} (hs : s ≠ s') (hJ : J (sw v s') θ) :
    ∀ᶠ j in atTop, len p ω a j (I j) s = len p ω a j (I j + 1) s := by
  have t1 := at_tendsto g hv hI
  have t2 : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / T p j) atTop (𝓝 θ) := by
    have h3 := t1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at h3
    exact h3.congr fun j => by push_cast; rw [add_div]
  have h1 := lim_before g hv hθ h0 hI le_rfl t1 (.of_forall fun _ => le_rfl) s'
  have h2 := lim_after g hv hθ h0 hI le_rfl t2 (.of_forall fun j => Nat.lt_succ_self _) s'
  filter_upwards [(h1.sub h2).eventually_ne (sub_ne_zero.2 hJ)] with j hj
  refine (one_side (p.finite j ω) a (I j) hs).resolve_right fun h => hj ?_
  simp only [len, h, sub_self]

end CriticalFK.P1644
#print axioms CriticalFK.P1644.still
