import CriticalFK.P1153Node
import CriticalFK.P1311Repair

/-! P1311: the matching of `P1153` with an explicit relation, and with both side lengths before and
after a matched step. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

/-- The step number `i` ends at the image of the time `τ`. -/
abbrev Link (x : PalmSample) (a : S12.Address) (P : ℝ) (K : ℝ≥0) (l : ℝ≥0 ≃o ℝ≥0) (i : ℕ) (τ : ℝ≥0) : Prop :=
  i < (requestTrace x a).length ∧ τ ≤ K ∧ (l τ : ℝ) = (i + 1) / F05.peelingTime P

/-- J1 closeness gives a matching (`P1153.matched_one`, with the relation named). -/
theorem matched_link {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c)
    {P : ℝ} (hP : 1 < P) {w : S12.SidePath} {l : ℝ≥0 ≃o ℝ≥0} {K : ℝ≥0} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 5 * δ + 4 / P < ε)
    (h1 : ∀ t, |(l t : ℝ) - t| ≤ δ) (hlen : 1 / F05.peelingTime P ≤ δ)
    (h2 : ∀ t ≤ K, dist (callerPath x.2.1 c P (l t)) (w t) ≤ δ)
    (hK : ((requestTrace x a).length : ℝ) / F05.peelingTime P + δ ≤ K)
    (hr : ∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs →
      |(runs.length : ℝ) - runs.sum| < δ * P) :
    Matched x a P (G w) K ε (Link x a P K l) := by
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  have htr : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  have h4P : 0 < 4 / P := by positivity
  have hgap : ∀ {τ}, τ ≤ K → |G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ) - G w τ| ≤ 4 * δ :=
    fun hτ => jump_near hδ.le h2 hτ
  have hpos : ∀ {τ : ℝ≥0} {i : ℕ}, (l τ : ℝ) = (i + 1) / F05.peelingTime P → 0 < l τ := by
    intro τ i h
    have : (0 : ℝ) < l τ := by rw [h]; positivity
    exact_mod_cast this
  -- the jump of the finite path at a matched time
  have hjump : ∀ {τ : ℝ≥0} {i : ℕ}, (l τ : ℝ) = (i + 1) / F05.peelingTime P →
      G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ) =
        sum P (P661.callerSides x.2.1 c) (i + 1) - sum P (P661.callerSides x.2.1 c) i := by
    intro τ i h
    rcases sides_jump hP (P661.callerSides x.2.1 c) (hpos h) with ⟨i', h', hG⟩ | ⟨hno, -⟩
    · rw [h, div_left_inj' hT.ne', add_left_inj] at h'
      have : i = i' := by exact_mod_cast h'
      rw [hG, this]
    · exact absurd h (hno i)
  have hstep := fun {τ : ℝ≥0} {i : ℕ} {e} (h : (l τ : ℝ) = (i + 1) / F05.peelingTime P)
      (he : (requestTrace x a)[i]? = some e) =>
    step_size x.2.1 c hP0 (htr ▸ he) (hr e (List.mem_of_getElem? he)) hδ (hjump h)
  constructor
  · rintro i τ i' τ' ⟨-, -, h⟩ ⟨-, -, h'⟩
    rw [← l.lt_iff_lt, ← NNReal.coe_lt_coe, h, h', div_lt_div_iff_of_pos_right hT,
      add_lt_add_iff_right, Nat.cast_lt]
  · rintro i τ ⟨h, h', -⟩
    exact ⟨h, h'⟩
  · rintro i τ ⟨-, -, h⟩
    have e1 : (i : ℝ) / F05.peelingTime P - τ = (l τ - τ) - 1 / F05.peelingTime P := by rw [h]; ring
    have e2 : (0:ℝ) < 1 / F05.peelingTime P := by positivity
    have := abs_le.mp (h1 τ)
    rw [e1, abs_le]
    constructor <;> linarith
  · rintro i τ e ⟨-, hτ, h⟩ he
    have h3 := (hstep h he).1
    have h4 := (abs_abs_sub_abs_le _ _).trans (hgap hτ)
    calc _ ≤ _ := abs_sub_le _ |G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ)| _
      _ ≤ ε := by linarith
  · rintro i τ e ⟨-, hτ, h⟩ he hbig
    obtain ⟨-, h3, h4⟩ := hstep h he
    have h5 := abs_le.mp (hgap hτ)
    have h6 : 2 / P ≤ 4 / P := div_le_div_of_nonneg_right (by norm_num) hP0.le
    cases hf : isFace e.step with
    | true =>
      have := h3 hf
      symm; rw [decide_eq_true_eq]
      by_contra hn
      rw [abs_of_nonpos (not_lt.mp hn)] at hbig
      linarith
    | false =>
      have := h4 hf
      symm; rw [decide_eq_false_iff_not]
      intro hn
      rw [abs_of_pos hn] at hbig
      linarith
  · intro i hi
    let θ : ℝ≥0 := ⟨(i + 1) / F05.peelingTime P, by positivity⟩
    refine ⟨l.symm θ, hi, ?_, by rw [l.apply_symm_apply]; rfl⟩
    have h3 := abs_le.mp (h1 (l.symm θ))
    rw [l.apply_symm_apply] at h3
    have h4 : (θ : ℝ) ≤ (requestTrace x a).length / F05.peelingTime P :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi) hT.le
    have : ((l.symm θ : ℝ≥0) : ℝ) ≤ K := by linarith
    exact_mod_cast this
  · intro τ hτ hbig
    have hne : τ ≠ 0 := by
      rintro rfl
      rw [G_zero, abs_zero] at hbig
      linarith
    have hl : 0 < l τ := by
      have : l 0 < l τ := l.strictMono (pos_iff_ne_zero.mpr hne)
      exact zero_le.trans_lt this
    have h5 := abs_le.mp (hgap hτ)
    have hne' : G (P661.sidesPath P (P661.callerSides x.2.1 c)) (l τ) ≠ 0 := by
      intro h0
      have := hgap hτ
      rw [h0, zero_sub, abs_neg] at this
      linarith
    rcases sides_jump hP (P661.callerSides x.2.1 c) hl with ⟨i, h, hG⟩ | ⟨-, hG⟩
    · refine ⟨i, ?_, hτ, h⟩
      by_contra hn
      refine hne' ?_
      rw [hG, sum, sum, sides_end x.2.1 c (htr ▸ not_lt.mp hn), sub_self]
    · exact absurd hG hne'


/-- One side length. -/
def sd (b : SideLengths) (s : Fin 2) : ℕ := if s = 0 then b.left else b.right

/-- One coordinate of a path. -/
def cd (w : S12.SidePath) (s : Fin 2) (t : ℝ≥0) : ℝ := w t s

theorem cd_left (w : S12.SidePath) (s : Fin 2) (t : ℝ≥0) :
    Tendsto (cd w s) (𝓝[<] t) (𝓝 (Function.leftLim (cd w s) t)) := by
  refine tendsto_leftLim_of_tendsto ?_
  obtain ⟨l, hl⟩ := w.cadlag.tendsto_nhdsLT t
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
  exact ⟨_, (h0.tendsto l).comp hl⟩

theorem cd_dist (u v : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) : |u s - v s| ≤ dist u v := by
  rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u - v) s

theorem sides_cd {P : ℝ} (hP : 1 < P) (c : ℕ → SideLengths) (s : Fin 2) (t : ℝ≥0) :
    cd (P661.sidesPath P c) s t = (sd (c ⌊t / P163.clockMesh P⌋₊) s : ℝ) / P := by
  unfold cd sd
  rw [P661.sidesPath_apply hP]
  fin_cases s <;> simp

theorem mesh_real {P : ℝ} (hP : 1 < P) : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P :=
  Real.coe_toNNReal _ (by have := P163.clock_pos hP; positivity)

/-- Number of steps up to a time. -/
theorem mesh_floor {P : ℝ} (hP : 1 < P) (t : ℝ≥0) :
    ⌊t / P163.clockMesh P⌋₊ = ⌊F05.peelingTime P * t⌋₊ := by
  have hT := P163.clock_pos hP
  have h : ((t / P163.clockMesh P : ℝ≥0) : ℝ) = F05.peelingTime P * t := by
    rw [NNReal.coe_div, mesh_real hP]; field_simp
  rw [Nat.floor_eq_iff zero_le, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, h]
  push_cast
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

/-- Both side lengths at a matched step: value after it, left limit before it. -/
theorem link_sides {x : PalmSample} {a : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}
    {P : ℝ} (hP : 1 < P) {w : S12.SidePath} {l : ℝ≥0 ≃o ℝ≥0} {K : ℝ≥0} {δ : ℝ}
    (h2 : ∀ t ≤ K, dist (callerPath x.2.1 c P (l t)) (w t) ≤ δ) {i : ℕ} {τ : ℝ≥0}
    (h : Link x a P K l i τ) (s : Fin 2) :
    |(sd (P661.callerSides x.2.1 c (i + 1)) s : ℝ) / P - cd w s τ| ≤ δ ∧
      |(sd (P661.callerSides x.2.1 c i) s : ℝ) / P - Function.leftLim (cd w s) τ| ≤ δ := by
  obtain ⟨-, hτ, hl⟩ := h
  have hT := P163.clock_pos hP
  have hval : ∀ {t : ℝ≥0} {n : ℕ}, (n : ℝ) ≤ F05.peelingTime P * t → F05.peelingTime P * t < n + 1 →
      cd (callerPath x.2.1 c P) s t = (sd (P661.callerSides x.2.1 c n) s : ℝ) / P := by
    intro t n h1 h2
    rw [P661.callerPath_eq, sides_cd hP, mesh_floor hP,
      (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩]
  have hT' : F05.peelingTime P * (l τ : ℝ) = i + 1 := by rw [hl]; field_simp
  constructor
  · have h3 := (cd_dist _ _ s).trans (h2 τ hτ)
    rw [← hval (t := l τ) (n := i + 1) (by rw [hT']; push_cast; rfl) (by rw [hT']; push_cast; linarith)]
    exact h3
  · have hlpos : 0 < l τ := by
      have : (0 : ℝ) < l τ := by rw [hl]; positivity
      exact_mod_cast this
    have hτ0 : 0 < τ := by
      have h0 : l 0 = 0 := l.map_bot
      rw [← h0] at hlpos
      exact l.lt_iff_lt.mp hlpos
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub (cd_left w s τ)).abs) ?_
    have hc : ContinuousAt (fun u => (l u : ℝ)) τ := (NNReal.continuous_coe.comp l.continuous).continuousAt
    have hlt : (i : ℝ) / F05.peelingTime P < l τ := by
      rw [hl]; exact div_lt_div_of_pos_right (by linarith) hT
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually_const_lt hlt), self_mem_nhdsWithin]
      with u hu hu'
    have hlu : (l u : ℝ) < l τ := by exact_mod_cast l.strictMono hu'
    rw [← hval (t := l u) (n := i) (by rw [div_lt_iff₀ hT] at hu; linarith)
      (by rw [← hT']; exact mul_lt_mul_of_pos_left hlu hT)]
    exact (cd_dist _ _ s).trans (h2 u ((le_of_lt hu').trans hτ))

end CriticalFK.P1311
