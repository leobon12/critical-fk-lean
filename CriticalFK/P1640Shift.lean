import CriticalFK.P1640Scale
import CriticalFK.P964Law

/-! P1640: two data with the same limit and, from some stage on, the same stages, read in units whose quotient tends to
one. The mesh clauses and the requests pass from the first to the second, sample by sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open S08 I01

abbrev Stage := Σ x : PalmSample, ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST1.Sphere

@[elab_as_elim]
theorem stage_elim {C : ∀ x : PalmSample, (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST1.Sphere) → Prop}
    {x x' H H'} (e : (⟨x, H⟩ : Stage) = ⟨x', H'⟩) (h : C x' H') : C x H := by
  cases e; exact h

variable {Ω : Type} [MeasurableSpace Ω] {p q : PrimaryData Ω} {ω : Ω}

/-- q has the limit of p, up to the numerical readouts, and the stages of p from some size on, in other units. -/
structure Shift (p q : PrimaryData Ω) (ω : Ω) : Prop where
  scale : Tendsto p.scale atTop atTop
  ratio : Ratio atTop q.scale p.scale
  lim : ∃ r, q.limit ω = { p.limit ω with read := r }
  stage : ∀ᶠ j in atTop, (⟨q.finite j ω, q.placement ω j⟩ : Stage) = ⟨p.finite j ω, p.placement ω j⟩

namespace Shift
variable (S : Shift p q ω)
include S

theorem tree : (q.limit ω).tree = (p.limit ω).tree := by obtain ⟨r, h⟩ := S.lim; rw [h]
theorem cell : (q.limit ω).cell = (p.limit ω).cell := by obtain ⟨r, h⟩ := S.lim; rw [h]
theorem sources : (q.limit ω).sources = (p.limit ω).sources := by obtain ⟨r, h⟩ := S.lim; rw [h]
theorem targets : (q.limit ω).targets = (p.limit ω).targets := by obtain ⟨r, h⟩ := S.lim; rw [h]
theorem perimeter : (q.limit ω).perimeter = (p.limit ω).perimeter := by obtain ⟨r, h⟩ := S.lim; rw [h]; rfl
theorem area : (q.limit ω).area = (p.limit ω).area := by obtain ⟨r, h⟩ := S.lim; rw [h]; rfl
theorem fresh : (q.limit ω).fresh = (p.limit ω).fresh := by obtain ⟨r, h⟩ := S.lim; rw [h]; rfl

theorem finite : ∀ᶠ j in atTop, q.finite j ω = p.finite j ω := S.stage.mono fun _ h => congrArg Sigma.fst h

theorem top : Tendsto q.scale atTop atTop := ratio_top S.scale S.ratio

/-- All comparisons of units which are used. -/
theorem units {θ : ℝ} (hθ : 1 < θ) : ∀ᶠ j in atTop, 1 < p.scale j ∧ 1 < q.scale j ∧ 0 < F05.peelingTime (p.scale j) ∧
    0 < F05.peelingTime (q.scale j) ∧ q.scale j ≤ θ * p.scale j ∧ p.scale j ≤ θ * q.scale j ∧
    F05.peelingTime (q.scale j) ≤ θ * F05.peelingTime (p.scale j) ∧
    F05.peelingTime (p.scale j) ≤ θ * F05.peelingTime (q.scale j) := by
  have r1 := S.ratio
  have r2 := ratio_symm r1
  have r3 := ratio_clock S.scale S.ratio
  have r4 := ratio_symm r3
  filter_upwards [S.scale.eventually_gt_atTop 1, S.top.eventually_gt_atTop 1, r1.eventually_le_const hθ, r2.eventually_le_const hθ,
    r3.eventually_le_const hθ, r4.eventually_le_const hθ] with j a b h1 h2 h3 h4
  have ca := P163.clock_pos a
  have cb := P163.clock_pos b
  exact ⟨a, b, ca, cb, (div_le_iff₀ (by linarith)).1 h1, (div_le_iff₀ (by linarith)).1 h2, (div_le_iff₀ ca).1 h3, (div_le_iff₀ cb).1 h4⟩

theorem node (h : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
    atTop (𝓝 ((p.limit ω).tree a))) (a : S12.Address) :
    Tendsto (fun j => finitePrimary (q.finite j ω) (q.scale j) (pairAreaUnit (q.scale j)) a) atTop (𝓝 ((q.limit ω).tree a)) := by
  rw [S.tree]
  exact (tree_rescale S.scale S.ratio (h a)).congr' (S.finite.mono fun j h => by simp only [h])

theorem sweepMesh (h : SweepMesh p ω) : SweepMesh q ω := by
  intro a ε hε
  obtain ⟨s, hs, h⟩ := h a ε hε
  refine ⟨s / 2, by positivity, ?_⟩
  filter_upwards [h, S.stage, S.units one_lt_two] with j h e ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
  refine stage_elim e fun l r h1 h2 => h l r (h1.trans ?_) fun i e h3 h4 h5 => (h2 i e h3 h4 h5).trans ?_
  · nlinarith
  · nlinarith

omit S in
theorem between {t : ℝ} {L : ℝ≥0∞} (h : ENNReal.ofReal t < L) : ∃ t', 0 < t' ∧ t < t' ∧ ENNReal.ofReal t' < L := by
  have h0 : ENNReal.ofReal (max t 0) < L := by rwa [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h0
  have h3 : max t 0 < c := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)] at h1
  exact ⟨c, (le_max_right _ _).trans_lt h3, (le_max_left _ _).trans_lt h3, by rwa [ENNReal.ofReal_coe_nnreal]⟩

/-- A later time in the old unit is a time in the new one. -/
theorem later {t t' : ℝ} (h0 : 0 < t') (h : t < t') : ∀ᶠ j in atTop,
    t * F05.peelingTime (p.scale j) ≤ t' * F05.peelingTime (q.scale j) := by
  rcases le_or_gt t 0 with ht | ht
  · filter_upwards [S.units one_lt_two] with j ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
    exact (mul_nonpos_of_nonpos_of_nonneg ht a3.le).trans (by positivity)
  · filter_upwards [S.units ((one_lt_div ht).2 h)] with j ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ ht] at u4
    linarith

theorem endMesh (h : EndMesh p ω) : EndMesh q ω := by
  intro a ε hε v hv
  rw [S.tree] at hv
  obtain ⟨h0, t, ht, h1, h⟩ := h a ε hε v hv
  obtain ⟨t', a0, a1, a2⟩ := between h1
  refine ⟨h0, t', a0, a2, ?_⟩
  filter_upwards [h, S.stage, S.later a0 a1] with j h e hl
  exact stage_elim e fun l z h1 h2 => h l z (hl.trans h1) h2

theorem ringMesh (h : RingMesh p ω) : RingMesh q ω := by
  intro ε hε
  obtain ⟨⟨s, hs, h1⟩, h2⟩ := h ε hε
  refine ⟨⟨s / 2, by positivity, ?_⟩, fun a => ?_⟩
  · filter_upwards [h1, S.stage, S.units one_lt_two] with j h e ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
    exact stage_elim e fun lo hi h1 => h lo hi (h1.trans (by nlinarith))
  · obtain ⟨s, hs, h2⟩ := h2 a
    refine ⟨s / 2, by positivity, ?_⟩
    filter_upwards [h2, S.stage, S.units one_lt_two] with j h e ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
    exact stage_elim e fun l z e h1 h2 lo hi h3 => h l z e h1 h2 lo hi (h3.trans (by nlinarith))

theorem ringBalance (h : RingBalance p ω) : RingBalance q ω := by
  intro a ε hε
  filter_upwards [h a (ε / 2) (by positivity), S.finite, S.units one_lt_two] with j h e ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
  rw [e]
  exact fun e he side runs hs => (h e he side runs hs).trans_le (by nlinarith)

theorem sliceBalance (h : SliceBalance p ω) : SliceBalance q ω := by
  intro ε hε
  obtain ⟨h1, h2⟩ := h (ε / 2) (by positivity)
  refine ⟨?_, fun a => ?_⟩
  · filter_upwards [h1, S.finite, S.units one_lt_two] with j h e ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
    rw [e]
    exact fun lo hi b1 b2 => (h lo hi b1 b2).trans_le (by nlinarith)
  · filter_upwards [h2 a, S.finite, S.units one_lt_two] with j h e ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩
    rw [e]
    exact fun e he side runs hs lo hi b1 b2 => (h e he side runs hs lo hi b1 b2).trans_le (by nlinarith)

/-- A gap from the cutoff in the old unit is a gap in the new unit, and the same steps are selected. -/
theorem gap {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ c : ℝ, η * p.scale j ≤ |c - κ * p.scale j| →
    η / 4 * q.scale j ≤ |c - κ * q.scale j| ∧ (κ * q.scale j < c ↔ κ * p.scale j < c) := by
  have hr : Tendsto (fun j => |q.scale j / p.scale j - 1|) atTop (𝓝 0) := by simpa using (S.ratio.sub_const 1).abs
  filter_upwards [hr.eventually_le_const (show 0 < η / (2 * κ) by positivity), S.units one_lt_two]
    with j h1 ⟨a1, a2, a3, a4, u1, u2, u3, u4⟩ c hc
  have hp : 0 < p.scale j := by linarith
  have h2 : |κ * q.scale j - κ * p.scale j| ≤ η / 2 * p.scale j := by
    rw [show κ * q.scale j - κ * p.scale j = κ * p.scale j * (q.scale j / p.scale j - 1) by field_simp, abs_mul,
      abs_of_pos (by positivity)]
    calc _ ≤ κ * p.scale j * (η / (2 * κ)) := by gcongr
      _ = _ := by field_simp
  have h3 := abs_le.1 h2
  have hP : 0 < η * p.scale j := by positivity
  have h4 : η / 4 * q.scale j ≤ η / 2 * p.scale j := by nlinarith
  rcases le_abs.1 hc with h | h
  · exact ⟨le_abs.2 (Or.inl (by linarith)), ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

end Shift

/-- The requests at one sample. -/
def RequestsAt (x : PrimaryData Ω) (ω : Ω) : Prop := ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
    (∃ v, (x.limit ω).tree (a ++ [i]) = .inr v) →
    ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℝ), 0 < ε ∧ 0 < ε' ∧ 0 < η ∧
      (∀ v, (x.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) ∧ ∀ᶠ j in atTop,
      (∀ e ∈ requestTrace (x.finite j ω) a,
        η * x.scale j ≤ |(stepSize e.step : ℝ) - ε * x.scale j|) ∧
      ∃ s e c, requestJump (x.finite j ω) a (x.scale j) ε face rank = some (s, e) ∧
        requestJump (x.finite j ω) a (palmBlue (x.finite j ω)) ε' face rank' = some (s, e) ∧
        0 < s ∧ (s : ℝ) ≤ t * F05.peelingTime (x.scale j) ∧
        finiteCaller (x.finite j ω) a = some c ∧
        finiteCaller (x.finite j ω) (a ++ [i]) =
          some (detachedCaller (x.finite j ω).2.1 c e)

theorem Shift.requests (S : Shift p q ω) (h : RequestsAt p ω) : RequestsAt q ω := by
  intro a i hi hv
  rw [S.tree] at hv
  obtain ⟨face, ε, ε', rank, rank', t, η, h1, h2, h3, h4, h5⟩ := h a i hi hv
  obtain ⟨t', a0, a1, a2⟩ : ∃ t', 0 < t' ∧ t < t' ∧ ∀ v, (p.limit ω).tree a = .inr v → ENNReal.ofReal t' < v.2.2.2.2.1 := by
    cases ht : (p.limit ω).tree a with
    | inl u => exact ⟨|t| + 1, by positivity, by linarith [le_abs_self t], fun v hv => by cases hv⟩
    | inr v =>
      obtain ⟨t', b0, b1, b2⟩ := Shift.between (h4 v ht)
      exact ⟨t', b0, b1, fun v' hv' => by cases hv'; exact b2⟩
  refine ⟨face, ε, ε', rank, rank', t', η / 4, h1, h2, by positivity, by rwa [S.tree], ?_⟩
  filter_upwards [h5, S.finite, S.gap (show (0:ℝ) < ε by exact_mod_cast h1) h3, S.later a0 a1]
    with j ⟨b1, s, e, c, b2, b3, b4, b5, b6, b7⟩ hf hg hl
  rw [hf]
  refine ⟨fun e he => (hg _ (b1 e he)).1, s, e, c, ?_, b3, b4, b5.trans hl, b6, b7⟩
  · unfold requestJump at b2 ⊢
    rwa [P873.jumpIndices_congr (P := p.scale j) (P' := q.scale j) (κ := ε) (κ' := ε) (fun e he => (hg _ (b1 e he)).2) face]

end CriticalFK.P1640
