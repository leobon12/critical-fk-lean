import CriticalFK.P144Side

/-! The auxiliary model built from the two side charts, and the value of every
occurrence label. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07 Lam

variable {v : CornerPath} {R : ℕ → ℝ}

/-- Reflection for the right side. -/
def flp : Side → ℂ → ℂ
  | .left => id
  | .right => starRingEnd ℂ

def sg : Side → ℝ
  | .left => 1
  | .right => -1

theorem flp_flp (a : Side) (z : ℂ) : flp a (flp a z) = z := by cases a <;> simp [flp]
theorem flp_inj (a : Side) : Function.Injective (flp a) := fun z w h => by
  rw [← flp_flp a z, h, flp_flp]
theorem norm_flp (a : Side) (z : ℂ) : ‖flp a z‖ = ‖z‖ := by cases a <;> simp [flp]
theorem flp_re (a : Side) (z : ℂ) : (flp a z).re = z.re := by cases a <;> simp [flp]
theorem flp_im (a : Side) (z : ℂ) : (flp a z).im = sg a * z.im := by cases a <;> simp [flp, sg]
theorem flp_ofReal (a : Side) (x : ℝ) : flp a (x : ℂ) = x := by cases a <;> simp [flp]
theorem flp_continuous (a : Side) : Continuous (flp a) := by
  cases a
  · exact continuous_id
  · exact Complex.continuous_conj
theorem sg_sq (a : Side) : sg a * sg a = 1 := by cases a <;> simp [sg]
theorem sg_other {a b : Side} (hab : a ≠ b) : sg a = -sg b := by
  cases a <;> cases b <;> simp_all [sg]

def flpH (a : Side) : ℂ ≃ₜ ℂ where
  toFun := flp a
  invFun := flp a
  left_inv := flp_flp a
  right_inv := flp_flp a
  continuous_toFun := flp_continuous a
  continuous_invFun := flp_continuous a

theorem diam_real (t : ℝ≥0) : (diameterPoint v t).im = 0 := by simp [diameterPoint]
theorem flp_diam (a : Side) (t : ℝ≥0) : flp a (diameterPoint v t) = diameterPoint v t :=
  flp_ofReal a _

variable (hv : CornerRegular v) (h : RadiusBounds v R)

/-- Chart of side `a`, in the upper half disk. -/
def chart (a : Side) : ℂ → ℂ := (comb hv h a).exists_chart.choose

theorem chart_spec (a : Side) : ContinuousOn (chart hv h a) (closedBall 0 1) ∧
    (∃ e : ball (0 : ℂ) 1 ≃ₜ (comb hv h a).Reg, ∀ z, chart hv h a z.val = (e z).val) ∧
    chart hv h a '' sphere 0 1 = frontier (comb hv h a).Reg ∧
    (∀ z ∈ sphere (0 : ℂ) 1, chart hv h a z ∉ (comb hv h a).Reg) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, chart hv h a (pt (comb hv h a).L u) =
      Complex.exp ((Real.pi * u : ℝ) * Complex.I)) ∧
    (∀ p ∈ (comb hv h a).Blow, p.1.im = 0 → (comb hv h a).U p ∈ Icc 1 (comb hv h a).L ∧
      chart hv h a (pt (comb hv h a).L ((comb hv h a).U p)) = (comb hv h a).F p) ∧
    ∀ u ∈ Icc 1 (comb hv h a).L, ∃ p ∈ (comb hv h a).Blow, p.1.im = 0 ∧ (comb hv h a).U p = u :=
  (comb hv h a).exists_chart.choose_spec

def model : AuxiliaryModel v where
  radius n := R n / 2
  sideMap a z := OnePoint.some (flp a (chart hv h a z))
  occurrence u := OnePoint.some (flp u.val.1 (chart hv h u.val.1
    (pt (contourEnd v u.val.1) u.val.2)))

/-- Planar position of an occurrence. -/
def plc (u : Occurrence v) : ℂ :=
  flp u.val.1 (chart hv h u.val.1 (pt (contourEnd v u.val.1) u.val.2))

theorem half_bounds (h : RadiusBounds v R) : RadiusBounds v (fun n => R n / 2) := by
  intro n j hj
  obtain ⟨h1, h2, h3, h4⟩ := h n j hj
  exact ⟨by linarith, by linarith, by linarith, fun m k hm hk => by linarith [h4 m k hm hk]⟩

theorem model_tangent : TangentConfiguration v (model hv h) :=
  tangentConfiguration_of_bounds hv (half_bounds h)

theorem mem_disk {n : ℕ} {j : ℝ≥0 × Side} (hj : jumpEnumeration v n = some j) (z : ℂ) :
    z ∈ tangentDisk v (model hv h) n ↔
      ‖flp j.2 z - pos v n‖ ^ 2 ≤ R n * (flp j.2 z).im := by
  have hr := (h n j hj).1
  have hc : tangentCenter v (model hv h) n = ⟨pos v n, sg j.2 * (R n / 2)⟩ := by
    simp only [tangentCenter, hj, pos_eq hj]
    obtain ⟨t, a⟩ := j
    cases a <;> apply Complex.ext <;> simp [diameterPoint, sg, model]
  have e1 := Complex.sq_norm (flp j.2 z - pos v n)
  have e2 := Complex.sq_norm (z - ⟨pos v n, sg j.2 * (R n / 2)⟩)
  rw [Complex.normSq_apply] at e1 e2
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    flp_re, flp_im] at e1 e2
  have hs := sg_sq j.2
  simp only [tangentDisk, hj, Option.isSome_some, ite_true, hc, mem_closedBall, dist_eq_norm]
  change _ ≤ R n / 2 ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R n / 2), e1, e2, flp_im]
  have hs2 : sg j.2 * z.im * (sg j.2 * z.im) = z.im * z.im := by
    linear_combination (z.im * z.im) * hs
  have hs3 : sg j.2 * (R n / 2) * (sg j.2 * (R n / 2)) = (R n / 2) ^ 2 := by
    linear_combination ((R n / 2) ^ 2) * hs
  constructor <;> intro hh <;> nlinarith

theorem region_iff (a : Side) (z : ℂ) :
    z ∈ sideRegion v (model hv h) a ↔ flp a z ∈ (comb hv h a).Reg := by
  have him : (if a = .left then 0 < z.im else z.im < 0) ↔ 0 < (flp a z).im := by
    cases a <;> simp [flp]
  simp only [sideRegion, Comb.Reg, mem_ofPred_eq, him, norm_flp]
  refine and_congr_right fun _ => and_congr_right fun hi => ?_
  constructor
  · intro hz n hn
    have hn' := hn
    obtain ⟨j, hj, rfl⟩ := hn'
    have := (mem_disk hv h hj z).not.mp (hz n)
    rw [comb_r hv h hn]
    show 2 * (R n / 2) * (flp j.2 z).im < ‖flp j.2 z - pos v n‖ ^ 2
    linarith [not_le.mp this]
  · intro hz n
    cases hj : jumpEnumeration v n with
    | none => simp [tangentDisk, hj]
    | some j =>
      rw [mem_disk hv h hj]
      have hr := (h n j hj).1
      by_cases hja : j.2 = a
      · subst hja
        have h1 := hz n ⟨j, hj, rfl⟩
        rw [comb_r hv h ⟨j, hj, rfl⟩] at h1
        change 2 * (R n / 2) * (flp j.2 z).im < ‖flp j.2 z - pos v n‖ ^ 2 at h1
        linarith
      · have : (flp j.2 z).im < 0 := by
          rw [flp_im, sg_other hja]; rw [flp_im] at hi; linarith
        have h2 := mul_neg_of_pos_of_neg hr this
        nlinarith [sq_nonneg ‖flp j.2 z - pos v n‖]

theorem one_lt_end' (hv : CornerRegular v) (h : RadiusBounds v R) (a : Side) :
    1 < contourEnd v a := by
  rw [← comb_L hv h a]; exact (comb hv h a).one_lt_L

/-- The value `x + 2 r s (κ + i s)` on the tangent circle. -/
def rim (v : CornerPath) (R : ℕ → ℝ) (n : ℕ) (κ : ℝ) : ℂ :=
  pos v n + (R n * √(1 - κ ^ 2) : ℝ) * (⟨κ, √(1 - κ ^ 2)⟩ : ℂ)

def TargetPos (u : Occurrence v) : Prop := IsTargetCopy v u ∧ plc hv h u = 1
def TipPos (u : Occurrence v) : Prop := ∃ t, IsTipCopy v t u ∧ plc hv h u = diameterPoint v t
def ArcPos (u : Occurrence v) : Prop := u.val.2 ∈ Ioo (0 : ℝ) 1 ∧
  plc hv h u = flp u.val.1 (Complex.exp ((Real.pi * u.val.2 : ℝ) * Complex.I))
def RimPos (u : Occurrence v) : Prop := ∃ n t κ, jumpEnumeration v n = some (t, u.val.1) ∧
  κ ∈ Ioo (-1 : ℝ) 1 ∧
  u.val.2 = contourBefore v u.val.1 t + jumpDuration n * ((1 + κ) / 2) ∧
  plc hv h u = flp u.val.1 (rim v R n κ)

theorem before_zero (a : Side) : contourBefore v a 0 = 1 := by
  have : ∀ n, durationBefore v a 0 n = 0 := fun n => ite_eq_right (by
    rintro ⟨j, _, _, hj⟩; exact not_lt_bot hj)
  simp [contourBefore, this]

include hv in
theorem diam_life : diameterPoint v v.1.toNNReal = 1 := by
  have hT : v.1.toReal ≠ 0 := (ENNReal.toReal_pos hv.1.ne' hv.2.1.ne).ne'
  have : ((v.1.toNNReal : ℝ≥0) : ℝ) = v.1.toReal := rfl
  rw [diameterPoint, this, mul_div_assoc, div_self hT]; norm_num

include hv in
theorem before_life (a : Side) : contourBefore v a v.1.toNNReal = contourEnd v a := by
  rw [P142.contourBefore_eq, ← P142.contourEnd_eq hv.2.1]

theorem occ_cases (u : Occurrence v) :
    TargetPos hv h u ∨ TipPos hv h u ∨ ArcPos hv h u ∨ RimPos hv h u := by
  obtain ⟨⟨a, x⟩, hx0, hxL⟩ := u
  dsimp only at hx0 hxL
  obtain ⟨_, _, _, _, harc, hval, hsur⟩ := chart_spec hv h a
  have hL := comb_L hv h a
  rw [hL] at harc hval hsur
  rcases le_or_gt x 1 with h1 | h1
  · have hP : plc hv h ⟨(a, x), hx0, hxL⟩ =
        flp a (Complex.exp ((Real.pi * x : ℝ) * Complex.I)) := congrArg (flp a) (harc x ⟨hx0, h1⟩)
    rcases hx0.eq_or_lt with h0 | h0
    · left
      refine ⟨.inl h0.symm, ?_⟩
      rw [hP, ← h0]; cases a <;> simp [flp]
    · rcases h1.eq_or_lt with h1 | h1
      · right; left
        refine ⟨0, ⟨by simpa using hv.1, .inl ?_⟩, ?_⟩
        · show x = _
          rw [before_zero, h1]
        · rw [hP, h1]; cases a <;> simp [flp, diameterPoint]
      · right; right; left
        exact ⟨⟨h0, h1⟩, hP⟩
  · obtain ⟨p, hp, hi, hU⟩ := hsur x ⟨h1.le, hxL⟩
    have hP : plc hv h ⟨(a, x), hx0, hxL⟩ = flp a ((comb hv h a).F p) := by
      have := (hval p hp hi).2
      rw [hU] at this
      exact congrArg (flp a) this
    obtain ⟨t, htT, _, hc⟩ := label_value hv h hp hi
    rw [hU] at hc
    rcases hc with ⟨hxt, hF⟩ | ⟨n, κ, hn, hκ, hxn, hF⟩
    · rw [hF, flp_diam] at hP
      rcases htT.eq_or_lt with ht | ht
      · left
        subst ht
        refine ⟨.inr ?_, hP.trans (diam_life hv)⟩
        show x = contourEnd v a
        rcases hxt with e | e
        · rw [e, before_life hv]
        · rw [e, after_end hv]
      · right; left
        exact ⟨t, ⟨(P142.lt_life hv).mpr ht, hxt⟩, hP⟩
    · right; right; right
      exact ⟨n, t, κ, hn, hκ, hxn, by rw [hP, hF]; rfl⟩

end CriticalFK.P144
