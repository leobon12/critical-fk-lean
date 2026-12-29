import CriticalFK.P481Disc

/-! P481: the closed unit disc is mapped onto the half ring around the red point. -/
noncomputable section
open Set Topology Metric
open scoped Classical unitInterval
namespace CriticalFK.P481
open ST1 S03 P84

theorem incl_side {n : ℕ+} (M : Decorated n) (u : Flag n) (i : Fin 3) (p : Triangle) (h : barycentric p i = 0) :
    flagInclusion M.1.val (across M.1.val i u) p = flagInclusion M.1.val u p :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, h, rfl⟩)).symm

variable {n : ℕ+} {M : Decorated n} {k : ℕ} {D : Disk k} {g : TutteSide M ≃ RingDart D pointDisk}

/-- The point of the ring for a point of a flag. -/
def lift (h : IsCap M D g) (a : (Fin (k+0) × Bool) × (I × I)) : FlagSphere M.1.val :=
  flagInclusion M.1.val (tf h a.1.1 a.1.2) (pt a.2.1 a.2.2)

theorem lift_continuous (h : IsCap M D g) : Continuous (lift h) :=
  continuous_prod_of_discrete_left.2 fun a => (inclusion_continuous M.1.val (tf h a.1 a.2)).comp pt_continuous

theorem pt_zero (x : I) : pt 0 x = triangleCorner 2 := by
  apply Subtype.ext
  simp [pt, triangleCorner]

section
variable (h : IsCap M D g) {i₀ : Fin (k+0)} (hi : i₀.val = 0) (hb : (tf h i₀ true).2 = false)
include hi hb

theorem joint_seam (i : Fin (k+0)) (p : Triangle) (hp : barycentric p 0 = 0) (b c : Bool) :
    flagInclusion M.1.val (tf h i b) p = flagInclusion M.1.val (tf h i c) p := by
  have h1 := tf_seam_side h hi i
  rw [ite_eq_left hb] at h1
  have h2 := incl_side M (tf h i true) 0 p hp
  rw [h1] at h2
  cases b <;> cases c <;> first | rfl | exact h2 | exact h2.symm

omit hi hb in
theorem joint_next (i : Fin (k+0)) (p : Triangle) (hp : barycentric p 1 = 0) :
    flagInclusion M.1.val (tf h (cyclicNext i) false) p = flagInclusion M.1.val (tf h i true) p := by
  rw [← tf_across]; exact incl_side M _ 1 p hp

theorem red_corner (i : Fin (k+0)) (b : Bool) : flagInclusion M.1.val (tf h i b) (triangleCorner 2) =
    flagInclusion M.1.val (tf h i₀ true) (triangleCorner 2) := by
  have h0 : barycentric (triangleCorner 2) 0 = 0 := by simp [barycentric, triangleCorner]
  have h1 : barycentric (triangleCorner 2) 1 = 0 := by simp [barycentric, triangleCorner]
  refine (joint_seam h hi hb i _ h0 b true).trans ?_
  refine cyclic_ind (Q := fun i => flagInclusion M.1.val (tf h i true) (triangleCorner 2) = _) hi rfl
    (fun i h2 => ?_) i
  exact ((joint_seam h hi hb _ _ h0 true false).trans (joint_next h i _ h1)).trans h2

theorem lift_fibre (hk : 0 < k) (a a') (e : mm k a = mm k a') : lift h a = lift h a' := by
  obtain ⟨⟨i, b⟩, s, x⟩ := a
  obtain ⟨⟨j, c⟩, s', y⟩ := a'
  have hs : s = s' := by
    have := congrArg norm e
    rw [mm_norm, mm_norm] at this
    exact Subtype.ext this
  subst hs
  change flagInclusion M.1.val (tf h i b) (pt s x) = flagInclusion M.1.val (tf h j c) (pt s y)
  by_cases h0 : s = 0
  · subst h0
    rw [pt_zero, pt_zero]
    exact (red_corner h hi hb i b).trans (red_corner h hi hb j c).symm
  have hs0 : ((s:ℝ):ℂ) ≠ 0 := fun h => h0 (Subtype.ext (Complex.ofReal_eq_zero.1 h))
  obtain ⟨n, hn⟩ := turnAt_eq hk (mul_left_cancel₀ hs0 e)
  have h1 : barycentric (pt s 1) 0 = 0 := by
    change 1 - 2 * (s:ℝ) * 1 / 3 - (1 - 2 * s / 3) = 0; ring
  have h2 : barycentric (pt s 0) 1 = 0 := by
    change 2 * (s:ℝ) * 0 / 3 = 0; ring
  clear e
  change 2 * (i.val:ℝ) + hour b x = 2 * (j.val:ℝ) + hour c y + 2 * k * n at hn
  rcases hour_cases hn with ⟨rfl, h3⟩ | ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
  · obtain ⟨rfl, h4 | rfl⟩ := hour_eq h3
    · subst h4; rfl
    · exact joint_seam h hi hb i _ h1 _ _
  · obtain ⟨rfl, rfl⟩ := hour_zero h3
    obtain ⟨rfl, rfl⟩ := hour_two h4
    exact joint_next h j _ h2
  · obtain ⟨rfl, rfl⟩ := hour_zero h3
    obtain ⟨rfl, rfl⟩ := hour_two h4
    exact (joint_next h i _ h2).symm

theorem lift_circle (a) (ha : a.2.1 = 1) : lift h a ∈ interfaceTrace M.1.val M.2 (comp M (tf h i₀ true)) := by
  obtain ⟨⟨i, b⟩, s, x⟩ := a
  subst ha
  refine ⟨tf h i b, (tf_comp h hi _).2 ⟨i, b, rfl⟩, x, ?_⟩
  have h1 : (tf h i b).1.1 ∈ M.2 := (tf_occ h hi i b).2 hb
  refine congrArg (flagInclusion M.1.val (tf h i b)) ?_
  unfold segmentPoint
  rw [ite_eq_left h1]
  apply Subtype.ext
  change (2 * (1:ℝ) * x / 3, 1 - 2 * (1:ℝ) / 3) = (2 * (x:ℝ) / 3, (1:ℝ)/3)
  norm_num

theorem lift_ball (a) (ha : (a.2.1 : ℝ) < 1) : lift h a ∉ interfaceTrace M.1.val M.2 (comp M (tf h i₀ true)) := by
  obtain ⟨⟨i, b⟩, s, x⟩ := a
  rintro ⟨u, hu, r, e⟩
  have h1 := glue_lift M (Q := fun q => comp M q.1 = comp M (tf h i₀ true) ∧ P191.OnSegment M q.1 q.2)
    (fun u p i hp hq => P191.segment_step M _ u p i hp hq) (Quotient.exact e)
  have h2 := (h1.mpr ⟨hu, P191.onSegment_point M u r⟩).2
  have h3 : Occ M (tf h i b) := (tf_occ h hi i b).2 hb
  simp only [P191.OnSegment, ite_eq_left h3, pt] at h2
  change (s:ℝ) < 1 at ha
  linarith

omit hi hb in
/-- An inner point of a flag has one name. -/
theorem inner_name {u v : Flag n} {p q : Triangle} (hp : ∀ i, 0 < barycentric p i)
    (e : flagInclusion M.1.val v q = flagInclusion M.1.val u p) : v = u ∧ q = p := by
  have h1 := glue_lift M (Q := fun x => x = (u, p)) (fun v q i hq hv => by
    cases hv; exact absurd hq (hp i).ne') (Quotient.exact e)
  exact Prod.ext_iff.1 (h1.mpr rfl)

/-- **The disc.** -/
theorem exists_disc (hk : 0 < k) : ∃ ρ : ℂ → FlagSphere M.1.val, ContinuousOn ρ (closedBall 0 1) ∧
    (∀ a, ρ (mm k a) = lift h a) ∧ ρ 0 = flagInclusion M.1.val (tf h i₀ true) (triangleCorner 2) ∧
    (∀ z, ‖z‖ = 1 → ρ z ∈ interfaceTrace M.1.val M.2 (comp M (tf h i₀ true))) ∧
    (∀ z, ‖z‖ < 1 → ρ z ∉ interfaceTrace M.1.val M.2 (comp M (tf h i₀ true))) ∧
    (∀ z, ‖z‖ ≤ 1 → z ≠ 1/2 → ρ z ≠ ρ (1/2)) ∧
    ∃ r > 0, ∀ z : ℂ, ‖z - 1/2‖ < r → ∃ p, (∀ i, 0 < barycentric p i) ∧
      triangleCoordinate p = posn (k / Real.pi) z ∧ ρ z = flagInclusion M.1.val (tf h i₀ true) p := by
  have : Nonempty (FlagSphere M.1.val) := ⟨flagInclusion M.1.val (tf h i₀ true) (triangleCorner 2)⟩
  obtain ⟨ρ, h1, h2⟩ := descend (mm_continuous k) (lift_continuous h) (lift_fibre h hi hb hk)
  have hr : closedBall (0:ℂ) 1 ⊆ range (mm k) := fun z hz => mm_surj hk (mem_closedBall_zero_iff.1 hz)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp := Real.pi_pos
  -- near the point 1/2
  have key : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → |k / Real.pi * z.arg| < 1/2 → ∃ p, (∀ i, 0 < barycentric p i) ∧
      triangleCoordinate p = posn (k / Real.pi) z ∧ ρ z = flagInclusion M.1.val (tf h i₀ true) p := by
    intro z hz hz1 ha
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    let s : I := ⟨‖z‖, norm_nonneg z, hz1.le⟩
    let x : I := ⟨1/2 + k / Real.pi * z.arg, by linarith, by linarith⟩
    refine ⟨pt s x, pt_bary s x (norm_pos_iff.2 hz) hz1.le ?_ ?_, pt_coordinate s x, ?_⟩
    · change 0 < 1/2 + k / Real.pi * z.arg; linarith
    · change 1/2 + k / Real.pi * z.arg < 1; linarith
    have e : mm k ((i₀, true), (s, x)) = z := by
      change ((‖z‖:ℝ):ℂ) * turnAt k (2 * ((i₀.val:ℕ):ℝ) + (2 - (1/2 + k / Real.pi * z.arg))) = z
      have e1 : turnAt k (2 * ((i₀.val:ℕ):ℝ) + (2 - (1/2 + k / Real.pi * z.arg))) = Complex.exp (z.arg * Complex.I) := by
        rw [hi, turnAt]
        congr 3
        push_cast; field_simp; ring
      rw [e1, Complex.norm_mul_exp_arg_mul_I]
    have h3 := h2 ((i₀, true), (s, x))
    rw [e] at h3; exact h3
  have hh : ‖(1/2 : ℂ)‖ < 1 := by rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have hz0 : (1/2 : ℂ) ≠ 0 := by norm_num
  have ha0 : Complex.arg (1/2 : ℂ) = 0 := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl]; exact Complex.arg_ofReal_of_nonneg (by norm_num)
  refine ⟨ρ, h1.mono hr, h2, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hzn e => ?_, ?_⟩
  · have h3 := h2 ((i₀, true), (0, 0))
    have e : mm k ((i₀, true), ((0:I), (0:I))) = 0 := by simp [mm]
    rw [e] at h3; rw [h3]
    change flagInclusion M.1.val _ (pt 0 0) = _; rw [pt_zero]
  · obtain ⟨a, rfl⟩ := mm_surj hk hz.le
    rw [h2]; rw [mm_norm] at hz
    exact lift_circle h hi hb a (Subtype.ext hz)
  · obtain ⟨a, rfl⟩ := mm_surj hk hz.le
    rw [h2]; rw [mm_norm] at hz
    exact lift_ball h hi hb a hz
  · obtain ⟨p, h3, h4, h5⟩ := key (1/2) hz0 hh (by rw [ha0]; norm_num)
    obtain ⟨⟨⟨i, b⟩, s, x⟩, rfl⟩ := mm_surj hk hz
    rw [h2, h5] at e
    obtain ⟨e1, e2⟩ := inner_name h3 e
    obtain ⟨rfl, rfl⟩ := tf_inj h e1
    have e3 : triangleCoordinate (pt s x) = posn (k / Real.pi) (1/2) := by
      change pt s x = p at e2; rw [e2]; exact h4
    have e4 : pt s x = pt ⟨1/2, by constructor <;> norm_num⟩ ⟨1/2, by constructor <;> norm_num⟩ := by
      have e5 : triangleCoordinate (pt ⟨1/2, by constructor <;> norm_num⟩ ⟨1/2, by constructor <;> norm_num⟩) =
          posn (k / Real.pi) (1/2) := by
        rw [pt_coordinate, posn, ha0, mul_zero, add_zero]
        congr 3
        rw [norm_div, norm_one, Complex.norm_ofNat]
      have e6 := e3.trans e5.symm
      have hs3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
      simp only [triangleCoordinate] at e6
      have i6 := congrArg Complex.im e6
      have r6 := congrArg Complex.re e6
      simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im] at i6 r6
      ring_nf at i6 r6
      apply Subtype.ext
      have i7 : (pt s x).val.2 = (pt ⟨1/2, by constructor <;> norm_num⟩ ⟨1/2, by constructor <;> norm_num⟩).val.2 := by
        have h3 : Real.sqrt 3 ≠ 0 := by positivity
        have := mul_right_cancel₀ h3 (show (pt s x).val.2 * Real.sqrt 3 =
          (pt ⟨1/2, by constructor <;> norm_num⟩ ⟨1/2, by constructor <;> norm_num⟩).val.2 * Real.sqrt 3 by linarith)
        exact this
      refine Prod.ext ?_ i7
      linarith
    have e7 := congrArg (fun p : Triangle => p.val.2) e4
    have e8 := congrArg (fun p : Triangle => p.val.1) e4
    simp only [pt] at e7 e8
    have hs : (s:ℝ) = 1/2 := by linarith
    have hx : (x:ℝ) = 1/2 := by rw [hs] at e8; linarith
    apply hzn
    change ((s:ℝ):ℂ) * turnAt k (2 * ((i.val:ℕ):ℝ) + (2 - (x:ℝ))) = 1/2
    rw [hs, hx, hi, turnAt]
    norm_num
  · have hc : ContinuousAt (fun z : ℂ => |k / Real.pi * z.arg|) (1/2) :=
      ((continuousAt_const.mul (Complex.continuousAt_arg (Or.inl (by norm_num)))).abs)
    have h3 : ∀ᶠ z : ℂ in 𝓝 (1/2), z ≠ 0 ∧ ‖z‖ < 1 ∧ |k / Real.pi * z.arg| < 1/2 := by
      have g1 : ∀ᶠ z : ℂ in 𝓝 (1/2), z ≠ 0 := isOpen_ne.mem_nhds hz0
      have g2 : ∀ᶠ z : ℂ in 𝓝 (1/2), ‖z‖ < 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const hh
      have g3 : ∀ᶠ z : ℂ in 𝓝 (1/2), |k / Real.pi * z.arg| < 1/2 :=
        hc.eventually_lt continuousAt_const (by rw [ha0]; norm_num)
      exact g1.and (g2.and g3)
    obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨r, hr, fun z hz => ?_⟩
    obtain ⟨h5, h6, h7⟩ := h4 (by rwa [dist_eq_norm])
    exact key z h5 h6 h7

end
#print axioms exists_disc
end CriticalFK.P481
