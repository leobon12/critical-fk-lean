import CriticalFK.P461Planar
import CriticalFK.P461Wind

/-! P461, part 15: the reflection which makes the two sides of the trunk equal; the first hit of an arc with the hanging disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar)
open scoped ComplexConjugate
namespace CriticalFK.P461

/-- Reflection for `τ = -1`, and the contact `x0` is moved to `0`. -/
def fw (τ x0 : ℝ) (w : ℂ) : ℂ := ⟨τ * w.re - τ * x0, w.im⟩
def bk (τ x0 : ℝ) (z : ℂ) : ℂ := ⟨τ * z.re + x0, z.im⟩
def cj (τ : ℝ) (ζ : ℂ) : ℂ := ⟨ζ.re, τ * ζ.im⟩

section
variable {τ x0 : ℝ} (hτ : τ = 1 ∨ τ = -1)

theorem sq_sgn (hτ : τ = 1 ∨ τ = -1) : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num

theorem bk_fw (hτ : τ = 1 ∨ τ = -1) (w : ℂ) : bk τ x0 (fw τ x0 w) = w := by
  rcases hτ with rfl | rfl <;> exact Complex.ext (by simp [bk, fw]) rfl
theorem fw_bk (hτ : τ = 1 ∨ τ = -1) (z : ℂ) : fw τ x0 (bk τ x0 z) = z := by
  rcases hτ with rfl | rfl <;> exact Complex.ext (by simp [bk, fw]) rfl

theorem fw_eq (hτ : τ = 1 ∨ τ = -1) (w : ℂ) : fw τ x0 w = if τ = 1 then w - x0 else -conj w + x0 := by
  rcases hτ with rfl | rfl
  · rw [if_pos rfl]; exact Complex.ext (by simp [fw]) (by simp [fw])
  · rw [if_neg (by norm_num)]; exact Complex.ext (by simp [fw]) (by simp [fw])

theorem continuous_fw : Continuous (fw τ x0) := by
  have : fw τ x0 = fun w : ℂ => ((τ * w.re - τ * x0 : ℝ) : ℂ) + w.im * I := by
    funext w; exact Complex.ext (by simp [fw]) (by simp [fw])
  rw [this]; fun_prop
theorem continuous_bk : Continuous (bk τ x0) := by
  have : bk τ x0 = fun w : ℂ => ((τ * w.re + x0 : ℝ) : ℂ) + w.im * I := by
    funext w; exact Complex.ext (by simp [bk]) (by simp [bk])
  rw [this]; fun_prop
theorem continuous_cj : Continuous (cj τ) := by
  have : cj τ = fun w : ℂ => (w.re : ℂ) + (τ * w.im : ℝ) * I := by
    funext w; exact Complex.ext (by simp [cj]) (by simp [cj])
  rw [this]; fun_prop

theorem norm_cj (hτ : τ = 1 ∨ τ = -1) (ζ : ℂ) : ‖cj τ ζ‖ = ‖ζ‖ := by
  rw [Complex.norm_def, Complex.norm_def]; congr 1
  rcases hτ with rfl | rfl <;> simp [normSq_apply, cj]
theorem cj_cj (hτ : τ = 1 ∨ τ = -1) (ζ : ℂ) : cj τ (cj τ ζ) = ζ := by
  rcases hτ with rfl | rfl <;> exact Complex.ext rfl (by simp [cj])
theorem dist_fw (hτ : τ = 1 ∨ τ = -1) (w v : ℂ) : dist (fw τ x0 w) (fw τ x0 v) = dist w v := by
  rw [dist_eq_norm, dist_eq_norm, Complex.norm_def, Complex.norm_def]; congr 1
  rcases hτ with rfl | rfl <;> simp only [normSq_apply, fw, sub_re, sub_im] <;> ring
theorem dist_bk (hτ : τ = 1 ∨ τ = -1) (z : ℂ) : dist (bk τ x0 z) x0 = ‖z‖ := by
  have h1 : fw τ x0 (x0 : ℂ) = 0 := Complex.ext (by simp [fw]) (by simp [fw])
  rw [← dist_fw hτ (x0 := x0), fw_bk hτ, h1, dist_zero_right]

theorem fw_real (x : ℝ) : fw τ x0 (x : ℂ) = ((τ * x - τ * x0 : ℝ) : ℂ) := Complex.ext (by simp [fw]) (by simp [fw])
theorem bk_real (y : ℝ) : bk τ x0 (y : ℂ) = ((τ * y + x0 : ℝ) : ℂ) := Complex.ext (by simp [bk]) (by simp [bk])

/-- The disk in the reflected chart. -/
def hung (τ x0 : ℝ) (ψ : ℂ → ℂ) (a ζ : ℂ) : ℂ := fw τ x0 (ψ (a * cj τ ζ))

theorem param_mem (hτ : τ = 1 ∨ τ = -1) {a ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ζ ∈ closedBall (0 : ℂ) 1) : a * cj τ ζ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hζ ⊢
  rwa [norm_mul, ha, one_mul, norm_cj hτ]

theorem exists_param (hτ : τ = 1 ∨ τ = -1) {a ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    ∃ ξ ∈ closedBall (0 : ℂ) 1, a * cj τ ξ = ζ := by
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  refine ⟨cj τ (ζ / a), ?_, by rw [cj_cj hτ, mul_div_cancel₀ _ ha0]⟩
  rw [mem_closedBall_zero_iff] at hζ ⊢
  rwa [norm_cj hτ, norm_div, ha, div_one]

theorem hang_hung (hτ : τ = 1 ∨ τ = -1) {ψ : ℂ → ℂ} {a : ℂ} (ha : ‖a‖ = 1) (hc : ContinuousOn ψ (closedBall 0 1))
    (hi : InjOn ψ (closedBall 0 1)) (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hm : MapsTo ψ (ball 0 1) H) (h1 : ψ a = x0) :
    Hang (hung τ x0 ψ a) := by
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  have hb : ∀ ζ ∈ ball (0 : ℂ) 1, a * ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ ⊢; rwa [norm_mul, ha, one_mul]
  refine ⟨?_, ?_, ?_, fun ζ hζ => ?_, ?_⟩
  · exact continuous_fw.comp_continuousOn (hc.comp (continuous_const.mul continuous_cj).continuousOn fun ζ hζ => param_mem hτ ha hζ)
  · intro ζ hζ ξ hξ he
    have h2 : ψ (a * cj τ ζ) = ψ (a * cj τ ξ) := by rw [← bk_fw hτ (x0 := x0) (ψ (a * cj τ ζ)), ← bk_fw hτ (x0 := x0) (ψ (a * cj τ ξ))]; exact congrArg _ he
    have h3 := mul_left_cancel₀ ha0 (hi (param_mem hτ ha hζ) (param_mem hτ ha hξ) h2)
    rw [← cj_cj hτ ζ, h3, cj_cj hτ]
  · have hd' : DifferentiableOn ℂ (fun ζ => ψ (a * ζ)) (ball 0 1) := hd.comp (by fun_prop) hb
    intro ζ hζ
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hτ with rfl | rfl
    · have e : hung 1 x0 ψ a = fun ζ => ψ (a * ζ) - x0 := by
        funext ζ; rw [hung, fw_eq (Or.inl rfl), if_pos rfl]; congr 3
        exact Complex.ext rfl (by simp [cj])
      rw [e]
      exact (hd'.differentiableAt (isOpen_ball.mem_nhds hζ)).sub_const _
    · have e : hung (-1) x0 ψ a = fun ζ => -(conj ∘ (fun ζ => ψ (a * ζ)) ∘ conj) ζ + x0 := by
        funext ζ; rw [hung, fw_eq (Or.inr rfl), if_neg (by norm_num)]
        have : cj (-1) ζ = conj ζ := Complex.ext (by simp [cj]) (by simp [cj])
        rw [this]; rfl
      rw [e]
      have h2 : conj ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff] at hζ ⊢; rwa [Complex.norm_conj]
      have h3 := (hd'.differentiableAt (isOpen_ball.mem_nhds h2)).conj_conj
      rw [Complex.conj_conj] at h3
      exact h3.neg.add_const _
  · have h2 : a * cj τ ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rwa [norm_mul, ha, one_mul, norm_cj hτ]
    exact hm h2
  · have : cj τ 1 = 1 := Complex.ext (by simp [cj]) (by simp [cj])
    rw [hung, this, mul_one, h1, fw_real, sub_self, ofReal_zero]

/-- A point of the circle on the upper side is near the end of the run in the direction `-τ`. -/
theorem circle_end (hτ : τ = 1 ∨ τ = -1) (a : ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    a * cj τ ζ = S04.circleFrom a (-τ * (1 - arg ζ / (2 * Real.pi))) := by
  have h1 := Complex.norm_mul_exp_arg_mul_I ζ
  rw [hζ, ofReal_one, one_mul] at h1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [circleFrom_eq]
  congr 1
  rcases hτ with rfl | rfl
  · have h2 : cj 1 ζ = ζ := Complex.ext rfl (by simp [cj])
    have h3 : 2 * Real.pi * (-1 * (1 - arg ζ / (2 * Real.pi))) = arg ζ - 2 * Real.pi := by field_simp; ring
    rw [h2, h3]
    conv_lhs => rw [← h1]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  · have h2 : cj (-1) ζ = conj ζ := Complex.ext (by simp [cj]) (by simp [cj])
    have h3 : 2 * Real.pi * (-(-1) * (1 - arg ζ / (2 * Real.pi))) = 2 * Real.pi - arg ζ := by field_simp
    rw [h2, h3]
    conv_lhs => rw [← h1, ← Complex.exp_conj]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by simp; ring⟩
end

/-- **The first hit.** The arc from the point `r > 0` counterclockwise meets the hanging disk; the first hit is the image of a point of the circle. -/
theorem Hang.first_hit {Φ : ℂ → ℂ} (P : Hang Φ) {r : ℝ} (hr : 0 < r) (hr0 : r ≤ ‖Φ 0‖) (hrn : (r : ℂ) ∉ Φ '' closedBall 0 1) :
    ∃ t ∈ Ioc (0 : ℝ) Real.pi, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Φ ζ = r * exp (t * I) ∧ ∀ θ ∈ Ico (0 : ℝ) t, (r : ℂ) * exp (θ * I) ∉ Φ '' closedBall 0 1 := by
  set K := Φ '' closedBall (0 : ℂ) 1 with hK
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn P.cont).isClosed
  set k : ℝ → ℂ := fun θ => (r : ℂ) * exp (θ * I) with hk
  have hkc : Continuous k := by fun_prop
  set Θ : Set ℝ := Icc 0 Real.pi ∩ k ⁻¹' K with hΘ
  have hΘc : IsClosed Θ := isClosed_Icc.inter (hKc.preimage hkc)
  have hΘb : BddBelow Θ := ⟨0, fun θ hθ => hθ.1.1⟩
  have hΘn : Θ.Nonempty := by
    have h1 : IsPreconnected (closedBall (0 : ℂ) 1) := (convex_closedBall _ _).isPreconnected
    obtain ⟨ζ, hζ, he⟩ := h1.intermediate_value (f := fun ζ => ‖Φ ζ‖) (a := 1) (b := 0) (by simp) (by simp) P.cont.norm
      (show r ∈ Icc _ _ from ⟨by rw [P.one, norm_zero]; exact hr.le, hr0⟩)
    have he : ‖Φ ζ‖ = r := he
    refine ⟨arg (Φ ζ), ⟨Complex.arg_nonneg_iff.2 (P.mapsHbar hζ), Complex.arg_le_pi _⟩, ?_⟩
    show (r : ℂ) * exp (arg (Φ ζ) * I) ∈ K
    rw [← he, Complex.norm_mul_exp_arg_mul_I]
    exact mem_image_of_mem Φ hζ
  have ht := hΘc.csInf_mem hΘn hΘb
  set t := sInf Θ with htdef
  have hfirst : ∀ θ ∈ Ico (0 : ℝ) t, k θ ∉ K := fun θ hθ hKθ =>
    not_le.2 hθ.2 (csInf_le hΘb ⟨⟨hθ.1, hθ.2.le.trans ht.1.2⟩, hKθ⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 fun h0 => hrn (by
    have := ht.2; rw [← h0] at this; simpa [hk] using this)
  obtain ⟨ζ, hζ, he⟩ := ht.2
  refine ⟨t, ⟨ht0, ht.1.2⟩, ζ, ?_, he, hfirst⟩
  by_contra hne
  have hζb : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hζ) hne)
  have hopen : IsOpen (Φ '' ball 0 1) :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball P.diff (P.inj.mono ball_subset_closedBall) isOpen_ball subset_rfl
  have h2 : k ⁻¹' (Φ '' ball 0 1) ∈ 𝓝 t := (hopen.preimage hkc).mem_nhds (show k t ∈ _ from he ▸ mem_image_of_mem Φ hζb)
  obtain ⟨a, b, hab, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset).1 h2
  obtain ⟨θ, hθ⟩ := exists_between (max_lt hab.1 ht0)
  exact hfirst θ ⟨((le_max_right _ _).trans_lt hθ.1).le, hθ.2⟩
    (image_mono ball_subset_closedBall (hsub ⟨(le_max_left _ _).trans_lt hθ.1, hθ.2.trans hab.2⟩))

end CriticalFK.P461
