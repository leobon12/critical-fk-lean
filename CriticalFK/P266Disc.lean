import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Complex.Basic

/-! P266: a compact convex cell of the plane whose boundary is a parametrized loop is the closed disc,
with the given parametrization of the boundary. -/
noncomputable section
open Set Topology Metric
namespace CriticalFK.P266

abbrev Dsk := closedBall (0 : ℂ) 1

/-- The point of the unit circle with parameter `x` in `ℝ/ℤ`. -/
def ex (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem ex_norm (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ex_continuous : Continuous ex := by unfold ex; fun_prop

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ex_one : ex 1 = 1 := by
  have := Complex.exp_two_pi_mul_I
  unfold ex; push_cast; rw [mul_one]; exact this

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_half : ex (1 / 2) = -1 := by
  have := Complex.exp_pi_mul_I
  unfold ex; rw [← this]; congr 2; push_cast; ring

theorem ex_ne_zero (x : ℝ) : ex x ≠ 0 := Complex.exp_ne_zero _

theorem ex_int (n : ℤ) : ex n = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem ex_eq_iff {x y : ℝ} : ex x = ex y ↔ ∃ n : ℤ, x = y + n := by
  constructor
  · intro h
    unfold ex at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨n, ?_⟩
    have h1 : ((2 * Real.pi * x : ℝ) : ℂ) = ((2 * Real.pi * (y + n) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; push_cast; ring
    have h2 := Complex.ofReal_injective h1
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2
  · rintro ⟨n, rfl⟩
    rw [ex_add, ex_int, mul_one]

theorem ex_injOn : InjOn ex (Ico 0 1) := by
  intro x hx y hy h
  obtain ⟨n, hn⟩ := ex_eq_iff.mp h
  have h1 : (n : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < n := by linarith [hx.1, hy.2]
  have h3 : n < 1 := by exact_mod_cast h1
  have h4 : -1 < n := by exact_mod_cast h2
  have : n = 0 := by omega
  rw [this] at hn; simpa using hn

theorem exists_ex {z : ℂ} (hz : ‖z‖ = 1) : ∃ x ∈ Ico (0 : ℝ) 1, ex x = z := by
  have h : ex (Complex.arg z / (2 * Real.pi)) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    unfold ex
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    exact this
  refine ⟨Int.fract (Complex.arg z / (2 * Real.pi)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  refine Eq.trans ?_ h
  exact ex_eq_iff.mpr ⟨-⌊Complex.arg z / (2 * Real.pi)⌋, by rw [Int.fract]; push_cast; ring⟩

def bd (x : ℝ) : Dsk := ⟨ex x, by rw [mem_closedBall_zero_iff, ex_norm]⟩

theorem bd_continuous : Continuous bd := ex_continuous.subtype_mk _

theorem bd_eq_iff {x y : ℝ} : bd x = bd y ↔ ∃ n : ℤ, x = y + n := by
  rw [← ex_eq_iff, Subtype.ext_iff]; rfl

theorem bd_add_one (x : ℝ) : bd (x + 1) = bd x := bd_eq_iff.mpr ⟨1, by simp⟩

/-- `β` on `[0,m]` runs once around the frontier of `K`. -/
structure IsBdry (K : Set ℂ) (m : ℝ) (β : ℝ → ℂ) : Prop where
  cont : ContinuousOn β (Icc 0 m)
  close : β 0 = β m
  inj : InjOn β (Ico 0 m)
  img : β '' Ico 0 m = frontier K

theorem exists_radial {γ : ℝ → ℂ} (hγ : IsBdry (closedBall 0 1) (2 * Real.pi) γ) :
    ∃ R : Dsk ≃ₜ Dsk, ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), (R (bd (x / (2 * Real.pi))) : ℂ) = γ x := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hp⟩
  let g : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIco (2 * Real.pi) 0 γ
  have hg : Continuous g := AddCircle.liftIco_zero_continuous hγ.close hγ.cont
  have hg1 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), g (x : AddCircle (2 * Real.pi)) = γ x := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1, h⟩
    · rw [h, AddCircle.coe_period, ← hγ.close, ← AddCircle.coe_zero]
      exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hp⟩
  have rep : ∀ a : AddCircle (2 * Real.pi), ∃ x ∈ Ico (0 : ℝ) (2 * Real.pi), (x : AddCircle (2 * Real.pi)) = a := by
    intro a
    have h := (AddCircle.equivIco (2 * Real.pi) 0 a).property
    exact ⟨_, ⟨h.1, h.2.trans_eq (zero_add _)⟩, (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply a⟩
  have fr : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall 0 one_ne_zero
  have gn : ∀ a, ‖g a‖ = 1 := by
    intro a
    obtain ⟨x, hx, rfl⟩ := rep a
    rw [hg1 x ⟨hx.1, hx.2.le⟩]
    have : γ x ∈ frontier (closedBall (0 : ℂ) 1) := hγ.img ▸ mem_image_of_mem γ hx
    rwa [fr, mem_sphere_zero_iff_norm] at this
  have gi : Function.Injective g := by
    intro a b h
    obtain ⟨x, hx, rfl⟩ := rep a
    obtain ⟨y, hy, rfl⟩ := rep b
    rw [hg1 x ⟨hx.1, hx.2.le⟩, hg1 y ⟨hy.1, hy.2.le⟩] at h
    rw [hγ.inj hx hy h]
  have gs : ∀ w : ℂ, ‖w‖ = 1 → ∃ x : ℝ, g (x : AddCircle (2 * Real.pi)) = w := by
    intro w hw
    have : w ∈ frontier (closedBall (0 : ℂ) 1) := by rwa [fr, mem_sphere_zero_iff_norm]
    rw [← hγ.img] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, hg1 x ⟨hx.1, hx.2.le⟩⟩
  let r : ℂ → ℂ := fun z => (‖z‖ : ℂ) * g ((Complex.arg z : Real.Angle) : AddCircle (2 * Real.pi))
  have rn : ∀ z, ‖r z‖ = ‖z‖ := by
    intro z
    have h1 := gn ((Complex.arg z : Real.Angle) : AddCircle (2 * Real.pi))
    exact (norm_mul _ _).trans (by erw [h1, mul_one, Complex.norm_real, norm_norm])
  have rc : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have h0 : r 0 = 0 := by simp [r]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (fun z => (rn z).le) ?_
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    · refine ContinuousAt.mul (Complex.continuous_ofReal.comp continuous_norm).continuousAt ?_
      exact hg.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz)
  have rexp : ∀ (s : ℝ) (x : ℝ), 0 < s → r (s * Complex.exp (x * Complex.I)) = s * g (x : AddCircle (2 * Real.pi)) := by
    intro s x hs
    have h1 : ‖(s : ℂ) * Complex.exp (x * Complex.I)‖ = s := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have h2 : ((Complex.arg ((s : ℂ) * Complex.exp (x * Complex.I)) : ℝ) : Real.Angle) = (x : Real.Angle) := by
      rw [Complex.arg_real_mul _ hs, Complex.exp_mul_I]
      have h3 := Complex.arg_cos_add_sin_mul_I_coe_angle (x : Real.Angle)
      rwa [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin] at h3
    change (‖_‖ : ℂ) * g _ = _
    rw [h1, h2]; rfl
  have polar : ∀ z : ℂ, z = ‖z‖ * Complex.exp (Complex.arg z * Complex.I) := fun z =>
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have ri : Function.Injective r := by
    intro z w h
    have hn : ‖z‖ = ‖w‖ := by rw [← rn, h, rn]
    by_cases hz : z = 0
    · subst hz; rw [norm_zero] at hn; exact (norm_eq_zero.mp hn.symm).symm
    · have hz' : (‖w‖ : ℂ) ≠ 0 := by rw [← hn]; exact_mod_cast norm_ne_zero_iff.mpr hz
      have h' : g ((Complex.arg z : Real.Angle)) = g ((Complex.arg w : Real.Angle)) := by
        change (‖z‖ : ℂ) * _ = (‖w‖ : ℂ) * _ at h
        rw [hn] at h
        exact mul_left_cancel₀ hz' h
      have ha := gi h'
      apply Complex.ext_norm_arg hn
      exact Complex.arg_coe_angle_eq_iff.mp ha
  have rs : Function.Surjective r := by
    intro w
    by_cases hw : w = 0
    · exact ⟨0, by simp [r, hw]⟩
    · have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
      obtain ⟨x, hx⟩ := gs (w / ‖w‖) (by rw [norm_div, Complex.norm_real, norm_norm, div_self hw'.ne'])
      refine ⟨‖w‖ * Complex.exp (x * Complex.I), ?_⟩
      rw [rexp _ _ hw', hx, mul_div_cancel₀]
      exact_mod_cast hw'.ne'
  let R0 : Dsk → Dsk := fun z => ⟨r z, by
    rw [mem_closedBall_zero_iff, rn]; exact mem_closedBall_zero_iff.mp z.2⟩
  have R0b : Function.Bijective R0 := by
    constructor
    · intro z w h; exact Subtype.ext (ri (congrArg Subtype.val h))
    · intro w
      obtain ⟨z, hz⟩ := rs w
      exact ⟨⟨z, by rw [mem_closedBall_zero_iff, ← rn, hz]; exact mem_closedBall_zero_iff.mp w.2⟩, Subtype.ext hz⟩
  have R0c : Continuous (Equiv.ofBijective R0 R0b) := (rc.comp continuous_subtype_val).subtype_mk _
  refine ⟨R0c.homeoOfEquivCompactToT2, fun x hx => ?_⟩
  change r (ex (x / (2 * Real.pi))) = γ x
  rw [← hg1 x hx]
  have := rexp 1 x one_pos
  simp only [Complex.ofReal_one, one_mul] at this
  rw [← this, ex, mul_div_cancel₀ _ hp.ne']

/-- A convex cell with a parametrized boundary. -/
theorem exists_cell {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {m : ℝ} (hm : 0 < m) {β : ℝ → ℂ} (hβ : IsBdry K m β) :
    ∃ H : Dsk ≃ₜ K, ∀ x ∈ Icc 0 m, (H (bd (x / m)) : ℂ) = β x := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨h, -, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hK.isBounded
  rw [hK.isClosed.closure_eq] at h2
  have hs : 0 < m / (2 * Real.pi) := by positivity
  have maps : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), m / (2 * Real.pi) * x ∈ Icc 0 m := by
    intro x hx
    refine ⟨mul_nonneg hs.le hx.1, ?_⟩
    calc _ ≤ m / (2 * Real.pi) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hx.2 hs.le
      _ = m := div_mul_cancel₀ _ hp.ne'
  have maps' : ∀ x ∈ Ico (0 : ℝ) (2 * Real.pi), m / (2 * Real.pi) * x ∈ Ico 0 m := by
    intro x hx
    refine ⟨mul_nonneg hs.le hx.1, ?_⟩
    calc _ < m / (2 * Real.pi) * (2 * Real.pi) := mul_lt_mul_of_pos_left hx.2 hs
      _ = m := div_mul_cancel₀ _ hp.ne'
  have hγ : IsBdry (closedBall 0 1) (2 * Real.pi) (fun x => h (β (m / (2 * Real.pi) * x))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h.continuous.comp_continuousOn (hβ.cont.comp (by fun_prop) maps)
    · simp only [mul_zero]; rw [hβ.close, div_mul_cancel₀ _ hp.ne']
    · intro x hx y hy hxy
      exact mul_left_cancel₀ hs.ne' (hβ.inj (maps' x hx) (maps' y hy) (h.injective hxy))
    · rw [frontier_closedBall 0 one_ne_zero, ← h3, ← hβ.img]
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, maps' x hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y / (m / (2 * Real.pi)), ⟨div_nonneg hy.1 hs.le, ?_⟩, ?_⟩
        · rw [div_lt_iff₀ hs, mul_div_cancel₀ _ hp.ne']; exact hy.2
        · simp only; rw [mul_div_cancel₀ _ hs.ne']
  obtain ⟨R, hR⟩ := exists_radial hγ
  let e : Dsk ≃ₜ K := (h.image K |>.trans (Homeomorph.setCongr h2)).symm
  have he : ∀ z : Dsk, h (e z : ℂ) = z := by
    intro z
    have := (h.image K |>.trans (Homeomorph.setCongr h2)).apply_symm_apply z
    exact congrArg Subtype.val this
  refine ⟨R.trans e, fun x hx => ?_⟩
  apply h.injective
  change h (e (R (bd (x / m))) : ℂ) = h (β x)
  rw [he]
  have h4 := hR (x / m * (2 * Real.pi)) ⟨by have := hx.1; positivity, by
    have : x / m ≤ 1 := (div_le_one hm).mpr hx.2
    nlinarith⟩
  rw [mul_div_cancel_right₀ _ hp.ne'] at h4
  rw [h4]
  congr 2
  field_simp

end CriticalFK.P266
