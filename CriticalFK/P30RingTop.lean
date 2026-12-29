import CriticalFK.P30RingEL2
import IGBlueprint.Lib.N11_4TfrDom
import IGBlueprint.Lib.N8_2Jordan
import IGBlueprint.Lib.N78_RingMap
import IGBlueprint.Lib.N79_2Proper
import InteractingSLE.WangWu.ChamberJordan

/-! P30: a Jordan ring of the plane whose inner boundary lies inside the outer one is conformally a
round annulus. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15 LQGMetric.JordanMap InteractingSLE.WangWu

/-- The closed disc is mapped onto the closed inside of a Jordan curve. -/
theorem jordan_disc {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧ Φ '' ball 0 1 = jordanIn Γ ∧ Φ '' sphere 0 1 = Γ := by
  obtain ⟨c, hc⟩ := (JordanSides hΓ).2.2.2.1
  let T : ℂ ≃ₜ ℂ := Homeomorph.addRight (-c)
  have hT : ∀ z, T z = z - c := fun z => (sub_eq_add_neg z c).symm
  have hfr : frontier (T '' jordanIn Γ) = T '' Γ := by
    rw [← T.image_frontier, frontier_jordanIn hΓ]
  have hJ : IsJordanCurve (frontier (T '' jordanIn Γ)) := by
    rw [hfr]
    obtain ⟨γ, h1, h2, rfl⟩ := hΓ
    exact ⟨fun z => T (γ z), T.continuous.comp_continuousOn h1,
      fun a ha b hb e => h2 ha hb (T.injective e), (image_image T γ _).symm⟩
  obtain ⟨φ, h1, h2, h3, -, -, h4, h5⟩ := IGBlueprint.Lib.N8_2Jordan.exists_normalized_jordan
    (T.isOpenMap _ (isOpen_jordanIn hΓ)) ((isPreconnected_jordanIn hΓ).image _ T.continuous.continuousOn)
    ⟨c, hc, by rw [hT, sub_self]⟩ (by
      have : T '' jordanIn Γ ⊆ T '' closure (jordanIn Γ) := image_mono subset_closure
      exact (((isBounded_jordanIn hΓ).isCompact_closure).image T.continuous).isBounded.subset this) hJ
  rw [hfr] at h5
  have back : ∀ S : Set ℂ, (fun z => z + c) '' (T '' S) = S := fun S => by
    rw [image_image]; simp only [hT, sub_add_cancel, image_id']
  refine ⟨fun z => φ z + c, h1.add continuousOn_const, fun a ha b hb e => h2 ha hb
    (add_right_cancel e), h3.add_const c, ?_, ?_⟩
  · rw [← image_image (fun z => z + c) φ, h4, back]
  · rw [← image_image (fun z => z + c) φ, h5, back]

/-- The closed model ring. -/
def cl2 : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
def op2 : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

theorem op2_sub : op2 ⊆ cl2 := fun _ h => ⟨h.1.le, h.2.le⟩
theorem s1_sub : sphere (0 : ℂ) 1 ⊆ cl2 := fun z h => by
  have : ‖z‖ = 1 := by simpa using h
  constructor <;> rw [this]; norm_num
theorem s2_sub : sphere (0 : ℂ) 2 ⊆ cl2 := fun z h => by
  have : ‖z‖ = 2 := by simpa using h
  constructor <;> rw [this]; norm_num

theorem isOpen_op2 : IsOpen op2 :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isPreconnected_op2 : IsPreconnected op2 :=
  IGBlueprint.Lib.N79_2.isPreconnected_annulus one_pos two_pos

theorem cl2_sub_closure : cl2 ⊆ closure op2 := by
  intro z hz
  have hz0 : 0 < ‖z‖ := by linarith [hz.1]
  -- the points `(1 + e (3/2/‖z‖ - 1)) z`
  have hc : Continuous fun e : ℝ => ((1 + e * (3 / 2 / ‖z‖ - 1) : ℝ) : ℂ) * z := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_mul, add_zero, Complex.ofReal_one, one_mul] at ht
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with e he
  have h1 : (1 + e * (3 / 2 / ‖z‖ - 1)) * ‖z‖ = (1 - e) * ‖z‖ + e * (3 / 2) := by field_simp; ring
  have h2 : 0 ≤ 1 + e * (3 / 2 / ‖z‖ - 1) := by
    have : 0 < 3 / 2 / ‖z‖ := by positivity
    nlinarith [he.1, he.2, mul_pos he.1 this]
  have h3 : ‖((1 + e * (3 / 2 / ‖z‖ - 1) : ℝ) : ℂ) * z‖ = (1 - e) * ‖z‖ + e * (3 / 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, h1]
  constructor <;> rw [h3] <;> nlinarith [he.1, he.2, hz.1, hz.2]

variable {g : ℂ → ℂ}

theorem isJordan_scale {ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn g (sphere 0 ρ))
    (hi : InjOn g (sphere 0 ρ)) : IsJordanCurve (g '' sphere 0 ρ) := by
  have hm : MapsTo (fun z : ℂ => (ρ : ℂ) * z) (sphere 0 1) (sphere 0 ρ) := fun z hz => by
    have : ‖z‖ = 1 := by simpa using hz
    simp [this, abs_of_pos hρ]
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  refine ⟨fun z => g (ρ * z), hc.comp (by fun_prop) hm, fun a ha b hb e =>
    mul_left_cancel₀ hρ' (hi (hm ha) (hm hb) e), ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem g (hm hz)
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ = ρ := by simpa using hz
    refine ⟨z / ρ, ?_, ?_⟩
    · simp [hz', abs_of_pos hρ, hρ.ne']
    · show g (ρ * (z / ρ)) = g z
      rw [mul_div_cancel₀ _ hρ']

/-- The continuous image of a circle is locally connected. -/
theorem locConn_image {g : ℂ → ℂ} (hc : ContinuousOn g (sphere 0 1)) :
    LocallyConnectedSpace (g '' sphere (0 : ℂ) 1) := by
  let e : Time → g '' sphere (0 : ℂ) 1 := fun t =>
    ⟨g (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)), mem_image_of_mem g (by
      rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I _)⟩
  have he : Continuous e := by
    refine Continuous.subtype_mk (hc.comp_continuous (by fun_prop) fun t => ?_) _
    rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I _
  have hs : Function.Surjective e := by
    rintro ⟨_, z, hz, rfl⟩
    have hz' : ‖z‖ = 1 := by simpa using hz
    have hpi := Real.pi_pos
    obtain ⟨θ, hθ, e1⟩ : ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), Complex.exp (θ * Complex.I) = z := by
      refine ⟨toIcoMod Real.two_pi_pos 0 z.arg, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 z.arg, ?_⟩
      have h1 := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 z.arg
      rw [← h1]
      have h2 : Complex.exp (z.arg * Complex.I) = z := by
        have := Complex.norm_mul_exp_arg_mul_I z
        rwa [hz', Complex.ofReal_one, one_mul] at this
      rw [← h2, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-toIcoDiv Real.two_pi_pos 0 z.arg, ?_⟩
      rw [h2]
      push_cast [zsmul_eq_mul]
      ring
    refine ⟨⟨θ / (2 * Real.pi), by have := hθ.1; positivity, ?_⟩, Subtype.ext ?_⟩
    · rw [div_le_one (by positivity)]; exact hθ.2.le
    · show g (Complex.exp ((2 * Real.pi * (θ / (2 * Real.pi)) : ℝ) * Complex.I)) = g z
      rw [mul_div_cancel₀ _ (by positivity), e1]
  have hq : IsQuotientMap e := he.isClosedMap.isQuotientMap he hs
  exact hq.isCoinducing.locallyConnectedSpace

end CriticalFK.P30
