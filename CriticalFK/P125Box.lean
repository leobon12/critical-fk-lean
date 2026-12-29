import CriticalFK.P125Couple
import CriticalFK.P125Strip
import MoT.S03F3L

/-! P125. The fixed boxes, and how the even field looks in an affine chart centred on the real line. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125

/-- An open rectangle over the real line. -/
def rect (a b c : ℝ) : Window := ⟨{u | |u.re| < a ∧ b < u.im ∧ u.im < c},
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))⟩

/-- The box of the connectors at unit scale `128 s`. -/
def Vw : Window := rect (1 / 2) (1 / 1024) (1 / 2)
/-- The larger box of the zero boundary field. -/
def Bw : Window := rect (3 / 5) (1 / 2048) (3 / 5)
def Kw : Set ℂ := Icc (-(1 / 2)) (1 / 2) ×ℂ Icc (1 / 1024) (1 / 2)

lemma mem_rect {a b c : ℝ} {u : ℂ} : u ∈ rect a b c ↔ |u.re| < a ∧ b < u.im ∧ u.im < c := Iff.rfl

lemma Kw_compact : IsCompact Kw := isCompact_Icc.reProdIm isCompact_Icc

lemma Vw_sub : (Vw : Set ℂ) ⊆ Kw := fun u hu => by
  obtain ⟨h1, h2, h3⟩ := mem_rect.1 hu
  rw [abs_lt] at h1
  exact ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.le, h3.le⟩⟩

lemma Kw_sub : Kw ⊆ (Bw : Set ℂ) := fun u hu => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  change -(1 / 2) ≤ u.re at h1
  change u.re ≤ 1 / 2 at h2
  change 1 / 1024 ≤ u.im at h3
  change u.im ≤ 1 / 2 at h4
  refine mem_rect.2 ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma Vw_conn : IsConnected (points Vw) := by
  have h : Convex ℝ (points Vw) := by
    have : points Vw = Complex.reLm ⁻¹' Ioo (-(1 / 2)) (1 / 2) ∩ Complex.imLm ⁻¹' Ioo (1 / 1024) (1 / 2) := by
      ext u
      show (|u.re| < 1 / 2 ∧ 1 / 1024 < u.im ∧ u.im < 1 / 2) ↔ _
      rw [abs_lt]; rfl
    rw [this]
    exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  refine h.isConnected ⟨⟨0, 1 / 4⟩, ?_⟩
  show |(0 : ℝ)| < 1 / 2 ∧ (1 / 1024 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2
  norm_num

lemma Vw_half : Vw ≤ hWin := fun u hu => by
  show 0 < u.im
  have := (mem_rect.1 hu).2.1; linarith

lemma Bw_mir : Disjoint (Bw : Set ℂ) (mir Bw) := by
  refine Set.disjoint_left.2 fun u h1 h2 => ?_
  have a := (mem_rect.1 h1).2.1
  have b := (mem_rect.1 (mem_mir.1 h2)).2.1
  rw [show (star u).im = -u.im from Complex.conj_im u] at b
  linarith

lemma Bw_ball : ((Bw ⊔ mir Bw : Window) : Set ℂ) ⊆ Metric.ball 0 1 := by
  have key : ∀ u ∈ (Bw : Set ℂ), ‖u‖ < 1 := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := mem_rect.1 hu
    have : ‖u‖ ^ 2 < 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have := abs_lt.1 h1
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  rintro u (h | h)
  · rw [mem_ball_zero_iff]; exact key u h
  · rw [mem_ball_zero_iff, ← norm_star]; exact key _ h

lemma Bw_circ : circ ((Bw ⊔ mir Bw : Window) : Set ℂ) = 0 := by
  refine measure_mono_null Bw_ball (measure_eq_zero_iff_ae_notMem.2 ?_)
  have h := S03F3.norm_circAt 0
  simp only [S03F3.circAt, Real.exp_zero] at h
  exact h.mono fun z hz h' => by rw [mem_ball_zero_iff, hz] at h'; exact lt_irrefl _ h'

/-- The field seen in the disk with centre `x` and radius `ρ`, normalized there. -/
def rec (ρ x : ℝ) (h : PlaneField) : PlaneField := addConst (affineComp ρ x h) (-circleAvg h ρ x)

/-- **The even pinned field in the chart**, when its even part in the chart is known in `V`. -/
theorem field_id {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) {V V' : Window} (hV : (V' : Set ℂ) = aff ρ x '' V) {h g : PlaneField} {c c' : ℝ}
    (e : evenFld V (addConst (affineComp ρ x h) c) = restrictField V g) :
    restrictField V' (evenFld ⊤ (shift h c')) =
      restrictField V' (affineComp ρ⁻¹ (-((x : ℂ) / ρ)) (addConst g (√2 * (c' - c)))) := by
  have hT : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  refine DFunLike.ext _ _ fun φ => ?_
  -- the test in the chart
  let χ : PlaneTest := testAffinePull ρ⁻¹ (-((x : ℂ) / ρ)) (asTest ⊤ φ)
  have vχ : ∀ u, χ u = φ (aff ρ x u) := fun u => by
    show testAffinePull ρ⁻¹ (-((x : ℂ) / ρ)) (asTest ⊤ φ) u = _
    rw [testAffinePull_apply _ _ hi.ne', S03F1.asTest_apply le_top]
    congr 1
    simp only [aff]; push_cast; field_simp; ring
  have hχV : tsupport χ ⊆ (V : Set ℂ) := by
    have h1 : tsupport χ ⊆ aff ρ x ⁻¹' tsupport φ := by
      refine closure_minimal (fun u hu => ?_) ((isClosed_tsupport φ).preimage (by unfold aff; fun_prop))
      refine subset_tsupport _ ?_
      rw [Function.mem_support] at hu ⊢
      rwa [vχ] at hu
    intro u hu
    have h2 := φ.tsupport_subset (h1 hu)
    rw [hV] at h2
    obtain ⟨w, hw, he⟩ := h2
    have : w = u := by
      have h3 := add_right_cancel he
      exact mul_left_cancel₀ hρ' h3
    exact this ▸ hw
  let ψ : Test V := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχV⟩
  have vψ : ∀ u, ψ u = φ (aff ρ x u) := vχ
  have eψ : asTest ⊤ ψ = χ := DFunLike.ext _ _ fun u => by rw [S03F1.asTest_apply le_top]; rfl
  have ee : testAffinePull ρ (x : ℂ) (evenTest ⊤ ψ) = evenTest ⊤ (asTest ⊤ φ) := DFunLike.ext _ _ fun z => by
    rw [testAffinePull_apply _ _ hρ.ne']
    show (√2)⁻¹ * (asTest ⊤ ψ ((z - x) / ρ) + asTest ⊤ (fun u => ψ (star u)) ((z - x) / ρ)) =
      (√2)⁻¹ * (asTest ⊤ (asTest ⊤ φ) z + asTest ⊤ (fun u => asTest ⊤ φ (star u)) z)
    rw [S03F1.asTest_apply le_top, exists_flip hT le_top, S03F1.asTest_apply le_rfl, exists_flip hT le_rfl,
      S03F1.asTest_apply le_top, S03F1.asTest_apply le_top, vψ, vψ]
    have h1 : aff ρ x ((z - x) / ρ) = z := by simp only [aff]; field_simp; ring
    have h2 : aff ρ x (star ((z - x) / ρ)) = star z := by
      have : star ((z - (x : ℂ)) / ρ) = (star z - x) / ρ := by
        show (starRingEnd ℂ) ((z - x) / ρ) = ((starRingEnd ℂ) z - x) / ρ
        rw [map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
      rw [this]; simp only [aff]; field_simp; ring
    rw [h1, h2]
  have i1 : ∫ z, evenTest ⊤ (asTest ⊤ φ) z = √2 * ∫ z, φ z := by
    rw [integral_evenTest hT le_rfl]
    simp only [S03F1.asTest_apply (le_top : V' ≤ ⊤) φ]
    rw [← mul_assoc]; congr 1
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp; nlinarith
  have i2 : ∫ z, evenTest ⊤ ψ z = √2 * ∫ z, ψ z := by
    rw [integral_evenTest hT le_top, ← mul_assoc]; congr 1
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp; nlinarith
  have i3 : ∫ z, ψ z = (ρ ^ 2)⁻¹ * ∫ z, φ z := by
    have := GFFInv.integral_testAffinePull (z := -((x : ℂ) / ρ)) (asTest ⊤ φ) hi
    rw [inv_pow] at this
    simp only [S03F1.asTest_apply (le_top : V' ≤ ⊤) φ] at this
    exact this
  have h1 := congrArg (fun T : Fld V => T ψ) e
  simp only [evenFld_eval hT le_top, S03F1.restrict_eval le_top, eψ] at h1
  rw [GFFInv.addConst_apply, GFFInv.affineComp_apply, ee, i2] at h1
  rw [S03F1.restrict_eval le_top, S03F1.restrict_eval le_top, evenFld_eval hT le_rfl, shift_eval, i1,
    GFFInv.affineComp_apply, GFFInv.addConst_apply]
  have h2 : ∫ u, testAffinePull ρ⁻¹ (-((x : ℂ) / ρ)) (asTest ⊤ φ) u = ∫ u, ψ u := rfl
  rw [h2]
  show _ = _ * (g χ + _)
  rw [← h1, i3]
  field_simp
  ring

end CriticalFK.P125
