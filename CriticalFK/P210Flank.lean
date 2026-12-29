import CriticalFK.P210Root
import CriticalFK.S10ChecksChart
import CriticalFK.S10DefsSweep
import IGBlueprint.Lib.N62_7FinCrv

/-! P210 (Lemma 6.5): the contacts of a branch with each flank are in order; the position on the boundary seen from
the source is one function for all targets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2 CriticalFK.S10 CriticalFK.S10.Chord

theorem map_back {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map f).map (InverseOn f (closure half)) = c := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [N17_2Chart.map_map hK (hK.image_of_continuousOn hf) hc hf (mapsTo_image _ _) (N14_1.continuousOn_inverseOn hK hf hi),
    N17_2Chart.map_congr (f := InverseOn f (closure half) ∘ f) (g := id) hc fun x hx => N6_4Fin.inverseOn_eq hi hx]
  exact N62_7Fin.ofFun_run _

theorem value_exh {r : ℝ} (h : r ≠ 0) : (value (exh r)).re = -r⁻¹ := by rw [exh_ne h]; exact Complex.ofReal_re _

/-- **Contacts with a flank go away from the source.** -/
theorem flank {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {c : Curve} (hc : Good c) :
    FlankMonotone (c.map f) f := by
  intro s t u ht htu hu h1 h2
  have e : (c.map f).map (InverseOn f (closure half)) = c := map_back hf hi hc.2.2.2
  rw [e] at h1 h2 ⊢
  rcases htu.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨a, ha, e1⟩ := h1
  obtain ⟨b, hb, e2⟩ := h2
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hu.le⟩
  have hu0 : c.run u ≠ pt 0 := fun h => by
    have h3 : u = 0 := hc.1 hu1 ⟨le_rfl, zero_le_one⟩ (h.trans hc.2.1.symm)
    linarith
  have hreal : ∀ x : ℝ, value (realPt x) = x := fun x => rfl
  by_cases ha0 : a = 0
  · rw [← e1, ha0, hreal]; simp
  have hb0 : b ≠ 0 := fun h => hu0 (by rw [← e2, h]; show pt _ = _; simp)
  have x1 : ∀ {x : ℝ}, x ≠ 0 → realPt x = exh (-x⁻¹) := fun {x} hx => by
    rw [exh_ne (by simpa using hx)]; congr 1; simp
  have x2 : ∀ {x : ℝ}, x ∈ s.ray → x ≠ 0 → s.sign * -x⁻¹ ≤ 0 := fun {x} hx h0 => by
    cases s
    · have hx' : x ≤ 0 := by
        have h9 : 0 < (-1 : ℝ) * x := hx
        linarith
      show (-1 : ℝ) * -x⁻¹ ≤ 0
      have := inv_nonpos.2 hx'; linarith
    · have hx' : 0 ≤ x := by
        have h9 : 0 < (1 : ℝ) * x := hx
        linarith
      show (1 : ℝ) * -x⁻¹ ≤ 0
      have := inv_nonneg.2 hx'; linarith
  have h3 := contact_mono hc ht1 hu1 hlt (e1.symm.trans (x1 ha0)) (e2.symm.trans (x1 hb0)) (x2 ha ha0) (x2 hb hb0)
  have h4 := (abs_side (x2 hb hb0) (x2 ha ha0)).2 h3
  rw [← e1, ← e2, hreal, hreal, Complex.ofReal_re, Complex.ofReal_re]
  rw [abs_neg, abs_neg, abs_inv, abs_inv] at h4
  exact ((inv_lt_inv₀ (abs_pos.2 hb0) (abs_pos.2 ha0)).1 h4).le

/-- The position on the boundary seen from the source `x`. -/
def pos (U : Window) (x v : Sph) : ℝ :=
  let X := value (InverseOn (baseChart U) (closure disc) x)
  (-Complex.I * X / (value (InverseOn (baseChart U) (closure disc) v) - X)).re

theorem chord_exh {X Y : ℂ} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (h : X ≠ Y) (r : ℝ) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ discChord X Y (exh r) = pt w ∧ (-Complex.I * X / (w - X)).re = r + (-Complex.I * X / (Y - X)).re := by
  have hXY : X - Y ≠ 0 := sub_ne_zero.2 h
  by_cases hr : r = 0
  · exact ⟨Y, hY.le, by rw [hr, exh_zero, discChord_pole], by rw [hr, zero_add]⟩
  have hn : ((-r⁻¹ : ℝ) : ℂ) + chordShift X Y ≠ 0 := shift_ne hX hY h (by simp)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hX1 : X * conj X = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hX]; norm_num
  have hs : X * chordShift X Y = Complex.I * (X - Y) := by
    unfold chordShift; linear_combination (-(Complex.I * Y)) * hX1
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  have hd : (r : ℂ) * chordShift X Y - 1 ≠ 0 := fun h0 => hn (by
    push_cast; field_simp; linear_combination h0)
  refine ⟨_, ?_, by rw [exh_ne hr]; exact discChord_pt hn, ?_⟩
  · have h1 := (discChord_chart hX hY h).1.2.image_closure (mem_image_of_mem _ (exh_cl r))
    rw [(discChord_chart hX hY h).1.1.2.2.1.image_eq, exh_ne hr] at h1
    erw [discChord_pt hn] at h1
    obtain ⟨z, hz, he⟩ := N78Ray.closure_disc.subset h1
    rw [← OnePoint.coe_injective he]; exact mem_closedBall_zero_iff.1 hz
  · have e : Y + (X - Y) * chordShift X Y / (((-r⁻¹ : ℝ) : ℂ) + chordShift X Y) - X = (X - Y) / ((r : ℂ) * chordShift X Y - 1) := by
      push_cast
      have hn' : -(r : ℂ)⁻¹ + chordShift X Y ≠ 0 := by simpa using hn
      have h5 : -(r : ℂ)⁻¹ + chordShift X Y = ((r : ℂ) * chordShift X Y - 1) / r := by field_simp; ring
      rw [h5, div_div_eq_mul_div, eq_div_iff hd, sub_mul, add_mul, div_mul_cancel₀ _ hd]; ring
    have hYX : Y - X ≠ 0 := sub_ne_zero.2 h.symm
    have e2 : -Complex.I * X / ((X - Y) / ((r : ℂ) * chordShift X Y - 1)) = (r : ℂ) + -Complex.I * X / (Y - X) := by
      rw [div_div_eq_mul_div, div_eq_iff hXY, add_mul, div_mul_eq_mul_div, ← neg_sub Y X, mul_neg (-Complex.I * X), neg_div, mul_div_cancel_right₀ _ hYX]
      linear_combination (-(Complex.I * r)) * hs + (- (r : ℂ) * (X - Y)) * Complex.I_mul_I
    rw [e, e2, Complex.add_re, Complex.ofReal_re]

theorem pos_exh {U : Window} (h : JordanDisk (onSphere U)) {x y : Sph} (hx : x ∈ frontier (onSphere U)) (hy : y ∈ frontier (onSphere U)) (hxy : x ≠ y)
    (r : ℝ) : pos U x (chordChart U x y (exh r)) = r + pos U x y := by
  obtain ⟨X, hX, e1, e1'⟩ := baseChart_inverse h hx
  obtain ⟨Y, hY, e2, e2'⟩ := baseChart_inverse h hy
  have hne : X ≠ Y := by rintro rfl; exact hxy (e1'.symm.trans e2')
  obtain ⟨w, hw, hw1, hw2⟩ := chord_exh hX hY hne r
  have e3 : chordChart U x y (exh r) = baseChart U (pt w) := by
    rw [chordChart, ite_eq_left h, e1, e2, ← hw1]; rfl
  have e4 : value (InverseOn (baseChart U) (closure disc) (baseChart U (pt w))) = w := by
    rw [N6_4Fin.inverseOn_eq (baseChart_spec h).2 (by rw [N78Ray.closure_disc]; exact ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩)]; rfl
  unfold pos
  rw [e3, e4, e1, e2]
  exact hw2

end CriticalFK.P210
