import CriticalFK.P88Bulk
import MoT.S03J2C

/-! P88, part D: real Möbius maps as collars of the half-plane; the case of the
identity compares two edges of the same field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

def mob (a b c d : ℝ) (z : ℂ) : ℂ := ((a:ℂ) * z + b) / ((c:ℂ) * z + d)

variable {a b c d : ℝ}

theorem den_ne (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) : (c:ℂ) * z + d ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h2 hdet; simp at h2; rw [h2] at hdet; simp at hdet
  · exact hz.ne' h1

theorem mob_cond (hdet : a * d - b * c = 1) {z : ℂ} (hz : (c:ℂ) * z + d ≠ 0) : (a:ℂ) - c * mob a b c d z = 1 / ((c:ℂ) * z + d) := by
  have h : (a:ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  unfold mob
  field_simp
  linear_combination h

theorem mob_inv (hdet : a * d - b * c = 1) {z : ℂ} (hz : (c:ℂ) * z + d ≠ 0) : mob d (-b) (-c) a (mob a b c d z) = z := by
  have h : (a:ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  have h1 := mob_cond hdet hz
  unfold mob at h1 ⊢
  push_cast
  have h2 : (-(c:ℂ)) * (((a:ℂ) * z + b) / ((c:ℂ) * z + d)) + a = 1 / ((c:ℂ) * z + d) := by rw [← h1]; ring
  have h3 : (d:ℂ) * (((a:ℂ) * z + b) / ((c:ℂ) * z + d)) + -(b:ℂ) = z / ((c:ℂ) * z + d) := by
    rw [← mul_div_assoc, div_add' _ _ _ hz]
    congr 1
    linear_combination z * h
  rw [h2, h3, one_div, div_inv_eq_mul, div_mul_cancel₀ _ hz]

theorem mob_analytic {z : ℂ} (hz : (c:ℂ) * z + d ≠ 0) : AnalyticAt ℂ (mob a b c d) z := by
  unfold mob
  exact ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hz

theorem mob_deriv (hdet : a * d - b * c = 1) {z : ℂ} (hz : (c:ℂ) * z + d ≠ 0) :
    deriv (mob a b c d) z = 1 / ((c:ℂ) * z + d) ^ 2 := by
  have h : (a:ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  have h1 := (((hasDerivAt_id z).const_mul (a:ℂ)).add_const (b:ℂ)).div (((hasDerivAt_id z).const_mul (c:ℂ)).add_const (d:ℂ)) hz
  have h2 : HasDerivAt (mob a b c d) (1 / ((c:ℂ) * z + d) ^ 2) z := by
    refine h1.congr_deriv ?_
    simp only [id]
    congr 1
    linear_combination h
  exact h2.deriv

theorem mob_im (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) : 0 < (mob a b c d z).im := by
  have h0 : 0 < Complex.normSq ((c:ℂ) * z + d) := Complex.normSq_pos.2 (den_ne hdet hz)
  have e : (mob a b c d z).im = z.im / Complex.normSq ((c:ℂ) * z + d) := by
    unfold mob
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination z.im * hdet
  rw [e]; exact div_pos hz h0

theorem mob_conf (hdet : a * d - b * c = 1) : Conf (mob a b c d) hWin hWin where
  diff z hz := (mob_analytic (den_ne hdet hz)).differentiableAt.differentiableWithinAt
  inj z hz w hw h := by rw [← mob_inv hdet (den_ne hdet hz), ← mob_inv hdet (den_ne hdet hw), h]
  maps _ hz := mob_im hdet hz

theorem half_edge_open {I : Set ℝ} (hI : IsOpen I) : FlatEdge hWin I :=
  ⟨hI, fun x _ => ⟨1, one_pos, by rw [inter_comm]; rfl⟩⟩

theorem den_real {x : ℝ} (h : c * x + d ≠ 0) : (c:ℂ) * (x:ℂ) + d ≠ 0 := by exact_mod_cast h

theorem mob_edge (x : ℝ) : mob a b c d x = (((a * x + b) / (c * x + d) : ℝ) : ℂ) := by unfold mob; push_cast; rfl

/-- A real Möbius map as a collar from `I` to the punctured line. -/
def mobCollar (hdet : a * d - b * c = 1) {I : Set ℝ} (hI : IsOpen I) (h1 : ∀ x ∈ I, c * x + d ≠ 0)
    (h2 : ∀ x ∈ I, a * x + b ≠ 0) : Collar hWin hWin I {0}ᶜ where
  map := mob a b c d
  inv := mob d (-b) (-c) a
  edge := fun x => (a * x + b) / (c * x + d)
  extension := {z | (c:ℂ) * z + d ≠ 0}
  extension_open := isOpen_ne_fun (by fun_prop) (by fun_prop)
  extension_contains := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact den_ne hdet hz
    · exact den_real (h1 x hx)
  analytic := fun z hz => mob_analytic hz
  injective := fun z hz w hw h => by rw [← mob_inv hdet hz, ← mob_inv hdet hw, h]
  inverse := fun z hz => mob_inv hdet hz
  inverse_analytic := by
    rintro _ ⟨z, hz, rfl⟩
    refine mob_analytic ?_
    have h := mob_cond hdet hz
    push_cast
    rw [show (-(c:ℂ)) * mob a b c d z + a = a - c * mob a b c d z by ring, h]
    exact one_div_ne_zero hz
  edge_chart := by
    refine ⟨mob_conf hdet, half_edge_open hI, fun x hx => ⟨div_ne_zero (h2 x hx) (h1 x hx), ?_⟩⟩
    have h := (mob_analytic (a := a) (b := b) (den_real (h1 x hx))).continuousAt.tendsto
    rw [mob_edge] at h
    exact h.mono_left nhdsWithin_le_nhds
  edge_values := fun x _ => mob_edge x
  edge_derivative := fun x hx => by
    rw [mob_deriv hdet (den_real (h1 x hx))]
    have e : (1:ℂ) / ((c:ℂ) * (x:ℂ) + d) ^ 2 = ((1 / (c * x + d) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by have := h1 x hx; positivity, rfl⟩

theorem measurable_mob : Measurable (mob a b c d) := by unfold mob; fun_prop

theorem mobCollar_meas {Ω : Type} [MeasurableSpace Ω] (hdet : a * d - b * c = 1) {I : Set ℝ} (hI : IsOpen I)
    (h1 : ∀ x ∈ I, c * x + d ≠ 0) (h2 : ∀ x ∈ I, a * x + b ≠ 0) :
    MeasurableCollar fun _ : Ω => mobCollar hdet hI h1 h2 := by
  have hk : ∀ k : ℕ, Measurable (iteratedDeriv k (mob a b c d)) := fun k => by
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact measurable_mob
    | succ k _ => rw [iteratedDeriv_succ]; exact measurable_deriv _
  refine ⟨fun k => (hk k).comp measurable_snd, measurable_mob.comp measurable_snd, ?_⟩
  have : Measurable fun x : ℝ => (a * x + b) / (c * x + d) := by fun_prop
  exact this.comp measurable_snd

theorem mob_id : mob 1 0 0 1 = id := by funext z; simp [mob]

/-- `PullAdd` for the change of chart. -/
theorem pullAdd_chg (γ : ℝ) {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) :
    PullAdd f (corr γ f) h (chg γ V f h) := by
  obtain ⟨P, h1, h2, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule hf.diff hf.inj hf.maps (hf.corr_cont γ)
  exact fun φ => ⟨P φ, h1 φ, h4 φ, h2 h φ⟩

/-- Every conformal automorphism of the half-plane is a real Möbius map. -/
theorem exists_mob {f : ℂ → ℂ} (hf : ConfOnto f hWin hWin) :
    ∃ a b c d : ℝ, a * d - b * c = 1 ∧ EqOn f (mob a b c d) (points hWin) := by
  obtain ⟨g, hg⟩ := MoT.S03J2.half_eq hf
  refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, ?_, fun z hz => ?_⟩
  · have := g.det_coe; rw [Matrix.det_fin_two] at this; linarith
  · rw [hg hz]; rfl

end CriticalFK.P88
