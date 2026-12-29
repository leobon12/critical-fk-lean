import CriticalFK.S41StatementsBeads
import CriticalFK.P99Critical
import CriticalFK.P88Cov
import CriticalFK.P87Critical
import MoT.S24BRBB

/-! P281, part A: the two reflections of a bead at the level of fields. The law of a bead is invariant, the constants commute, and
the reflections exchange the lengths of the two banks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41

variable {γ : ℝ}

theorem near_sub (h : Near γ) : S04.Subcritical γ ∨ γ = 2 := by
  rcases h.2.lt_or_eq with h2 | h2
  · exact Or.inl ⟨(Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans h.1, h2⟩
  · exact Or.inr h2

theorem near_pos (h : Near γ) : 0 < γ := (Real.sqrt_nonneg _).trans_lt h.1

theorem turn_fun : (fun z : ℂ => -z⁻¹) = fun z => -1 / z := by funext z; rw [neg_div, one_div]

theorem turn_mob : (fun z : ℂ => -z⁻¹) = P88.mob 0 (-1) 1 0 := by
  funext z; unfold P88.mob; simp [neg_div]

theorem turn_conf : Conf (fun z : ℂ => -z⁻¹) hWin hWin := by rw [turn_fun]; exact S03F3.conf_inv

theorem meas_turn (γ : ℝ) : Measurable (turnField γ) := measurable_chg γ turn_conf
theorem meas_mirror : Measurable mirrorField := S04C1.measurable_flip

/-! ### Additive constants -/

theorem turn_shift (γ : ℝ) (h : HField) (a : ℝ) : turnField γ (IGBlueprint.shift h a) = IGBlueprint.shift (turnField γ h) a :=
  S08J.chg_shift turn_conf h a

theorem mirror_shift (h : HField) (a : ℝ) : mirrorField (IGBlueprint.shift h a) = IGBlueprint.shift (mirrorField h) a := by
  show Anc.flipFld _ = _
  exact S24BRB.flip_shift h a

/-! ### The law of the bead -/

/-- What a reflection does to the sample of a bead. -/
structure Refl (γ : ℝ) (R : HField → HField) : Prop where
  meas : Measurable R
  shift : ∀ h a, R (IGBlueprint.shift h a) = IGBlueprint.shift (R h) a
  act : ∃ (σ : TwoSided → TwoSided) (R₀ : HField → HField), MeasurePreserving σ twoSided twoSided ∧
    MeasurePreserving R₀ (gaussField hWin latH) (gaussField hWin latH) ∧
    ∀ c (b : TwoSided) (_ : S06O2.GoodTwo b) Y m, R (beadOf γ c 2 ((b, Y), m)) = beadOf γ c 2 ((σ b, R₀ Y), m)

theorem refl_mirror (γ : ℝ) : Refl γ mirrorField where
  meas := meas_mirror
  shift := mirror_shift
  act := ⟨id, Anc.flipFld, MeasurePreserving.id _, ⟨S04C1.measurable_flip, S03F3.symm_half.2.1.2⟩,
    fun c b hb Y m => S04C1.flip_rad (S04C1.good_max zero_le_two c m hb) Y⟩

theorem refl_turn (γ : ℝ) : Refl γ (turnField γ) where
  meas := meas_turn γ
  shift := turn_shift γ
  act := ⟨S04C1.swap, _, S04C1.swap_law, ⟨S03F1.measurable_comp S03F3.conf_inv, S03F3.symm_half.2.2.2⟩, fun c b hb Y m => by
    unfold turnField; rw [turn_fun]
    exact S04C1.reverse zero_le_two c S03F3.conf_inv (fun z => by rw [norm_div, norm_neg, norm_one, one_div])
      (fun z hz => S04C1.corr_neg_inv hz) b hb Y m⟩

theorem refl_of {R : HField → HField} (h : R = turnField γ ∨ R = mirrorField) : Refl γ R := by
  rcases h with rfl | rfl
  · exact refl_turn γ
  · exact refl_mirror γ

theorem noise_good : ∀ᵐ ω ∂noise, S06O2.GoodTwo ω.1 := SRO3.ae_good_sample latH

/-- An image of the sample law with a constant of any law. -/
theorem refl_map {R : HField → HField} (H : Refl γ R) (c : ℝ) (ρ : Measure ℝ) [SFinite ρ]
    (hm : AEMeasurable (beadOf γ c (U := hWin) 2) (noise.prod ρ)) :
    ((noise.prod ρ).map (beadOf γ c 2)).map R = (noise.prod ρ).map (beadOf γ c 2) := by
  obtain ⟨σ, R₀, hσ, hR, h⟩ := H.act
  have hP : MeasurePreserving (Prod.map (Prod.map σ R₀) (id : ℝ → ℝ)) (noise.prod ρ) (noise.prod ρ) :=
    (hσ.prod hR).prod (MeasurePreserving.id ρ)
  rw [AEMeasurable.map_map_of_aemeasurable H.meas.aemeasurable hm]
  conv_rhs => rw [← hP.map_eq]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [hP.map_eq]; exact hm) hP.measurable.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae noise_good] with p hp
  exact h c p.1.1 hp p.1.2 p.2

theorem beadLaw_refl {R : HField → HField} (H : Refl γ R) (W : ℝ) : (beadLaw γ W).map R = beadLaw γ W :=
  refl_map H _ _ (aemeasurable_beadOf γ W)

theorem aem_shape (γ W : ℝ) : AEMeasurable (beadShape γ W) noise := S04C1.aem_zero γ _

theorem shapeLaw_refl {R : HField → HField} (H : Refl γ R) (W : ℝ) : (noise.map (beadShape γ W)).map R = noise.map (beadShape γ W) := by
  obtain ⟨σ, R₀, hσ, hR, h⟩ := H.act
  have hP : MeasurePreserving (Prod.map σ R₀) noise noise := hσ.prod hR
  rw [AEMeasurable.map_map_of_aemeasurable H.meas.aemeasurable (aem_shape γ W)]
  conv_rhs => rw [← hP.map_eq]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [hP.map_eq]; exact aem_shape γ W) hP.measurable.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [noise_good] with ω hω
  exact h _ ω.1 hω ω.2 0

end CriticalFK.P281
