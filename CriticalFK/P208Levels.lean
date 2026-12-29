import CriticalFK.P207Thresholds

noncomputable section
open MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

def sideStep : Side → ℤ
  | .left => -1
  | .right => 1

theorem datum_integerHeight (W : Wall) (s : Side) :
    W.datum s = integerHeight (W.level + sideStep s) := by
  cases s <;> simp [Wall.datum, sideHeight, Side.sign, sideStep, integerHeight] <;> ring

theorem integerHeight_injective : Function.Injective integerHeight := by
  intro a b h
  have : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ heightGap_pos.ne' h
  exact_mod_cast this

/-- The strict nonrepelling interval contains only its central lattice value. -/
theorem integerHeight_open_interval {a b : ℤ}
    (hlo : integerHeight a - heightGap < integerHeight b)
    (hhi : integerHeight b < integerHeight a + heightGap) : a = b := by
  have hlo' : ((a - 1 : ℤ) : ℝ) * heightGap < (b : ℝ) * heightGap := by
    push_cast
    dsimp [integerHeight] at hlo
    nlinarith
  have hhi' : (b : ℝ) * heightGap < ((a + 1 : ℤ) : ℝ) * heightGap := by
    push_cast
    dsimp [integerHeight] at hhi
    nlinarith
  have hab : a - 1 < b := by
    have : ((a - 1 : ℤ) : ℝ) < (b : ℝ) := by nlinarith [heightGap_pos]
    exact_mod_cast this
  have hba : b < a + 1 := by
    have : (b : ℝ) < ((a + 1 : ℤ) : ℝ) := by nlinarith [heightGap_pos]
    exact_mod_cast this
  omega

theorem actualLevel_integerHeight {h : PlaneField} {W : Wall} {c : ℝ}
    (hc : IsActualLevel h W c) : ∃ k : ℤ, c = integerHeight (W.level + 4 * k) := by
  obtain ⟨k, hk⟩ := hc.1
  refine ⟨k, ?_⟩
  rw [hk]
  simp only [integerHeight, commonPeriod, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

theorem actualLevel_eq_datum_of_interval {h : PlaneField} {W V : Wall} {c : ℝ}
    (hc : IsActualLevel h W c) (s : Side)
    (hlo : c - heightGap < V.datum s) (hhi : V.datum s < c + heightGap) :
    c = V.datum s := by
  obtain ⟨k, hk⟩ := actualLevel_integerHeight hc
  rw [hk, datum_integerHeight] at hlo hhi ⊢
  exact congrArg integerHeight (integerHeight_open_interval hlo hhi)

theorem sameParity_actualLevel_ne_datum {p : Bool} {h : PlaneField}
    {W V : Wall} {c : ℝ} (hW : WallParity p W) (hV : WallParity p V)
    (hc : IsActualLevel h W c) (s : Side) : c ≠ V.datum s := by
  obtain ⟨k, hk⟩ := actualLevel_integerHeight hc
  rw [hk, datum_integerHeight]
  intro he
  have he' := integerHeight_injective he
  have hp : W.level % 2 = V.level % 2 := hW.trans hV.symm
  cases s <;> simp only [sideStep] at he' <;> omega

/-- The inclusive L6.4 thresholds force equality in the actual real lift,
provided the observed actual-level certificate is available. -/
theorem L6_4_contact_level_of (h4 : S10.L6_4) :
    ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
      ∀ᵐ x ∂doubleLaw p q B, ∀ s, ValidPair (initialRecord x) s →
        FirstContact x s → IsActualLevel x.lift x.inner x.level →
          x.level = x.outer.datum s := by
  intro p q B hB
  filter_upwards [P207.L6_4_iff_contact_interval.mp h4 p q B hB] with x hx
  intro s hs hcontact hlevel
  obtain ⟨hlo, hhi⟩ := hx s hs hcontact
  exact actualLevel_eq_datum_of_interval hlevel s hlo hhi

theorem L6_4_sameParity_of (h4 : S10.L6_4) :
    ∀ p : Bool, ∀ B : Window, CoordinateBall B →
      ∀ᵐ x ∂doubleLaw p p B, ∀ s, ValidPair (initialRecord x) s →
        WallParity p x.outer → WallParity p x.inner →
          IsActualLevel x.lift x.inner x.level → ¬ FirstContact x s := by
  intro p B hB
  filter_upwards [L6_4_contact_level_of h4 p p B hB] with x hx
  intro s hs houter hinner hlevel hcontact
  exact sameParity_actualLevel_ne_datum hinner houter hlevel s (hx s hs hcontact hlevel)

end CriticalFK.P208
