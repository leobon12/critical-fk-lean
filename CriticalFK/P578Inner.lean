import CriticalFK.P578Source
import CriticalFK.P578Average

/-! The offspring disk: ordinary source, target and directions show the helper part of
the record with the full lattice order, uniformly in the size and in the two anchors. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

theorem inner_lower (hL : PrefixLaw) (hO : OffsetMass) (e : PassageCase) (d : ℕ)
    (he : e.Valid d) (hh : e.hasHelper = true) : ∃ (c : ℝ≥0∞) (r₀ : ℝ), 0 < c ∧ ∀ r ≥ r₀,
    let P := unitPerimeter r
    1 ≤ P → ∀ R B, RegularRecord e r P R → R.helper = some B → ∀ (l : ℕ) (y d₀ d₁ : ℤ),
      (jump e : ℝ) / 2 * P ≤ l → (l : ℝ) ≤ 4 * jump e * P →
      (sourceWidth e : ℝ) * P ≤ y → (y : ℝ) + sourceWidth e * P + 1 ≤ l →
      |(d₀ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P →
      |(d₁ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P →
      c * (wordMass (blockWord B) * ENNReal.ofReal (1 / P ^ 2)) ≤
        ∫⁻ D, innerProb e r P R y d₀ d₁ ⟨l,D⟩ ∂S03.criticalDisk l := by
  obtain ⟨c,hc,hc',hp⟩ := prefix_lower hL
  have he' := he
  obtain ⟨⟨h1,h2,h3,h4,hv,h6,h7,h8,hi,hiv⟩,hb,-⟩ := he'
  have hv' : (0 : ℝ) < e.regime.v := by exact_mod_cast hv
  have hi' : (0 : ℝ) < e.regime.inset := by exact_mod_cast hi
  have hiv' : 10 * (e.regime.inset : ℝ) < e.regime.v := by exact_mod_cast hiv
  have hb' : (0 : ℝ) < e.bound := by exact_mod_cast hb
  have hη' : (0 : ℝ) < e.regime.helperEta := by exact_mod_cast h3
  have hw : (sourceWidth e : ℝ) = ((e.regime.v : ℝ)/10 - e.regime.inset)/100 := by
    simp [sourceWidth]
  have hw0 : (0 : ℝ) < sourceWidth e := by rw [hw]; linarith
  have hj := jump_pos he
  have hjb : (jump e : ℝ) ≥ 20 * (e.bound + e.regime.v + 1) := by
    have : 20 * (e.bound + e.regime.v + 1) ≤ jump e := by unfold jump; linarith
    exact_mod_cast this
  obtain ⟨a,r₀,ha,hO⟩ := hO e.regime.helperEta (e.regime.v/90) (e.regime.v/20) hη' (by positivity)
    (by linarith)
  have hq : (0 : ℝ) < sourceWidth e / (4 * jump e) := by positivity
  refine ⟨ENNReal.ofReal (sourceWidth e / (4 * jump e)) * (c / 8 * ENNReal.ofReal a),
    max r₀ 1, ?_, ?_⟩
  · refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 hq).ne' (mul_ne_zero
      (ENNReal.div_pos hc.ne' (by norm_num)).ne' (ENNReal.ofReal_pos.2 ha).ne')
  intro r hr P hP R B hR hRB l y d₀ d₁ hl1 hl2 hy1 hy2 hd0 hd1
  have hr0 : r₀ ≤ r := (le_max_left _ _).trans hr
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans hr
  have hP0 : 0 < P := by linarith
  have hwP : 0 < (sourceWidth e : ℝ) * P := by positivity
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,hR⟩ := hR
  rw [ite_eq_left hh] at hR
  obtain ⟨B',hB',-,-,hoff,hbox⟩ := hR
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hRB)
  have hl10 : 10 * ((e.bound + e.regime.v + 1 : ℝ) * P) ≤ l := by nlinarith
  have hl8 : 8 ≤ l := by
    have : (8 : ℝ) ≤ l := by nlinarith [mul_pos hb' hP0, mul_pos hv' hP0]
    exact_mod_cast this
  have hρ0 : 0 ≤ ((e.bound : ℝ) + e.regime.v) * P := by positivity
  have hρl : 8 * (((e.bound : ℝ) + e.regime.v) * P) + 8 ≤ l := by
    linarith [mul_pos hb' hP0, mul_pos hv' hP0]
  have hn : |((helperInner e r : ℕ) : ℝ) - e.regime.helperEta * r| ≤ 1 := by
    have a1 := Nat.floor_le (show 0 ≤ (e.regime.helperEta : ℝ) * r by positivity)
    have a2 := Nat.lt_floor_add_one ((e.regime.helperEta : ℝ) * r)
    unfold helperInner
    rw [abs_le]; constructor <;> linarith
  have key := sources_average (r := r) (R := R) (d₀ := d₀) (d₁ := d₁) hw0 (by linarith) hP0
    (by omega) hl2 hy1 hy2
    (c / 8 * (ENNReal.ofReal (a / P ^ 2) * wordMass (blockWord B'))) (fun s hs hsl => by
      refine le_trans ?_ (source_lower hRB hsl hl8 hρ0 hρl hp
        (helperInner e r + (blockWord B').length))
      gcongr
      exact gap_sum hs (fun G hG => inner_stays he hP0 (fun a => (hbox a).1) hd0 hd1 hG)
        (hO r hr0 (helperInner e r) hn (gapEnd R y d₀ d₁ s) (gapEnd_small he hP0 hoff hd0 hd1 hs)))
  refine le_trans (le_of_eq ?_) key
  rw [div_eq_mul_one_div a, ENNReal.ofReal_mul ha.le]; ring

end CriticalFK.P578
