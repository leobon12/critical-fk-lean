import CriticalFK.P85IntensityLimit
import CriticalFK.P85TypedMain
import CriticalFK.P84Area
import CriticalFK.P526Root
import CriticalFK.S03StatementsLeading

/-! P1434: with probability near one ALL interfaces with blue perimeter of the order of the unit
have a definite area on both sides. First moment of the loops (E3.1b) and a bound of the limiting
density: `d s u` is at most linear in `u`. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1434
open S03

/-- Cut-off in the perimeter. -/
def chi (α β s : ℝ) : ℝ := max 0 (min 1 (min (2*s/α - 1) (2 - s/β)))
/-- Cut-off in the area: near 0 or near 1. -/
def edge (e u : ℝ) : ℝ := max 0 (min 1 (2 - min u (1-u)/e))
def bump (α β e : ℝ) (p : ℝ × ℝ) : ℝ := chi α β p.1 * edge e p.2

theorem chi_nonneg (α β s : ℝ) : 0 ≤ chi α β s := le_max_left _ _
theorem chi_le (α β s : ℝ) : chi α β s ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem edge_nonneg (e u : ℝ) : 0 ≤ edge e u := le_max_left _ _
theorem edge_le (e u : ℝ) : edge e u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem chi_one {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : α ≤ s) (h2 : s ≤ β) : chi α β s = 1 := by
  have h3 : 1 ≤ s/α := (one_le_div hα).2 h1
  have h4 : s/β ≤ 1 := (div_le_one hβ).2 h2
  have h5 : 2*s/α = 2*(s/α) := by ring
  unfold chi
  rw [min_eq_left (le_min (by rw [h5]; linarith) (by linarith)), max_eq_right zero_le_one]

theorem chi_zero {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : s ∉ Icc (α/2) (2*β)) : chi α β s = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  by_cases h1 : α/2 ≤ s
  · have h2 : 2*β < s := by
      by_contra h2; exact h ⟨h1, not_lt.1 h2⟩
    have : 2 ≤ s/β := (le_div_iff₀ hβ).2 h2.le
    exact (min_le_right _ _).trans (by linarith)
  · push Not at h1
    have : 2*s/α ≤ 1 := (div_le_one hα).2 (by linarith)
    exact (min_le_left _ _).trans (by linarith)

theorem edge_one {e u : ℝ} (he : 0 < e) (h : ¬ (e ≤ u ∧ u ≤ 1-e)) : edge e u = 1 := by
  have h1 : min u (1-u) ≤ e := by
    by_cases h2 : e ≤ u
    · have : 1 - e < u := by by_contra h3; exact h ⟨h2, not_lt.1 h3⟩
      exact (min_le_right _ _).trans (by linarith)
    · push Not at h2; exact (min_le_left _ _).trans h2.le
  have h2 : min u (1-u)/e ≤ 1 := (div_le_one he).2 h1
  unfold edge
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem edge_zero {e u : ℝ} (he : 0 < e) (h1 : 2*e ≤ u) (h2 : 2*e ≤ 1-u) : edge e u = 0 := by
  have h3 : 2 ≤ min u (1-u)/e := (le_div_iff₀ he).2 (le_min h1 h2)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem bump_test {α β e : ℝ} (hα : 0 < α) (hαβ : α ≤ β) : IsIntensityTest (bump α β e) := by
  have hβ : 0 < β := hα.trans_le hαβ
  refine ⟨?_, fun u _ => ?_, α/2, 2*β, by positivity, by linarith, fun s u _ hs => ?_⟩
  · have : Continuous (bump α β e) := by unfold bump chi edge; fun_prop
    exact this.continuousOn
  · change chi α β 0 * _ = 0
    rw [chi_zero hα hβ (fun h => absurd h.1 (by linarith)), zero_mul]
  · change chi α β s * _ = 0
    rw [chi_zero hα hβ hs, zero_mul]

/-- The density with the cut-off is small everywhere. -/
theorem dens_small {α β e s v : ℝ} (hs : 0 < s) (he : 0 < e) (hv : v ∈ Icc (0:ℝ) 1) :
    P85.dens (bump α β e) s v ≤ 24*e/s^6 := by
  have h1 := P85.d_nonneg s v
  have h2 := P85.d_nonneg s (1-v)
  have h3 : bump α β e (s, v) ≤ 1 := (mul_le_of_le_one_left (edge_nonneg _ _) (chi_le _ _ _)).trans (edge_le _ _)
  have h4 : 0 ≤ bump α β e (s, v) := mul_nonneg (chi_nonneg _ _ _) (edge_nonneg _ _)
  unfold P85.dens
  rw [P85.clip_eq hv]
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ 2*e → d s x * d s y ≤ 24*e/s^6 := by
    intro x y hx hxe
    calc d s x * d s y ≤ (6*x/s^4) * (2/s^2) :=
          mul_le_mul (P85.d_le_linear hs hx) (P85.d_le hs y) (P85.d_nonneg _ _) (by positivity)
      _ = 12*x/s^6 := by field_simp; ring
      _ ≤ 12*(2*e)/s^6 := by gcongr
      _ = _ := by ring
  have le : bump α β e (s, v) * d s v * d s (1-v) ≤ d s v * d s (1-v) := by
    rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg h1 h2) h3
  by_cases h5 : v ≤ 2*e
  · exact le.trans (key v (1-v) hv.1 h5)
  by_cases h6 : 1 - v ≤ 2*e
  · refine le.trans ?_
    rw [mul_comm]; exact key (1-v) v (by linarith [hv.2]) h6
  · push Not at h5 h6
    have : bump α β e (s, v) = 0 := by
      change _ * edge e v = 0
      rw [edge_zero he h5.le h6.le, mul_zero]
    rw [this, zero_mul, zero_mul]; positivity

theorem limiting_small {α β e : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (he : 0 < e) :
    limitingIntensity (bump α β e) ≤ 24*e/(α/2)^11 * (2*β) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hz : ∀ s u, u ∈ Icc (0:ℝ) 1 → s ∉ Icc (α/2) (2*β) → bump α β e (s,u) = 0 := fun s u _ hs => by
    change chi α β s * _ = 0
    rw [chi_zero hα hβ hs, zero_mul]
  rw [P85.limiting_eq hz (by positivity) le_rfl]
  have hpt : ∀ s, ‖P85.limitDensity (bump α β e) s‖ ≤ 24*e/(α/2)^11 := by
    intro s
    unfold P85.limitDensity
    by_cases hs : s ∈ Icc (α/2) (2*β)
    swap
    · rw [P85.mass_zero hz hs]; simp; positivity
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    have h1 : ‖∫ v in (0:ℝ)..1, P85.dens (bump α β e) s v‖ ≤ 24*e/s^6 * |1-0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [uIoc_of_le zero_le_one] at hv
      have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le, hv.2⟩
      have h0 : 0 ≤ P85.dens (bump α β e) s v :=
        mul_nonneg (mul_nonneg (mul_nonneg (chi_nonneg _ _ _) (edge_nonneg _ _)) (P85.d_nonneg _ _))
          (P85.d_nonneg _ _)
      rw [Real.norm_of_nonneg h0]
      exact dens_small hs0 he hv'
    rw [sub_zero, abs_one, mul_one] at h1
    have h2 : (1:ℝ) ≤ 2*π^2 := by nlinarith [two_le_pi]
    rw [norm_mul, norm_div, norm_div, norm_one, Real.norm_of_nonneg (show 0 ≤ 2*π^2 by positivity),
      Real.norm_of_nonneg (show 0 ≤ s^5 by positivity)]
    calc _ ≤ 1 * ((24*e/s^6)/s^5) := by
          gcongr
          exact (div_le_one (by positivity)).2 h2
      _ = 24*e/s^11 := by field_simp
      _ ≤ _ := by gcongr; exact hs.1
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*β) fun s _ => hpt s
  rw [sub_zero, abs_of_nonneg (by positivity)] at h
  exact (le_abs_self _).trans h

/-- Interfaces with blue perimeter in `[α,β]` units and a side of area below `e`. -/
def Lopsided {n : ℕ+} (α β e : ℝ) (x : ST1.F n) : Prop :=
  ∃ L : ST1.Interface (ST1.representative x).1.val (ST1.representative x).2,
    α ≤ (bluePerimeter (ST1.representative x) L : ℝ)/B n ∧
    (bluePerimeter (ST1.representative x) L : ℝ)/B n ≤ β ∧
    ¬ (e ≤ blueArea (ST1.representative x) L ∧ blueArea (ST1.representative x) L ≤ 1 - e)

theorem lopsided_test {n : ℕ+} {α β e : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (he : 0 < e) {x : ST1.F n}
    (h : Lopsided α β e x) : 1 ≤ loopTest (bump α β e) x := by
  obtain ⟨L, h1, h2, h3⟩ := h
  unfold loopTest
  have h4 : bump α β e (bluePerimeter (ST1.representative x) L / B n,
      blueArea (ST1.representative x) L) = 1 := by
    change chi α β _ * edge e _ = 1
    rw [chi_one hα (hα.trans_le hαβ) h1 h2, edge_one he h3, one_mul]
  rw [← h4]
  exact Finset.single_le_sum (f := fun L => bump α β e (bluePerimeter (ST1.representative x) L / B n,
      blueArea (ST1.representative x) L))
    (fun L _ => mul_nonneg (chi_nonneg _ _ _) (edge_nonneg _ _)) (Finset.mem_univ L)

theorem areas_definite (h : S03.E3_1b) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {η : ℝ} (hη : 0 < η) :
    ∃ e > 0, ∀ᶠ n in atTop, I01.finiteLaw n {x | Lopsided α β e x.1.1} ≤ ENNReal.ofReal η := by
  have hβ : 0 < β := hα.trans_le hαβ
  set c := 24/(α/2)^11 * (2*β) with hc
  have hc0 : 0 < c := by positivity
  set e := η/(2*c) with he
  have he0 : 0 < e := by positivity
  refine ⟨e, he0, ?_⟩
  have h1 : limitingIntensity (bump α β e) < η := by
    refine (limiting_small hα hαβ he0).trans_lt ?_
    have : 24*e/(α/2)^11 * (2*β) = c * e := by rw [hc]; ring
    rw [this, he]
    have : c * (η/(2*c)) = η/2 := by field_simp
    linarith
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    ((h _ (bump_test hα hαβ)).eventually_lt_const h1)] with n hn
  rw [loopIntensity, dite_eq_left (Nat.succ_pos n)] at hn
  have e1 : I01.finiteLaw n {x | Lopsided α β e x.1.1} =
      ST1.FiniteModel.finiteModelMeasure (ST4.size n) {x | Lopsided α β e x} :=
    P526.finiteLaw_class n {x | Lopsided α β e x}
  rw [e1]
  have h0 : ∀ x : ST1.F (ST4.size n), 0 ≤ loopTest (bump α β e) x := fun x =>
    Finset.sum_nonneg fun L _ => mul_nonneg (chi_nonneg _ _ _) (edge_nonneg _ _)
  have h2 : ENNReal.ofReal (∫ x, loopTest (bump α β e) x ∂ST1.FiniteModel.finiteModelMeasure (ST4.size n)) =
      ∫⁻ x, ENNReal.ofReal (loopTest (bump α β e) x) ∂ST1.FiniteModel.finiteModelMeasure (ST4.size n) :=
    ofReal_integral_eq_lintegral_ofReal (P85.model_integrable _) (Eventually.of_forall h0)
  calc _ = ∫⁻ x in {x | Lopsided α β e x}, 1 ∂ST1.FiniteModel.finiteModelMeasure (ST4.size n) := by
        rw [setLIntegral_one]
    _ ≤ ∫⁻ x in {x | Lopsided α β e x}, ENNReal.ofReal (loopTest (bump α β e) x)
          ∂ST1.FiniteModel.finiteModelMeasure (ST4.size n) :=
        setLIntegral_mono' (MeasurableSet.of_discrete) fun x hx => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (lopsided_test hα hαβ he0 hx)
    _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal η := by rw [← h2]; exact ENNReal.ofReal_le_ofReal hn.le

end CriticalFK.P1434
