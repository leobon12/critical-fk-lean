import CriticalFK.P848Area
import CriticalFK.P848Radial
import CriticalFK.P848Weight

/-! P848, the area of `below` as a product, for almost every sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P848
open S49 P604

variable {γ : ℝ}

/-- A measurable family read at a measurable index from a countable set. -/
theorem meas_index {A ι : Type} [MeasurableSpace A] [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {F : A → ι → ℝ≥0∞}
    (h : ∀ j, Measurable fun x => F x j) {f : A → ι} (hf : Measurable f) : Measurable fun x => F x (f x) :=
  (measurable_from_prod_countable_left (f := fun p : A × ι => F p.1 p.2) h).comp (measurable_id.prodMk hf)

theorem sub_mem (h : S04.Subcritical γ) : γ ∈ Ioo (0 : ℝ) 2 := ⟨sub_pos' h, h.2⟩

/-- Everything which holds for almost every sample. -/
theorem ae_base (hP : Perimeter) (hγ : S04.Subcritical γ) : ∀ᵐ x ∂base, Continuous (dfc (dr γ) x.1) ∧ Sk03.AreaGood γ x.2 ∧
    0 < pr γ x.2 ∧ perim γ x.2 < ⊤ := by
  have h1 : ∀ᵐ w ∂twoLaw, Continuous (dfc (dr γ) w) := (cont_rad P44.U2_2_Coupling_of).mono fun w h => h _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae (ae_good (sub_mem hγ)),
    Measure.quasiMeasurePreserving_snd.ae (hP.1 γ (Or.inl hγ)).2] with x a b c
  exact ⟨a, b, ENNReal.toReal_pos c.1.ne' c.2.ne, c.2⟩

/-- The factor in front of the area. -/
theorem expo_split (hγ : 0 < γ) {l : ℝ} (hl : 0 < l) (w : Two) {G : PField} (hG : 0 < pr γ G) (M : ℝ) (u : ℂ) :
    Real.exp (γ * expo γ l w G M u) =
      (l / pr γ G) ^ 2 * Real.exp (γ * M) * Real.exp (-(γ * dfc (dr γ) w (Real.log ‖u‖ + endT (dr γ) w M))) := by
  have h : (l / pr γ G) ^ 2 = Real.exp (2 * Real.log (l / pr γ G)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hl hG)]; norm_num
  rw [h, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold expo pr
  field_simp
  ring

/-- The integral of the deficits against the area. -/
def II (γ : ℝ) (w : Two) (G : PField) (M : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (-(γ * dfc (dr γ) w (Real.log ‖u‖ + endT (dr γ) w M)))) ∂nu γ G

theorem mass_eq (hγ : S04.Subcritical γ) {l : ℝ} (hl : 0 < l) (M : ℝ) {w : Two} (hw : Continuous (dfc (dr γ) w)) {G : PField}
    (hG : Sk03.AreaGood γ G) (hp : 0 < pr γ G) :
    S49.mass γ (below γ l (w, G, M)) = ENNReal.ofReal ((l / pr γ G) ^ 2 * Real.exp (γ * M)) * II γ w G M := by
  rw [mass_below (sub_mem hγ) l M hw hG]
  unfold II
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [expo_split (sub_pos' hγ) hl w hp, ENNReal.ofReal_mul (by positivity)]

theorem ev_dr : ∀ᶠ γ in 𝓝[<] (2 : ℝ), dr γ ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ev_sub, dr_tendsto.eventually_lt_const one_pos] with γ h1 h2
  exact ⟨(dr_pos h1).le, h2.le⟩

theorem sub_one_le (h : S04.Subcritical γ) : 1 ≤ γ := by
  have : (1 : ℝ) ≤ Real.sqrt (8 / 3) := Real.one_le_sqrt.2 (by norm_num)
  linarith [h.1]

end CriticalFK.P848
