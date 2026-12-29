import CriticalFK.P850Turn
import CriticalFK.P604Defs

/-! P850, 4: integrals of `spunLaw` over the ordinary disk, its area mark and the angle; the area law at 2. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P850
open S04 S49 P88
attribute [local irreducible] chg P607.centered P607.pointField seen

instance : SFinite angleLaw := by unfold angleLaw; infer_instance

instance : IsProbabilityMeasure angleLaw := ⟨by
  have h : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top⟩

theorem measurable_inner (γ : ℝ) {F : PField → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : ℝ × DiskState => ∫⁻ z, F (seen γ p.1 p.2.1 z) ∂(p.2.2.1 : Measure ℂ) :=
  P607.measurable_finite_integral (m := fun p : ℝ × DiskState => p.2.2.1) measurable_snd.snd.fst
    (f := fun q : (ℝ × DiskState) × ℂ => F (seen γ q.1.1 q.1.2.1 q.2)) (hF.comp (measurable_seen γ))

/-- **The law of the turned disk.** -/
theorem spun_lint {γ l : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hl : 0 < l) (hC : S49.E1_chart) {F : PField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂spunLaw γ l = ∫⁻ d, ∫⁻ θ, ∫⁻ z, F (seen γ θ d.1 z) ∂(d.2.1 : Measure ℂ) ∂angleLaw ∂diskLaw γ l := by
  have hd := (hC γ hγ l hl).1
  have := marked_sfin hγ l
  have := P101.disk_prob hγ l
  have : SFinite (discLaw γ l) := by unfold discLaw; infer_instance
  have m1 : Measurable fun p : ℝ × PField => F (turnBy γ p.1 p.2) := hF.comp (measurable_turn γ)
  have key : ∀ θ, ∫⁻ h, F (turnBy γ θ h) ∂discLaw γ l = ∫⁻ d, ∫⁻ z, F (seen γ θ d.1 z) ∂(d.2.1 : Measure ℂ) ∂diskLaw γ l := fun θ => by
    have m2 : Measurable fun d : DiskState × ℂ => F (seen γ θ d.1.1 d.2) :=
      (hF.comp (measurable_seen γ)).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have mθ : Measurable fun h : PField => F (turnBy γ θ h) := m1.comp measurable_prodMk_left
    rw [discLaw, lintegral_map' mθ.aemeasurable hd]
    calc _ = ∫⁻ d, F (seen γ θ d.1.1 d.2) ∂markedDisk γ l :=
          lintegral_congr_ae ((marked_inside hγ hl).mono fun d hz => by
            show F (turnBy γ θ (discOf γ d)) = F (seen γ θ d.1.1 d.2)
            rw [seen_disc γ θ d.1 hz])
      _ = _ := by
          rw [markedDisk, Measure.lintegral_bind (P607.measurable_finite_graph (m := fun d : DiskState => d.2.1)
            measurable_snd.fst).aemeasurable m2.aemeasurable]
          exact lintegral_congr fun d => lintegral_map m2 measurable_prodMk_left
  unfold spunLaw
  rw [lintegral_map hF (measurable_turn γ), lintegral_prod _ m1.aemeasurable, lintegral_congr key]
  exact lintegral_lintegral_swap (measurable_inner γ hF).aemeasurable

theorem measurable_massAt (γ : ℝ) : Measurable (mass γ : PField → ℝ≥0∞) := by
  unfold S49.mass S41.area
  split_ifs
  · exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos pWin)
  · exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_normalizedChaos γ pWin)

/-- Functions of the field and of the total area. -/
theorem spun_mass {γ l : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hl : 0 < l) (hC : S49.E1_chart) {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (h, (mass γ h).toReal) ∂spunLaw γ l =
      ∫⁻ d, ∫⁻ θ, ∫⁻ z, F (seen γ θ d.1 z, ((d.2.1 : Measure ℂ) univ).toReal) ∂(d.2.1 : Measure ℂ) ∂angleLaw ∂diskLaw γ l := by
  rw [spun_lint hγ hl hC (F := fun h => F (h, (mass γ h).toReal))
    (hF.comp (measurable_id.prodMk (measurable_massAt γ).ennreal_toReal))]
  refine lintegral_congr_ae ?_
  filter_upwards [mass_seen hγ hl, area_inside hγ hl] with d h1 h2
  refine lintegral_congr fun θ => lintegral_congr_ae (h2.mono fun z hz => ?_)
  show F (_, (mass γ (seen γ θ d.1 z)).toReal) = _
  rw [h1 z hz θ]

/-- **The area at 2.** -/
theorem area_law {l : ℝ} (hl : 0 < l) (hC : S49.E1_chart) (hM : S49.E1_marks) : P604.AreaLaw l (spunLaw 2 l) := by
  have key : ∀ {G : ℝ → ℝ≥0∞}, Measurable G → ∫⁻ h, G (mass 2 h).toReal ∂spunLaw 2 l = ∫⁻ h, G (mass 2 h).toReal ∂discLaw 2 l :=
    fun {G} hG => by
      rw [spun_mass (Or.inr rfl) hl hC (F := fun p => G p.2) (hG.comp measurable_snd), P601.mass_integral hl hG]
      refine lintegral_congr fun d => ?_
      simp only [lintegral_const, measure_univ, mul_one]
      exact mul_comm _ _
  have hm := measurable_massAt 2
  obtain ⟨-, h2, -, h4, -⟩ := hM l hl
  have hset : MeasurableSet {h : PField | 0 < mass 2 h ∧ mass 2 h < ⊤} :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  refine ⟨hm.ennreal_toReal.aemeasurable, ?_, ?_⟩
  · have hv : MeasurableSet {v : ℝ | v ≤ 0} := measurableSet_Iic
    have e : ∀ x : ℝ≥0∞, (0 < x ∧ x < ⊤) ↔ 0 < x.toReal := fun x => ENNReal.toReal_pos_iff.symm
    have h3 := key (G := {v : ℝ | v ≤ 0}.indicator 1) (measurable_one.indicator hv)
    have h5 : ∫⁻ h, {v : ℝ | v ≤ 0}.indicator (1 : ℝ → ℝ≥0∞) (mass 2 h).toReal ∂discLaw 2 l = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) (h2.mono fun h hh => indicator_of_notMem (by
        show ¬ (mass 2 h).toReal ≤ 0
        exact not_le.2 ((e _).1 hh.2)) _), lintegral_zero]
    have h6 := (lintegral_eq_zero_iff ((measurable_one.indicator hv).comp hm.ennreal_toReal)).1 (h3.trans h5)
    filter_upwards [h6] with h hh
    rw [e]
    by_contra hn
    have h7 : (mass 2 h).toReal ∈ {v : ℝ | v ≤ 0} := not_lt.1 hn
    have : {v : ℝ | v ≤ 0}.indicator (1 : ℝ → ℝ≥0∞) (mass 2 h).toReal = 1 := indicator_of_mem h7 _
    exact one_ne_zero (this.symm.trans hh)
  · rw [← h4]
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    rw [lintegral_map hG hm.ennreal_toReal, lintegral_map hG hm.ennreal_toReal, key hG]

end CriticalFK.P850
