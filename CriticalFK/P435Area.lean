import CriticalFK.P435Class
import CriticalFK.P291Bulk
import CriticalFK.P88Read
import CriticalFK.P435Ray

/-! P435, second cut, part 3: the readings `wr Θ` of a bead by area: the points of the half-plane are sampled by the critical area and `Θ` sees the
field in the chart in which the sampled point has modulus 1. The rule for every chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- The critical area, if it is finite. -/
def ar (g : HField) : Measure ℂ := fv (S01.criticalChaos g)

instance (g : HField) : IsFiniteMeasure (ar g) := by unfold ar; infer_instance

theorem measurable_ar : Measurable ar := measurable_fv (P47.measurable_criticalChaos hWin)

/-- The total area. -/
def at' (g : HField) : ℝ≥0∞ := ar g univ

theorem measurable_at : Measurable at' := (Measure.measurable_coe MeasurableSet.univ).comp measurable_ar

/-- **The reading by area.** -/
def wr (Θ : HField → ℝ≥0∞) (g : HField) : ℝ≥0∞ := ∫⁻ w, Θ (dp ‖w‖ g) ∂ar g

variable {Θ : HField → ℝ≥0∞} {g h : HField}

theorem measurable_wr (hΘ : Measurable Θ) : Measurable (wr Θ) := by
  have m1 : Measurable fun q : HField × ℂ => dp ‖q.2‖ q.1 :=
    Measurable.comp (g := fun q : HField × ℝ => dp q.2 q.1) (f := fun q : HField × ℂ => (q.1, ‖q.2‖)) measurable_dp
      (measurable_fst.prodMk (measurable_norm.comp measurable_snd))
  exact measurable_lint (κ := ar) measurable_ar (fun _ => inferInstance) (hΘ.comp m1)

/-- A good field with finite area. -/
structure Af (g : HField) : Prop where
  good : P47.CriticalGood g
  fin : S01.criticalChaos g univ < ⊤

theorem ar_eq (H : Af g) : ar g = S01.criticalChaos g := fv_eq H.fin

theorem ar_off (g : HField) : ar g Hᶜ = 0 := by
  unfold ar fv
  split_ifs
  · exact (P53.criticalChaos_localMeasure g).1
  · rfl

theorem ar_pos (g : HField) : ∀ᵐ w ∂ar g, w ∈ H := mem_ae_iff.2 (ar_off g)

theorem norm_pos_of {w : ℂ} (hw : w ∈ H) : 0 < ‖w‖ := norm_pos_iff.2 fun h => by
  rw [h] at hw; exact lt_irrefl (0 : ℝ) hw

theorem Af.chart (A : Af h) {f : ℂ → ℂ} (hf : Conf f hWin hWin) : Af (chg 2 hWin f h) := by
  obtain ⟨h1, h2⟩ := P291.ag_chart hf A.good
  refine ⟨h1, ?_⟩
  have := measure_inter_conull (s := univ) (P53.criticalChaos_localMeasure (chg 2 hWin f h)).1
  rw [univ_inter] at this
  rw [← this, h2 _ subset_rfl hWin.isOpen.measurableSet]
  exact (measure_mono (subset_univ _)).trans_lt A.fin

/-- The point in the chart `f`. -/
abbrev src (f : ℂ → ℂ) : ℂ → ℂ := S04.sourceInverse hWin f

/-- **The rule for charts**: the points are sampled in the original surface. -/
theorem Af.lint (A : Af h) {f : ℂ → ℂ} (hf : Conf f hWin hWin) {Φ : ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ w ∂ar (chg 2 hWin f h) = ∫⁻ z in f '' H, Φ (src f z) ∂ar h := by
  have hi : P87.Inj H H f (src f) := P87.source_inj hf
  have e : ar (chg 2 hWin f h) = P87.pull H f (src f) (ar h) := by
    refine Measure.ext fun B hB => ?_
    have h1 : ar (chg 2 hWin f h) B = ar (chg 2 hWin f h) (B ∩ H) := (measure_inter_conull (ar_off _)).symm
    have h2 : P87.pull H f (src f) (ar h) B = P87.pull H f (src f) (ar h) (B ∩ H) := by
      unfold P87.pull; rw [Measure.restrict_apply hB, Measure.restrict_apply (hB.inter hi.openV.measurableSet), inter_assoc, inter_self]
    rw [h1, h2, hi.pull_apply _ (hB.inter hi.openV.measurableSet) inter_subset_right, ar_eq (A.chart hf), ar_eq A]
    exact (P291.ag_chart hf A.good).2 _ inter_subset_right (hB.inter hi.openV.measurableSet)
  have hm : AEMeasurable (src f) ((ar h).restrict (f '' H)) := hi.contI.aemeasurable hi.openI.measurableSet
  have hmem : ∀ᵐ z ∂(ar h).restrict (f '' H), src f z ∈ H := by
    refine (ae_restrict_iff' hi.openI.measurableSet).2 (ae_of_all _ ?_)
    rintro _ ⟨x, hx, rfl⟩
    rw [hi.left x hx]; exact hx
  have hmem' : ∀ᵐ w ∂((ar h).restrict (f '' H)).map (src f), w ∈ H := (ae_map_iff hm hi.openV.measurableSet).2 hmem
  rw [e]
  unfold P87.pull
  rw [Measure.restrict_eq_self_of_ae_mem hmem', lintegral_map' hΦ.aemeasurable hm]

theorem measurable_wrF (hΘ : Measurable Θ) (g : HField) : Measurable fun w : ℂ => Θ (dp ‖w‖ g) := by
  have m1 : Measurable fun w : ℂ => dp ‖w‖ g :=
    Measurable.comp (g := fun q : HField × ℝ => dp q.2 q.1) (f := fun w : ℂ => (g, ‖w‖)) measurable_dp (measurable_const.prodMk measurable_norm)
  exact hΘ.comp m1

/-- The reading of a surface in a chart. -/
theorem Af.wr_chart (A : Af h) {f : ℂ → ℂ} (hf : Conf f hWin hWin) (hΘ : Measurable Θ) :
    wr Θ (chg 2 hWin f h) = ∫⁻ z in f '' H, Θ (dl ‖src f z‖ (chg 2 hWin f h)) ∂ar h := by
  have hi : P87.Inj H H f (src f) := P87.source_inj hf
  unfold wr
  rw [A.lint hf (measurable_wrF hΘ _)]
  refine setLIntegral_congr_fun hi.openI.measurableSet ?_
  rintro _ ⟨x, hx, rfl⟩
  show Θ (dp ‖src f (f x)‖ _) = _
  rw [dp_eq (by rw [hi.left x hx]; exact norm_pos_of hx)]

theorem Af.at_chart (A : Af h) {f : ℂ → ℂ} (hf : Conf f hWin hWin) : at' (chg 2 hWin f h) = ar h (f '' H) := by
  have := A.lint hf (Φ := 1) measurable_one
  show ar (chg 2 hWin f h) univ = _
  simpa using this

theorem Af.dil (A : Af g) {a : ℝ} (ha : 0 < a) : Af (dl a g) := A.chart (conf_mul_half ha)

theorem dil_onto {a : ℝ} (ha : 0 < a) : mulChart (a : ℂ) '' H = H := by
  refine subset_antisymm (image_subset_iff.2 (conf_mul_half ha).maps) fun z hz => ?_
  refine ⟨((a⁻¹ : ℝ) : ℂ) * z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩
  show (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

theorem Af.at_dil (A : Af g) {a : ℝ} (ha : 0 < a) : at' (dl a g) = at' g := by
  show at' (chg 2 hWin (mulChart (a : ℂ)) g) = _
  rw [A.at_chart (conf_mul_half ha), dil_onto ha]
  have := measure_inter_conull (s := univ) (ar_off g)
  rw [univ_inter] at this; exact this

theorem Af.wr_dil (A : Af g) (hΘ : Measurable Θ) {a : ℝ} (ha : 0 < a) : wr Θ (dl a g) = wr Θ g := by
  have hi : P87.Inj H H (mulChart (a : ℂ)) (src (mulChart (a : ℂ))) := P87.source_inj (conf_mul_half ha)
  show wr Θ (chg 2 hWin (mulChart (a : ℂ)) g) = _
  rw [A.wr_chart (conf_mul_half ha) hΘ, dil_onto ha, Measure.restrict_eq_self_of_ae_mem (ar_pos g)]
  refine lintegral_congr_ae ((ar_pos g).mono fun z hz => ?_)
  have h1 : z ∈ mulChart (a : ℂ) '' H := by rw [dil_onto ha]; exact hz
  obtain ⟨x, hx, rfl⟩ := h1
  have hx0 := norm_pos_of hx
  have e : ‖mulChart (a : ℂ) x‖ = a * ‖x‖ := by
    show ‖(a : ℂ) * x‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  show Θ (dl ‖src (mulChart (a : ℂ)) (mulChart (a : ℂ) x)‖ (dl a g)) = Θ (dp ‖mulChart (a : ℂ) x‖ g)
  rw [hi.left x hx, dl_dl ha hx0, e, dp_eq (mul_pos ha hx0)]

theorem Af.cls_wr (A : Af g) (hΘ : Measurable Θ) : cls (wr Θ) (Bead.of 2 g) = wr Θ g := cls_of fun _ ha => A.wr_dil hΘ ha
theorem Af.cls_at (A : Af g) : cls at' (Bead.of 2 g) = at' g := cls_of fun _ ha => A.at_dil ha

theorem wr_le (hΘ : ∀ x, Θ x ≤ 1) (g : HField) : wr Θ g ≤ at' g := by
  unfold wr at'
  calc _ ≤ ∫⁻ _, 1 ∂ar g := lintegral_mono fun _ => hΘ _
    _ = _ := by simp

end CriticalFK.P435
