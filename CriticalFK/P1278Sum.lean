import CriticalFK.P1278Read
import CriticalFK.P1205Mean

/-! P1278: freshness is carried by a change of coordinates, and by a countable partition. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1278
open S10 P38 P203 P1205 P1167

section Data
variable {X : Type} {U : Window} (χ : ℕ → Window → PlaneTest) (W : X → S10.Wall) (L : X → Fld U)
  (φ : Test U)

/-- The four functions in the clauses of `IsFresh`. -/
def lhs (x : X) : ℂ := cis (inn χ (inner (W x)) φ (L x))
def rhs1 (x : X) : ℂ := charGaussian (innerDatum (W x) * ∫ z in points (inner (W x)), φ z)
  (greenCov (points (inner (W x))) φ φ)
def rhs2 (x : X) : ℂ := charGaussian (∫ z, layerMean (inner (W x)) (layerAt W L x) z * φ z)
  (greenCov (points (inner (W x)) \ (layerAt W L x).trace) φ φ)

/-- The clauses on one piece, for sets of the record only. -/
structure Piece [MeasurableSpace X] (N : X → Measure S10.Wall) (M : Measure X) : Prop where
  lim : ∀ φ : Test U, ∀ᵐ x ∂M, Tendsto (fun k => L x (cutT φ (χ k (inner (W x))))) atTop
    (𝓝 (inn χ (inner (W x)) φ (L x)))
  first : ∀ E : Set X, MeasurableSet[extRecord χ W L N] E → ∀ φ : Test U,
    (∫ x in E, lhs χ W L φ x ∂M) = ∫ x in E, rhs1 W φ x ∂M
  layer : ∀ E : Set X, MeasurableSet[layerRecord χ W L N] E → ∀ φ : Test U,
    (∫ x in E, lhs χ W L φ x ∂M) = ∫ x in E, rhs2 W L φ x ∂M

end Data

section Pull
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {U : Window}
  {χ : ℕ → Window → PlaneTest} {W : X → S10.Wall} {L : X → Fld U} {N : X → Measure S10.Wall}
  {W₀ : Y → S10.Wall} {L₀ : Y → Fld U} {N₀ : Y → Measure S10.Wall}

theorem comap_le_ev {T : Type} [MeasurableSpace T] {τ : X → Y} {ℰ : MeasurableSpace Y}
    {M : Measure X} {f : X → T} {g : Y → T} (hg : Measurable[ℰ] g) (h : ∀ᵐ x ∂M, f x = g (τ x)) :
    MeasurableSpace.comap f inferInstance ≤ ev (MeasurableSpace.comap τ ℰ) M := by
  refine measurable_iff_comap_le.1 (ev_of (g := fun x => g (τ x)) ?_ h)
  intro C hC
  exact ⟨g ⁻¹' C, hg hC, rfl⟩

theorem ext_le {τ : X → Y} {M : Measure X} (hW : ∀ᵐ x ∂M, W x = W₀ (τ x))
    (hL : ∀ᵐ x ∂M, L x = L₀ (τ x)) (hN : ∀ᵐ x ∂M, N x = N₀ (τ x)) :
    extRecord χ W L N ≤ ev (MeasurableSpace.comap τ (extRecord χ W₀ L₀ N₀)) M := by
  refine sup_le (sup_le ?_ ?_) (iSup_le fun φ => ?_)
  · exact comap_le_ev (measurable_iff_comap_le.2 (le_sup_left.trans le_sup_left)) hW
  · refine comap_le_ev (g := fun y => outside (W₀ y) (N₀ y))
      (measurable_iff_comap_le.2 (le_sup_right.trans le_sup_left)) ?_
    filter_upwards [hW, hN] with x h1 h2
    rw [h1, h2]
  · refine comap_le_ev (g := fun y => L₀ y φ - inn χ (inner (W₀ y)) φ (L₀ y))
      (measurable_iff_comap_le.2 (le_trans (le_iSup (fun φ : Test U => MeasurableSpace.comap
        (fun y => L₀ y φ - inn χ (inner (W₀ y)) φ (L₀ y)) inferInstance) φ) le_sup_right)) ?_
    filter_upwards [hW, hL] with x h1 h2
    rw [h1, h2]

theorem lay_le {τ : X → Y} {M : Measure X} (hW : ∀ᵐ x ∂M, W x = W₀ (τ x))
    (hL : ∀ᵐ x ∂M, L x = L₀ (τ x)) (hN : ∀ᵐ x ∂M, N x = N₀ (τ x)) :
    layerRecord χ W L N ≤ ev (MeasurableSpace.comap τ (layerRecord χ W₀ L₀ N₀)) M := by
  refine sup_le ((ext_le hW hL hN).trans ?_) ?_
  · rintro E ⟨E', ⟨F, hF, rfl⟩, hE⟩
    exact ⟨τ ⁻¹' F, ⟨F, (le_sup_left : extRecord χ W₀ L₀ N₀ ≤ layerRecord χ W₀ L₀ N₀) F hF, rfl⟩, hE⟩
  · refine comap_le_ev (g := layerAt W₀ L₀) (measurable_iff_comap_le.2 le_sup_right) ?_
    filter_upwards [hW, hL] with x h1 h2
    unfold layerAt
    rw [h1, h2]

theorem pull_int {X Y : Type} {ℰ : MeasurableSpace Y} [MeasurableSpace X] [MeasurableSpace Y]
    (τ : X ≃ᵐ Y) {M : Measure X} {f g : X → ℂ} {f₀ g₀ : Y → ℂ}
    (hf : ∀ᵐ x ∂M, f x = f₀ (τ x)) (hg : ∀ᵐ x ∂M, g x = g₀ (τ x))
    (h : ∀ E : Set Y, MeasurableSet[ℰ] E → (∫ y in E, f₀ y ∂M.map τ) = ∫ y in E, g₀ y ∂M.map τ)
    {E : Set X} (hE : MeasurableSet[ev (MeasurableSpace.comap τ ℰ) M] E) :
    (∫ x in E, f x ∂M) = ∫ x in E, g x ∂M := by
  obtain ⟨E', ⟨F, hF, rfl⟩, he⟩ := hE
  have h1 : (M.map τ).restrict F = (M.restrict (τ ⁻¹' F)).map τ := τ.restrict_map M F
  have h2 := h F hF
  rw [h1, integral_map_equiv, integral_map_equiv] at h2
  rw [setIntegral_congr_set he, setIntegral_congr_set he, integral_congr_ae (ae_restrict_of_ae hf),
    integral_congr_ae (ae_restrict_of_ae hg)]
  exact h2

/-- **Change of coordinates.** -/
theorem Piece.pull (τ : X ≃ᵐ Y) {M : Measure X} (h : Piece χ W₀ L₀ N₀ (M.map τ))
    (hW : ∀ᵐ x ∂M, W x = W₀ (τ x)) (hL : ∀ᵐ x ∂M, L x = L₀ (τ x))
    (hN : ∀ᵐ x ∂M, N x = N₀ (τ x)) : Piece χ W L N M where
  lim φ := by
    filter_upwards [hW, hL, ae_of_ae_map τ.measurable.aemeasurable (h.lim φ)] with x h1 h2 h3
    rw [h1, h2]
    exact h3
  first E hE φ := by
    refine pull_int τ (f₀ := lhs χ W₀ L₀ φ) (g₀ := rhs1 W₀ φ) ?_ ?_
      (fun F hF => h.first F hF φ) (ext_le hW hL hN E hE)
    · filter_upwards [hW, hL] with x h1 h2
      simp only [lhs, h1, h2]
    · filter_upwards [hW] with x h1
      simp only [rhs1, h1]
  layer E hE φ := by
    refine pull_int τ (f₀ := lhs χ W₀ L₀ φ) (g₀ := rhs2 W₀ L₀ φ) ?_ ?_
      (fun F hF => h.layer F hF φ) (lay_le hW hL hN E hE)
    · filter_upwards [hW, hL] with x h1 h2
      simp only [lhs, h1, h2]
    · filter_upwards [hW, hL] with x h1 h2
      have h3 : layerAt W L x = layerAt W₀ L₀ (τ x) := by unfold layerAt; rw [h1, h2]
      simp only [rhs2, h1, h3]

end Pull

section Sum
variable {X : Type} [MeasurableSpace X] {U : Window} {χ : ℕ → Window → PlaneTest}
  {W : X → S10.Wall} {L : X → Fld U} {N : X → Measure S10.Wall}

theorem sum_int {ι : Type} [Countable ι] {M : ι → Measure X} {f g : X → ℂ}
    (hf : Integrable f (Measure.sum M)) (hg : Integrable g (Measure.sum M)) (E : Set X)
    (h : ∀ j, (∫ x in E, f x ∂M j) = ∫ x in E, g x ∂M j) :
    (∫ x in E, f x ∂Measure.sum M) = ∫ x in E, g x ∂Measure.sum M := by
  have hf' := hf.restrict (s := E)
  have hg' := hg.restrict (s := E)
  rw [Measure.restrict_sum_of_countable] at hf' hg' ⊢
  have h1 := hasSum_integral_measure hf'
  have h2 := hasSum_integral_measure hg'
  simp only [h] at h1
  exact h1.unique h2

theorem measurable_char {a v : X → ℝ} (ha : Measurable a) (hv : Measurable v) :
    Measurable fun x => charGaussian (a x) (v x) :=
  P201.charG_cont.measurable.comp (ha.prodMk hv)

theorem lhs_integrable (hχ : IsCut χ) {M : Measure X} [IsFiniteMeasure M] (hW : Measurable W)
    (hL : Measurable L) (φ : Test U) : Integrable (lhs χ W L φ) M :=
  Integrable.of_bound (Lib.N27_1Fin.cis_cont.measurable.comp
    (measurable_innU hχ (measurable_inner.comp hW) hL φ)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (Lib.N27_1Fin.norm_cis_one _).le)

theorem measurable_layerIntU {V : X → Window} {A : X → Layer} (hV : Measurable V)
    (hA : Measurable A) (φ : Test U) :
    Measurable fun x => ∫ z, layerMean (V x) (A x) z * φ z := by
  have h : Measurable fun p : X × ℂ => layerMean (V p.1) (A p.1) p.2 * φ p.2 :=
    (P201.meas_lm (hV.comp measurable_fst) (hA.comp measurable_fst) measurable_snd).mul
      (φ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_areaIntU {V : X → Window} (hV : Measurable V) (φ : Test U) :
    Measurable fun x => ∫ z in points (V x), φ z := by
  have h : Measurable fun p : X × ℂ => if p.2 ∈ points (V p.1) then φ p.2 else 0 :=
    Measurable.ite (((hV.comp measurable_fst).prodMk measurable_snd) P201.meas_mem2)
      (φ.continuous.measurable.comp measurable_snd) measurable_const
  convert (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable using 1
  funext x
  exact (integral_indicator (V x).isOpen.measurableSet).symm

theorem rhs1_integrable (hU : Bornology.IsBounded (points U)) {M : Measure X} [IsFiniteMeasure M]
    (hW : Measurable W) (hle : ∀ᵐ x ∂M, inner (W x) ≤ U) (φ : Test U) :
    Integrable (rhs1 W φ) M := by
  have hi := measurable_inner.comp hW
  refine Integrable.of_bound (measurable_char ((measurable_innerDatum.comp hW).mul
    (measurable_areaIntU hi φ)) (measurable_gv hi φ)).aestronglyMeasurable 1 ?_
  filter_upwards [hle] with x hx
  exact P201.norm_charG (P201.gv_nonneg hU hx φ)

/-- The layer is observable where the bounded side lies in the window. -/
theorem layerAt_meas (hF : S43.U6_1a) (hW : Measurable W) (hL : Measurable L) :
    Measurable fun x => if inner (W x) ≤ U then layerAt W L x else emptyLayer :=
  (hF.1.2 U).comp ((measurable_inner.comp hW).prodMk
    ((measurable_innerDatum.comp hW).prodMk ((measurable_const (a := 2 * heightGap)).prodMk
      ((measurable_const (a := 2 * heightGap)).prodMk hL))))

theorem rhs2_integrable (hF : S43.U6_1a) (hU : Bornology.IsBounded (points U)) {M : Measure X}
    [IsFiniteMeasure M] (hW : Measurable W) (hL : Measurable L)
    (hle : ∀ᵐ x ∂M, inner (W x) ≤ U) (φ : Test U) : Integrable (rhs2 W L φ) M := by
  have hi := measurable_inner.comp hW
  have hA := layerAt_meas hF hW hL
  have hm := measurable_char (measurable_layerIntU hi hA φ)
    (measurable_gv (P201.meas_off.comp (hi.prodMk hA)) φ)
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr ?_) 1 ?_
  · filter_upwards [hle] with x hx
    simp only [Function.comp_apply, ite_eq_left hx]
    rfl
  · filter_upwards [hle] with x hx
    exact P201.norm_charG (P201.gv_nonneg hU ((P201.off_le (inner (W x)) (layerAt W L x)).trans hx) φ)

/-- **Countable partition.** -/
theorem isFresh_sum (hF : S43.U6_1a) (hχ : IsCut χ) (hU : Bornology.IsBounded (points U))
    {ι : Type} [Countable ι] {M : ι → Measure X} [IsFiniteMeasure (Measure.sum M)]
    (hW : Measurable W) (hL : Measurable L) (hle : ∀ᵐ x ∂Measure.sum M, inner (W x) ≤ U)
    (h : ∀ j, Piece χ W L N (M j)) : IsFresh χ W L N (Measure.sum M) where
  windows := ⟨fun _ => univ, fun _ => ⟨MeasurableSet.univ, measure_lt_top _ _⟩,
    ae_of_all _ fun x => ⟨0, mem_univ x⟩⟩
  lim φ := Measure.ae_sum_iff.2 fun j => (h j).lim φ
  first E hE _ φ := sum_int (lhs_integrable hχ hW hL φ) (rhs1_integrable hU hW hle φ) E
    fun j => (h j).first E hE φ
  layer E hE _ φ := sum_int (lhs_integrable hχ hW hL φ) (rhs2_integrable hF hU hW hL hle φ) E
    fun j => (h j).layer E hE φ

end Sum
end CriticalFK.P1278
