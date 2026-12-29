import CriticalFK.P30Clock

/-! P30: transfer of extremal length by a chart which multiplies arclength by a factor and area by
its square. This one lemma gives conformal invariance in the plane, the passage between the sphere
and the plane, and the change of the background. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

/-- A chart between a part `S` of `X` and a part `T` of `Y`; `lam` is the factor of arclength. -/
structure ConfChart {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (A : Measure X) (B : Measure Y)
    (S : Set X) (T : Set Y) where
  g : X → Y
  h : Y → X
  lam : X → ℝ≥0∞
  hg : Measurable g
  hh : Measurable h
  hlam : Measurable lam
  hS : MeasurableSet S
  hT : MeasurableSet T
  gmem : ∀ x ∈ S, g x ∈ T
  hmem : ∀ y ∈ T, h y ∈ S
  hgx : ∀ x ∈ S, h (g x) = x
  ghy : ∀ y ∈ T, g (h y) = y
  pos : ∀ x ∈ S, lam x ≠ 0
  fin : ∀ x ∈ S, lam x ≠ ∞
  len : ∀ F : Y → ℝ≥0∞, Measurable F → ∫⁻ y in T, F y ∂Measure.hausdorffMeasure 1 =
    ∫⁻ x in S, F (g x) * lam x ∂Measure.hausdorffMeasure 1
  area : ∀ F : Y → ℝ≥0∞, Measurable F → ∫⁻ y in T, F y ∂B = ∫⁻ x in S, F (g x) * lam x ^ 2 ∂A

namespace ConfChart

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {A : Measure X} {B : Measure Y}
  {S : Set X} {T : Set Y}

/-- The inverse chart. -/
def symm (c : ConfChart A B S T) : ConfChart B A T S where
  g := c.h
  h := c.g
  lam := fun y => (c.lam (c.h y))⁻¹
  hg := c.hh
  hh := c.hg
  hlam := (c.hlam.comp c.hh).inv
  hS := c.hT
  hT := c.hS
  gmem := c.hmem
  hmem := c.gmem
  hgx := c.ghy
  ghy := c.hgx
  pos := fun y hy => ENNReal.inv_ne_zero.2 (c.fin _ (c.hmem y hy))
  fin := fun y hy => ENNReal.inv_ne_top.2 (c.pos _ (c.hmem y hy))
  len := fun F hF => by
    rw [c.len (fun y => F (c.h y) * (c.lam (c.h y))⁻¹)
      ((hF.comp c.hh).mul (c.hlam.comp c.hh).inv)]
    refine (setLIntegral_congr_fun c.hS fun x hx => ?_).symm
    simp only [c.hgx x hx]
    rw [mul_assoc, ENNReal.inv_mul_cancel (c.pos x hx) (c.fin x hx), mul_one]
  area := fun F hF => by
    rw [c.area (fun y => F (c.h y) * ((c.lam (c.h y))⁻¹) ^ 2)
      ((hF.comp c.hh).mul ((c.hlam.comp c.hh).inv.pow_const 2))]
    refine (setLIntegral_congr_fun c.hS fun x hx => ?_).symm
    simp only [c.hgx x hx]
    rw [mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (c.pos x hx) (c.fin x hx), one_pow, mul_one]

/-- `η` is the image of `γ` in the chart, except perhaps at the two ends. -/
def Corr (c : ConfChart A B S T) (γ : Curve X) (η : Curve Y) : Prop :=
  ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ S ∧ η t = c.g (γ t)

theorem Corr.symm {c : ConfChart A B S T} {γ : Curve X} {η : Curve Y} (h : c.Corr γ η) :
    c.symm.Corr η γ := fun t h0 h1 => by
  obtain ⟨h2, h3⟩ := h t h0 h1
  refine ⟨by rw [h3]; exact c.gmem _ h2, ?_⟩
  change γ t = c.h (η t)
  rw [h3, c.hgx _ h2]

theorem mult_eq (c : ConfChart A B S T) {γ : Curve X} {η : Curve Y} (h : c.Corr γ η) {x : X}
    (hx : x ∈ S) (h0 : ∀ t : Time, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → γ t ≠ x ∧ c.h (η t) ≠ x) :
    S15.multiplicity η (c.g x) = S15.multiplicity γ x := by
  simp only [S15.multiplicity]
  congr 2
  ext t
  simp only [mem_preimage, mem_singleton_iff]
  by_cases ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1
  · obtain ⟨h1, h2⟩ := h0 t ht
    exact ⟨fun e => absurd (by rw [e, c.hgx x hx]) h2, fun e => absurd e h1⟩
  · push Not at ht
    obtain ⟨h1, h2⟩ := h t (lt_of_le_of_ne t.2.1 ht.1.symm) (lt_of_le_of_ne t.2.2 ht.2)
    rw [h2]
    exact ⟨fun e => by rw [← c.hgx _ h1, e, c.hgx x hx], fun e => by rw [e]⟩

/-- **Arclength integrals in the chart.** -/
theorem lineIntegral_eq (c : ConfChart A B S T) {γ : Curve X} {η : Curve Y} (h : c.Corr γ η)
    {F : Y → ℝ≥0∞} (hF : Measurable F) :
    lineIntegral F η = lineIntegral (S.indicator fun x => F (c.g x) * c.lam x) γ := by
  have hη : arcMeasure η Tᶜ = 0 := arcMeasure_compl_of_open_part η fun t h0 h1 => by
    rw [(h t h0 h1).2]; exact c.gmem _ (h t h0 h1).1
  have hm : Measurable (S.indicator fun x => F (c.g x) * c.lam x) :=
    ((hF.comp c.hg).mul c.hlam).indicator c.hS
  rw [P30.lineIntegral_eq γ hm]
  have h1 : lineIntegral F η = ∫⁻ y in T, F y * S15.multiplicity η y
      ∂Measure.hausdorffMeasure 1 := by
    rw [lineIntegral_congr_on (σ := T.indicator F) hη fun x hx => (indicator_of_mem hx _).symm,
      P30.lineIntegral_eq η (hF.indicator c.hT), ← lintegral_indicator c.hT]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ T <;> simp [hy]
  rw [h1, c.len (fun y => F y * S15.multiplicity η y) (hF.mul (measurable_multiplicity η)),
    ← lintegral_indicator c.hS]
  let D : Set X := {γ ⟨0, by norm_num⟩, γ ⟨1, by norm_num⟩, c.h (η ⟨0, by norm_num⟩),
    c.h (η ⟨1, by norm_num⟩)}
  have hD : D.Countable := (Set.toFinite D).countable
  refine lintegral_congr_ae ?_
  filter_upwards [ae_notMem_countable hD] with x hx
  by_cases hxS : x ∈ S
  · simp only [indicator_of_mem hxS]
    rw [c.mult_eq h hxS]
    · ring
    · intro t ht
      simp only [D, mem_insert_iff, mem_singleton_iff, not_or] at hx
      rcases ht with ht | ht
      · have : t = ⟨0, by norm_num⟩ := Subtype.ext ht
        rw [this]; exact ⟨fun e => hx.1 e.symm, fun e => hx.2.2.1 e.symm⟩
      · have : t = ⟨1, by norm_num⟩ := Subtype.ext ht
        rw [this]; exact ⟨fun e => hx.2.1 e.symm, fun e => hx.2.2.2 e.symm⟩
  · simp [indicator_of_notMem hxS]

/-- One half of the invariance: only one direction of the correspondence is needed. -/
theorem extremalLength_le (c : ConfChart A B S T) (hA : ∃ ρ, AdmissibleDensity A ρ)
    {Γ : Set (Curve X)} {Δ : Set (Curve Y)} (h : ∀ γ ∈ Γ, ∃ η ∈ Δ, c.Corr γ η) :
    extremalLength B Δ ≤ extremalLength A Γ := by
  refine iSup₂_le fun ρ hρ => ?_
  refine le_extremalLength hA (ρ := S.indicator fun x => ρ (c.g x) * c.lam x)
    (((hρ.1.comp c.hg).mul c.hlam).indicator c.hS) hρ.2.1.ne' hρ.2.2.ne ?_ fun γ hγ => ?_
  · have : energy A (S.indicator fun x => ρ (c.g x) * c.lam x) = ∫⁻ y in T, ρ y ^ 2 ∂B := by
      rw [c.area _ (hρ.1.pow_const 2), ← lintegral_indicator c.hS]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ S <;> simp [hx, mul_pow]
    rw [this]; exact setLIntegral_le_lintegral _ _
  · obtain ⟨η, hη, h1⟩ := h γ hγ
    rw [← c.lineIntegral_eq h1 hρ.1]; exact iInf₂_le η hη

/-- **Invariance of extremal length.** -/
theorem extremalLength_eq (c : ConfChart A B S T) (hA : ∃ ρ, AdmissibleDensity A ρ)
    (hB : ∃ ρ, AdmissibleDensity B ρ) {Γ : Set (Curve X)} {Δ : Set (Curve Y)}
    (h : ∀ γ ∈ Γ, ∃ η ∈ Δ, c.Corr γ η) (h' : ∀ η ∈ Δ, ∃ γ ∈ Γ, c.Corr γ η) :
    extremalLength B Δ = extremalLength A Γ :=
  le_antisymm (c.extremalLength_le hA h) (c.symm.extremalLength_le hB fun η hη => by
    obtain ⟨γ, h1, h2⟩ := h' η hη; exact ⟨γ, h1, h2.symm⟩)

end ConfChart

end CriticalFK.P30
