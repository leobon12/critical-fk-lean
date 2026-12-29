import CriticalFK.P494View

/-! P494, the limit half of one cell: the law of the two unit disks, with the sample in the hole of the first disk drawn last. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S04 S08 S48

attribute [local instance] standard_state

theorem unit_area : unitLaw.map LoopDisk.totalArea = unitArea := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mF : Measurable fun y : LoopDisk => F y.totalArea := hF.comp measurable_totalArea
  rw [lintegral_map hF measurable_totalArea, unit_integral mF]
  have e : ∀ e : DiskState, ∫⁻ r, F (rooted e r).totalArea ∂unif.prod loops = F (diskArea e) := fun e => by
    change ∫⁻ _, F (diskArea e) ∂unif.prod loops = _
    rw [lintegral_const, measure_univ, mul_one]
  simp_rw [e]
  refine (ker_integral (F := fun v _ => F v) (hF.comp measurable_fst)).trans (lintegral_congr fun v => ?_)
  rw [lintegral_const, measure_univ, mul_one]

theorem unit_pos : ∀ᵐ y ∂unitLaw, 0 < y.totalArea := by
  refine ae_of_ae_map (p := fun x : ℝ => 0 < x) measurable_totalArea.aemeasurable ?_
  rw [unit_area, unitArea, ae_withDensity_iff (measurable_d1 1).ennreal_ofReal]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (by rw [S03.d, ite_eq_right h, ENNReal.ofReal_zero])

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The last two samples change places. -/
theorem shuffle (ρ : Measure X) (τ : Measure Ω) [SFinite ρ] [SFinite τ] {H : (X × Ω) × Ω → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂(ρ.prod τ).prod τ = ∫⁻ z, H ((z.1.1, z.2), z.1.2) ∂(ρ.prod τ).prod τ := by
  have ms : Measurable fun z : (X × Ω) × Ω => H ((z.1.1, z.2), z.1.2) :=
    hH.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  rw [lintegral_prod _ hH.aemeasurable, lintegral_prod _ ms.aemeasurable,
    lintegral_prod _ (Measurable.lintegral_prod_right' hH).aemeasurable, lintegral_prod _ (Measurable.lintegral_prod_right' ms).aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_lintegral_swap (hH.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable

def pairOf (D₁ : X × Ω → LoopDisk) (D₂ : Ω → LoopDisk) (z : (X × Ω) × Ω) : LoopDisk × LoopDisk := (D₁ (z.1.1, z.2), D₂ z.1.2)

theorem measurable_pairOf {D₁ : X × Ω → LoopDisk} {D₂ : Ω → LoopDisk} (m₁ : Measurable D₁) (m₂ : Measurable D₂) : Measurable (pairOf D₁ D₂) :=
  (m₁.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (m₂.comp measurable_fst.snd)

/-- Weight of the pair, by the total area. -/
def pairWeight (J : Set ℝ) (D₁ : X × Ω → LoopDisk) (D₂ : Ω → LoopDisk) (z : (X × Ω) × Ω) : ℝ≥0∞ :=
  weight J ((D₁ (z.1.1, z.2)).totalArea + (D₂ z.1.2).totalArea)

theorem measurable_pairWeight {J : Set ℝ} (hJ : MeasurableSet J) {D₁ : X × Ω → LoopDisk} {D₂ : Ω → LoopDisk} (m₁ : Measurable D₁)
    (m₂ : Measurable D₂) : Measurable (pairWeight J D₁ D₂) := by
  have a₁ : Measurable fun z : (X × Ω) × Ω => (D₁ (z.1.1, z.2)).totalArea :=
    measurable_totalArea.comp (m₁.comp (measurable_fst.fst.prodMk measurable_snd))
  have a₂ : Measurable fun z : (X × Ω) × Ω => (D₂ z.1.2).totalArea := measurable_totalArea.comp (m₂.comp measurable_fst.snd)
  unfold pairWeight
  exact (measurable_weight hJ).comp (a₁.add a₂)

def limMap (D₁ : X × Ω → LoopDisk) (D₂ : Ω → LoopDisk) (z : (X × Ω) × Ω) : (ℝ × (X × Ω)) × Ω := ((scaleOf (pairOf D₁ D₂ z), z.1), z.2)

theorem measurable_limMap {D₁ : X × Ω → LoopDisk} {D₂ : Ω → LoopDisk} (m₁ : Measurable D₁) (m₂ : Measurable D₂) : Measurable (limMap D₁ D₂) :=
  ((measurable_scaleOf.comp (measurable_pairOf m₁ m₂)).prodMk measurable_fst).prodMk measurable_snd

/-- **The limit half.** -/
def limHalf (J : Set ℝ) (ρ : Measure X) (τ : Measure Ω) (D₁ : X × Ω → LoopDisk) (D₂ : Ω → LoopDisk) : Measure ((ℝ × (X × Ω)) × Ω) :=
  (((ρ.prod τ).prod τ).withDensity (pairWeight J D₁ D₂)).map (limMap D₁ D₂)

/-- What is seen of a point of the limit half. -/
def seenOf (D₁ : X × Ω → LoopDisk) (D₂ : Ω → LoopDisk) (z : (ℝ × (X × Ω)) × Ω) : Seen :=
  ((z.1.1, z.1.1 ^ 2 * (D₁ (z.1.2.1, z.2)).totalArea), (D₁ (z.1.2.1, z.2), D₂ z.1.2.2))

theorem measurable_seenOf {D₁ : X × Ω → LoopDisk} {D₂ : Ω → LoopDisk} (m₁ : Measurable D₁) (m₂ : Measurable D₂) : Measurable (seenOf D₁ D₂) := by
  have m : Measurable fun z : (ℝ × (X × Ω)) × Ω => D₁ (z.1.2.1, z.2) := m₁.comp (measurable_fst.snd.fst.prodMk measurable_snd)
  exact (measurable_fst.fst.prodMk ((measurable_fst.fst.pow_const 2).mul (measurable_totalArea.comp m))).prodMk
    (m.prodMk (m₂.comp measurable_fst.snd.snd))

instance (J : Set ℝ) : SFinite (scaleLaw J) := by unfold scaleLaw; infer_instance

section laws
variable {ρ : Measure X} {τ : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] {D₁ : X × Ω → LoopDisk} {D₂ : Ω → LoopDisk}
  (m₁ : Measurable D₁) (m₂ : Measurable D₂) {J : Set ℝ} (hJ : MeasurableSet J)
include m₁ m₂

theorem pair_law (h₁ : (ρ.prod τ).map D₁ = unitLaw) (h₂ : τ.map D₂ = unitLaw) : ((ρ.prod τ).prod τ).map (pairOf D₁ D₂) = unitLaw.prod unitLaw := by
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  have mH : Measurable fun z => H (pairOf D₁ D₂ z) := hH.comp (measurable_pairOf m₁ m₂)
  have mP : Measurable (Prod.map D₁ D₂) := m₁.prodMap m₂
  have e : unitLaw.prod unitLaw = ((ρ.prod τ).prod τ).map (Prod.map D₁ D₂) := by rw [← Measure.map_prod_map _ _ m₁ m₂, h₁, h₂]
  rw [lintegral_map hH (measurable_pairOf m₁ m₂), shuffle ρ τ mH, e, lintegral_map hH mP]
  rfl

include hJ

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] in
theorem lim_integral {H : (ℝ × (X × Ω)) × Ω → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂limHalf J ρ τ D₁ D₂ = ∫⁻ z, pairWeight J D₁ D₂ z * H (limMap D₁ D₂ z) ∂(ρ.prod τ).prod τ := by
  have m : Measurable fun z => H (limMap D₁ D₂ z) := hH.comp (measurable_limMap m₁ m₂)
  rw [limHalf, lintegral_map hH (measurable_limMap m₁ m₂), lintegral_withDensity_eq_lintegral_mul _ (measurable_pairWeight hJ m₁ m₂) m]
  rfl

theorem limHalf_seen (h₁ : (ρ.prod τ).map D₁ = unitLaw) (h₂ : τ.map D₂ = unitLaw) : (limHalf J ρ τ D₁ D₂).map (seenOf D₁ D₂) = limitLaw J := by
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  have mH : Measurable fun z => H (seenOf D₁ D₂ z) := hH.comp (measurable_seenOf m₁ m₂)
  have mY : Measurable fun y : LoopDisk × LoopDisk => weight J (y.1.totalArea + y.2.totalArea) * H (place y) :=
    (measurable_weightOf hJ).mul (hH.comp measurable_place)
  rw [lintegral_map hH (measurable_seenOf m₁ m₂), lim_integral m₁ m₂ hJ mH, limit_integral hJ hH, ← pair_law m₁ m₂ h₁ h₂,
    lintegral_map mY (measurable_pairOf m₁ m₂)]
  rfl

/-- A bad set of the first disk is weighed by the area of the second. -/
theorem limHalf_bad (h₂ : τ.map D₂ = unitLaw) {a₀ : ℝ} (h0 : 0 < a₀) (hJ0 : ∀ t ∈ J, a₀ ≤ t) {U : Set (X × Ω)} (hU : MeasurableSet U) :
    limHalf J ρ τ D₁ D₂ {z | (z.1.2.1, z.2) ∈ U} ≤ ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * scaleLaw J univ * (ρ.prod τ) U := by
  have mU : MeasurableSet {z : (ℝ × (X × Ω)) × Ω | (z.1.2.1, z.2) ∈ U} := (measurable_fst.snd.fst.prodMk measurable_snd) hU
  have mI : Measurable (U.indicator (1 : X × Ω → ℝ≥0∞)) := measurable_one.indicator hU
  have mW := measurable_pairWeight hJ m₁ m₂
  have mH : Measurable fun z : (X × Ω) × Ω => pairWeight J D₁ D₂ z * U.indicator 1 (z.1.1, z.2) :=
    mW.mul (mI.comp (measurable_fst.fst.prodMk measurable_snd))
  have mH' : Measurable fun z : (X × Ω) × Ω => pairWeight J D₁ D₂ ((z.1.1, z.2), z.1.2) * U.indicator 1 z.1 :=
    (mW.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).mul (mI.comp measurable_fst)
  rw [← lintegral_indicator_one mU, lim_integral m₁ m₂ hJ (measurable_one.indicator mU)]
  have e1 : ∫⁻ z, pairWeight J D₁ D₂ z * {z : (ℝ × (X × Ω)) × Ω | (z.1.2.1, z.2) ∈ U}.indicator 1 (limMap D₁ D₂ z) ∂(ρ.prod τ).prod τ =
      ∫⁻ z, pairWeight J D₁ D₂ z * U.indicator 1 (z.1.1, z.2) ∂(ρ.prod τ).prod τ := rfl
  rw [e1, shuffle ρ τ mH, lintegral_prod _ mH'.aemeasurable, ← lintegral_indicator_one hU, ← lintegral_const_mul _ mI]
  refine lintegral_mono fun p => ?_
  have mw : Measurable fun ω' : Ω => pairWeight J D₁ D₂ ((p.1, ω'), p.2) :=
    mW.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have e3 : ∫⁻ ω', pairWeight J D₁ D₂ ((p.1, ω'), p.2) * U.indicator 1 p ∂τ = (∫⁻ ω', pairWeight J D₁ D₂ ((p.1, ω'), p.2) ∂τ) * U.indicator 1 p :=
    lintegral_mul_const _ mw
  refine (le_of_eq e3).trans ?_
  refine mul_le_mul_left ?_ _
  have mv : Measurable fun v : ℝ => weight J ((D₁ p).totalArea + v) := (measurable_weight hJ).comp (measurable_const_add _)
  have e2 : ∫⁻ ω', pairWeight J D₁ D₂ ((p.1, ω'), p.2) ∂τ = ∫⁻ v, weight J ((D₁ p).totalArea + v) ∂unitArea := by
    rw [← unit_area, ← h₂, Measure.map_map measurable_totalArea m₂, lintegral_map mv (measurable_totalArea.comp m₂)]
    rfl
  rw [e2]
  exact weight_bound hJ h0 hJ0 ENNReal.toReal_nonneg

/-- The density of the scale and of what does not see the hole. -/
def limDensity (D₂ : Ω → LoopDisk) (a s : X → ℝ) (x : ℝ × (X × Ω)) : ℝ≥0∞ :=
  ENNReal.ofReal (S03.d (x.1 * s x.2.1) (1 - x.1 ^ 2 * (a x.2.1 + (D₂ x.2.2).totalArea)))

omit m₁ m₂ hJ in
theorem measurable_limDensity (m₂ : Measurable D₂) {a s : X → ℝ} (ha : Measurable a) (hs : Measurable s) : Measurable (limDensity D₂ a s) := by
  refine (P189.measurable_d.comp ((measurable_fst.mul (hs.comp measurable_snd.fst)).prodMk
    (measurable_const.sub ((measurable_fst.pow_const 2).mul ((ha.comp measurable_snd.fst).add
      (measurable_totalArea.comp (m₂.comp measurable_snd.snd))))))).ennreal_ofReal

theorem limHalf_fst (h₂ : τ.map D₂ = unitLaw) (hJ0 : J ⊆ Ioi 0) {a s : X → ℝ} (ha : Measurable a) (hs : Measurable s)
    (harea : ∀ᵐ z ∂ρ.prod τ, (D₁ z).totalArea = a z.1 + s z.1 ^ 2 * (D₂ z.2).totalArea) {G : Set X} (hG : MeasurableSet G)
    (h : ∀ x ∈ G, 0 < s x ∧ 0 ≤ a x) :
    (((scaleLaw J).prod (ρ.prod τ)).restrict {x | x.2.1 ∈ G}).withDensity (limDensity D₂ a s) =
      ((limHalf J ρ τ D₁ D₂).map Prod.fst).restrict {x | x.2.1 ∈ G} := by
  refine Measure.ext fun A hA => ?_
  have mG : MeasurableSet {x : ℝ × (X × Ω) | x.2.1 ∈ G} := measurable_snd.fst hG
  have mA : Measurable (A.indicator (1 : ℝ × (X × Ω) → ℝ≥0∞)) := measurable_one.indicator hA
  have mD := measurable_limDensity (D₂ := D₂) m₂ ha hs
  have mF : Measurable fun x : ℝ × (X × Ω) => {x : ℝ × (X × Ω) | x.2.1 ∈ G}.indicator 1 x * (limDensity D₂ a s x * A.indicator 1 x) :=
    (measurable_one.indicator mG).mul (mD.mul mA)
  have mAG : Measurable ((A ∩ {x : ℝ × (X × Ω) | x.2.1 ∈ G}).indicator (1 : ℝ × (X × Ω) → ℝ≥0∞)) := measurable_one.indicator (hA.inter mG)
  have mH : Measurable fun q : (ℝ × (X × Ω)) × Ω => (A ∩ {x : ℝ × (X × Ω) | x.2.1 ∈ G}).indicator (1 : ℝ × (X × Ω) → ℝ≥0∞) q.1 := mAG.comp measurable_fst
  have mW := (measurable_pairWeight hJ m₁ m₂).mul (mH.comp (measurable_limMap m₁ m₂))
  have e1 : ((((scaleLaw J).prod (ρ.prod τ)).restrict {x | x.2.1 ∈ G}).withDensity (limDensity D₂ a s)) A =
      ∫⁻ p, ∫⁻ t, {x : ℝ × (X × Ω) | x.2.1 ∈ G}.indicator 1 (t, p) * (limDensity D₂ a s (t, p) * A.indicator 1 (t, p)) ∂scaleLaw J ∂ρ.prod τ := by
    rw [← lintegral_prod_symm (fun x : ℝ × (X × Ω) => {x : ℝ × (X × Ω) | x.2.1 ∈ G}.indicator 1 x * (limDensity D₂ a s x * A.indicator 1 x)) mF.aemeasurable,
      withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator mG]
    refine lintegral_congr fun x => ?_
    by_cases h1 : x ∈ {x : ℝ × (X × Ω) | x.2.1 ∈ G} <;> by_cases h2 : x ∈ A <;> simp [h1, h2]
  have e2 : (((limHalf J ρ τ D₁ D₂).map Prod.fst).restrict {x | x.2.1 ∈ G}) A = ∫⁻ p, ∫⁻ ω, pairWeight J D₁ D₂ (p, ω) *
      (A ∩ {x : ℝ × (X × Ω) | x.2.1 ∈ G}).indicator 1 (scaleOf (pairOf D₁ D₂ (p, ω)), p) ∂τ ∂ρ.prod τ := by
    rw [Measure.restrict_apply hA, Measure.map_apply measurable_fst (hA.inter mG), ← lintegral_indicator_one (measurable_fst (hA.inter mG))]
    refine (lim_integral m₁ m₂ hJ (H := fun q => (A ∩ {x : ℝ × (X × Ω) | x.2.1 ∈ G}).indicator 1 q.1) mH).trans ?_
    exact lintegral_prod _ mW.aemeasurable
  rw [e1, e2]
  have h3 : ∀ᵐ p ∂ρ.prod τ, ∀ᵐ ω ∂τ, (D₁ (p.1, ω)).totalArea = a p.1 + s p.1 ^ 2 * (D₂ ω).totalArea :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod harea)
  refine lintegral_congr_ae (h3.mono fun p hp => ?_)
  by_cases hx : p.1 ∈ G
  · obtain ⟨hs0, ha0⟩ := h _ hx
    have m2 : 0 ≤ (D₂ p.2).totalArea := ENNReal.toReal_nonneg
    have mAp : Measurable fun t : ℝ => A.indicator (1 : ℝ × (X × Ω) → ℝ≥0∞) (t, p) := mA.comp measurable_prodMk_right
    have e3 := free_area hJ hJ0 (a := a p.1 + (D₂ p.2).totalArea) (add_nonneg ha0 m2) hs0 mAp
    have mv : Measurable fun v : ℝ => weight J (a p.1 + (D₂ p.2).totalArea + s p.1 ^ 2 * v) *
        A.indicator (1 : ℝ × (X × Ω) → ℝ≥0∞) (1 / Real.sqrt (a p.1 + (D₂ p.2).totalArea + s p.1 ^ 2 * v), p) :=
      ((measurable_weight hJ).comp (by fun_prop)).mul (mAp.comp (by fun_prop))
    have e4 : ∀ t : ℝ, (A ∩ {x : ℝ × (X × Ω) | x.2.1 ∈ G}).indicator (1 : ℝ × (X × Ω) → ℝ≥0∞) (t, p) = A.indicator 1 (t, p) := fun t => by
      have h1 : (t, p) ∈ {x : ℝ × (X × Ω) | x.2.1 ∈ G} := hx
      by_cases h2 : (t, p) ∈ A <;> simp only [indicator, mem_inter_iff, h1, h2, and_true]
    simp_rw [e4]
    calc _ = ∫⁻ t, ENNReal.ofReal (S03.d (t * s p.1) (1 - t ^ 2 * (a p.1 + (D₂ p.2).totalArea))) * A.indicator 1 (t, p) ∂scaleLaw J :=
          lintegral_congr fun t => by
            rw [indicator_of_mem (show (t, p) ∈ {x : ℝ × (X × Ω) | x.2.1 ∈ G} from hx), Pi.one_apply, one_mul]; rfl
      _ = _ := by
        rw [← e3, ← unit_area, ← h₂, Measure.map_map measurable_totalArea m₂, lintegral_map mv (measurable_totalArea.comp m₂)]
        refine lintegral_congr_ae (hp.mono fun ω hω => ?_)
        simp only [Function.comp_apply, pairWeight, scaleOf, pairOf, hω]
        rw [show a p.1 + s p.1 ^ 2 * (D₂ ω).totalArea + (D₂ p.2).totalArea = a p.1 + (D₂ p.2).totalArea + s p.1 ^ 2 * (D₂ ω).totalArea by ring]
  · refine Eq.trans (b := 0) ?_ ?_
    · rw [← lintegral_zero (μ := scaleLaw J)]
      exact lintegral_congr fun t => by
        rw [indicator_of_notMem (show (t, p) ∉ {x : ℝ × (X × Ω) | x.2.1 ∈ G} from hx), zero_mul]
    · rw [← lintegral_zero (μ := τ)]
      exact lintegral_congr fun ω => by
        rw [indicator_of_notMem (fun h => hx h.2), mul_zero]

/-- What holds for almost every point of the limit half. -/
theorem limHalf_facts (h₁ : (ρ.prod τ).map D₁ = unitLaw) (h₂ : τ.map D₂ = unitLaw) : ∀ᵐ z ∂limHalf J ρ τ D₁ D₂,
    z.1.1 ∈ J ∧ z.1.1 = scaleOf (D₁ (z.1.2.1, z.2), D₂ z.1.2.2) ∧ 0 < (D₁ (z.1.2.1, z.2)).totalArea ∧ 0 < (D₂ z.1.2.2).totalArea := by
  have mD : Measurable fun z : (ℝ × (X × Ω)) × Ω => (D₁ (z.1.2.1, z.2), D₂ z.1.2.2) :=
    (m₁.comp (measurable_fst.snd.fst.prodMk measurable_snd)).prodMk (m₂.comp measurable_fst.snd.snd)
  have mS : MeasurableSet {z : (ℝ × (X × Ω)) × Ω | z.1.1 ∈ J ∧ z.1.1 = scaleOf (D₁ (z.1.2.1, z.2), D₂ z.1.2.2) ∧
      0 < (D₁ (z.1.2.1, z.2)).totalArea ∧ 0 < (D₂ z.1.2.2).totalArea} :=
    (measurable_fst.fst hJ).inter ((measurableSet_eq_fun measurable_fst.fst (measurable_scaleOf.comp mD)).inter
      ((measurableSet_lt measurable_const (measurable_totalArea.comp (measurable_fst.comp mD))).inter
        (measurableSet_lt measurable_const (measurable_totalArea.comp (measurable_snd.comp mD)))))
  rw [limHalf, ae_map_iff (measurable_limMap m₁ m₂).aemeasurable mS, ae_withDensity_iff (measurable_pairWeight hJ m₁ m₂)]
  have h3 : ∀ᵐ z ∂(ρ.prod τ).prod τ, 0 < (pairOf D₁ D₂ z).1.totalArea ∧ 0 < (pairOf D₁ D₂ z).2.totalArea := by
    refine ae_of_ae_map (p := fun y : LoopDisk × LoopDisk => 0 < y.1.totalArea ∧ 0 < y.2.totalArea) (measurable_pairOf m₁ m₂).aemeasurable ?_
    rw [pair_law m₁ m₂ h₁ h₂]
    exact (Measure.quasiMeasurePreserving_fst.ae unit_pos).and (Measure.quasiMeasurePreserving_snd.ae unit_pos)
  filter_upwards [h3] with z hz hw
  refine ⟨?_, rfl, hz⟩
  by_contra h
  refine hw ?_
  have h' : 1 / Real.sqrt ((D₁ (z.1.1, z.2)).totalArea + (D₂ z.1.2).totalArea) ∉ J := h
  rw [pairWeight, weight, indicator_of_notMem h', mul_zero]

end laws

end CriticalFK.P494
